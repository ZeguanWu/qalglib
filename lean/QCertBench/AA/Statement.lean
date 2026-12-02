import QCertBench.AA.Query
import QCertBench.ROT2.Statement

/-!
# AA: amplitude amplification, with the query access model (statement)

Item `AA` (`items/AA/ITEM.md`), library block `aa`, with the input block `query`
(`QCertBench.AA.Query`) and the blocks `rot2` (`QCertBench.ROT2.Statement`), `circuit` and
`measure` (`QCertBench.CIRCUIT.Model`). This file defines the algorithm and states the item's
claims; it proves nothing except the arity of one gate (`mcz_arity`), which a definition needs.
`QCertBench.AA.Main` states `statement : Statement`, which step 3 proves.

## Source

G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum amplitude amplification and estimation*,
Contemp. Math. 305 (2002), arXiv:quant-ph/0005055v1 (library source `BHMT`, registry key
`arxiv:quant-ph/0005055`), §2, pp. 5–7:
* Eq. (1): `Q = Q(𝒜, χ) = −𝒜 S₀ 𝒜⁻¹ S_χ`, where `S_χ` changes the sign of the good basis states
  (`χ(x) = 1`) and `S₀` that of the zero state `|0⟩`; `𝒜` "uses no measurements", so `𝒜⁻¹` exists.
* p. 7: for `0 < a < 1`, measuring `Q^m 𝒜|0⟩` gives a good state with probability
  `sin²((2m + 1)θ_a)`, where `sin²(θ_a) = a` and `0 ≤ θ_a ≤ π/2` (Eq. (5)).
* **Theorem 2** (Quadratic speedup): "Let `𝒜` be any quantum algorithm that uses no measurements,
  and let `χ : ℤ → {0, 1}` be any Boolean function. Let `a` the initial success probability of `𝒜`.
  Suppose `a > 0`, and set `m = ⌊π/4θ_a⌋`, where `θ_a` is defined so that `sin²(θ_a) = a` and
  `0 < θ_a ≤ π/2`. Then, if we compute `Q^m 𝒜|0⟩` and measure the system, the outcome is good
  with probability at least `max(1 − a, a)`." BHMT takes `sin²((2m + 1)θ_a) ≥ 1 − a` from
  Boyer–Brassard–Høyer–Tapp (arXiv:quant-ph/9605034v1, §3), which proves it.

The library block `aa` states the same with `𝒜|0⟩ = sin θ |good⟩ + cos θ |bad⟩` (de Wolf
arXiv:1907.09415v6 §7.3; Lin Lin arXiv:2201.08309v1 §2.3). The block `query`'s claim (de Wolf
§2.4) is `PhaseFromBit`. Formulas were checked against rendered PDF pages on 2026-10-28.

## Model (each point is a reading choice listed in `items/AA/ITEM.md`)

* The system is an `n`-qubit register of item `CIRCUIT`; `|0⟩` is `ket 0`, the all-zero label.
* `𝒜` is a black box `U` with **inverse access only**; `S_χ` is a black box, the phase oracle of
  `χ`, with **no inverse and no controlled access** (`access`). These are the calls BHMT's `Q`
  makes. A theorem holds for every unitary `U` and every `χ : Qubits n → Fin 2`.
* `S₀` is not an oracle: `zeroRefl n` builds `−S₀ = 2|0⟩⟨0| − I` from elementary gates (an `X` on
  every wire, `R_π` with `n − 1` controls, an `X` on every wire, then `−I` as `X R_π X R_π` on
  wire `0`). Its gates are not counted: BHMT counts applications of `𝒜`, `𝒜⁻¹` and `χ` only.
* `iterProg n` is one round of `Q`, with `S_χ` first; `aaProgram n m` applies `𝒜` and then `m`
  rounds, so its operator is `Q^m 𝒜`.
* "Measure the system" is item `CIRCUIT`'s measurement of all wires in the computational basis;
  the outcome `x` is good when `χ x = 1`. `goodProb χ φ` is the probability of a good outcome, and
  the initial success probability is `a = goodProb χ (U|0⟩)`.
* The good subspace is the span of the good basis states (`goodSub χ`); item `ROT2`'s `iter` is
  `−R_ψ R_K` for it.
-/

namespace QCertBench.AA

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## The black boxes and their access -/

/-- The black boxes of amplitude amplification: `𝒜` and `χ` (through `S_χ`). -/
inductive Box
  /-- The algorithm `𝒜`. -/
  | A
  /-- The Boolean function `χ`, called through its phase oracle `S_χ`. -/
  | chi
  deriving DecidableEq

/-- Both boxes act on all `n` qubits. -/
def size (n : ℕ) : Box → ℕ :=
  fun _ => n

/-- The access BHMT's `Q` uses: `𝒜` and `𝒜⁻¹`, and `S_χ` alone. No controlled access. -/
def access : Box → Access
  | .A => ⟨true, false⟩
  | .chi => ⟨false, false⟩

/-- The boxes' unitaries: `𝒜 = U`, and `S_χ`, the phase oracle of `χ`. -/
def boxes {n : ℕ} (U : Op n) (χ : Qubits n → Fin 2) : ∀ i, Op (size n i)
  | .A => U
  | .chi => phaseOracle χ

/-- Programs on `n` qubits that call `𝒜` and `S_χ`. -/
abbrev AAProgram (n : ℕ) : Type :=
  Program Box (size n) access n

/-- Call `𝒜` on all wires, in order. -/
def callA (n : ℕ) : Instr (QSym Box (size n) access) n :=
  ⟨Sum.inr ⟨.A, .fwd⟩, Function.Embedding.refl _⟩

/-- Call `𝒜⁻¹` on all wires, in order. -/
def callAinv (n : ℕ) : Instr (QSym Box (size n) access) n :=
  ⟨Sum.inr ⟨.A, .inv rfl⟩, Function.Embedding.refl _⟩

/-- Call `S_χ` on all wires, in order. -/
def callChi (n : ℕ) : Instr (QSym Box (size n) access) n :=
  ⟨Sum.inr ⟨.chi, .fwd⟩, Function.Embedding.refl _⟩

/-! ## The reflection about `|0⟩` from elementary gates -/

/-- The wire `i`, as the one wire of a one-qubit gate. -/
def wire {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

/-- An `X` on every wire, in the order `0, 1, …, n − 1`. -/
def xLayer (n : ℕ) : Circuit Gate n :=
  (List.finRange n).map fun i => ⟨Gate.X, wire i⟩

/-- `R_π = diag(1, −1)` with `k` controls, as a gate symbol of arity `k + 1` (`mcz_arity`):
`R_π` for `k = 0`, and `ctrl` of the gate with `k − 1` controls otherwise. -/
def mcz : ℕ → Σ a, Gate a
  | 0 => ⟨1, Gate.phase Real.pi⟩
  | k + 1 => ⟨1 + (mcz k).1, Gate.ctrl (mcz k).2⟩

theorem mcz_arity : ∀ k : ℕ, (mcz k).1 = k + 1
  | 0 => rfl
  | k + 1 => by
    show 1 + (mcz k).1 = k + 1 + 1
    rw [mcz_arity k, Nat.add_comm]

/-- `−I` on wire `0`: `R_π`, `X`, `R_π`, `X` in time order, so the operator is `X R_π X R_π`. -/
def negOne (k : ℕ) : Circuit Gate (k + 1) :=
  [⟨Gate.phase Real.pi, wire 0⟩, ⟨Gate.X, wire 0⟩, ⟨Gate.phase Real.pi, wire 0⟩,
    ⟨Gate.X, wire 0⟩]

/-- `−S₀ = 2|0⟩⟨0| − I` from elementary gates: nothing for `n = 0` (then `2|0⟩⟨0| − I = I`);
otherwise an `X` on every wire, `R_π` with `n − 1` controls on all wires, an `X` on every wire,
and `−I` on wire `0`. -/
def zeroRefl : (n : ℕ) → Circuit Gate n
  | 0 => []
  | k + 1 =>
    xLayer (k + 1) ++ [⟨(mcz k).2, (finCongr (mcz_arity k)).toEmbedding⟩] ++ xLayer (k + 1) ++
      negOne k

/-! ## The algorithm -/

/-- One round of `Q = −𝒜 S₀ 𝒜⁻¹ S_χ` (BHMT Eq. (1)), in time order: `S_χ`, `𝒜⁻¹`, `−S₀`, `𝒜`. -/
def iterProg (n : ℕ) : AAProgram n :=
  [callChi n, callAinv n] ++ Program.ofCircuit (zeroRefl n) ++ [callA n]

/-- `Q^m 𝒜`: `𝒜`, then `m` rounds of `Q`. -/
def aaProgram (n m : ℕ) : AAProgram n :=
  callA n :: (List.replicate m (iterProg n)).flatten

/-! ## Good states and their probability -/

/-- BHMT's `S₀ = I − 2|0⟩⟨0|`, which changes the sign of the zero state only. -/
def refl0 (n : ℕ) : Op n :=
  1 - (2 : ℂ) • proj 0

/-- The good subspace: the span of the basis states `|x⟩` with `χ(x) = 1` (BHMT p. 5). -/
def goodSub {n : ℕ} (χ : Qubits n → Fin 2) : Submodule ℂ (State n) :=
  Submodule.span ℂ (ket '' {x | χ x = 1})

/-- The probability that measuring all wires of `φ` in the computational basis gives a good
outcome `x` (`χ x = 1`). For `φ = 𝒜|0⟩` it is BHMT's initial success probability `a`. -/
def goodProb {n : ℕ} (χ : Qubits n → Fin 2) (φ : State n) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => χ x = 1),
    prob (measProj (Function.Embedding.refl (Fin n))) φ x

/-! ## The claims -/

/-- **Block `query`** (de Wolf §2.4): the bit and phase oracles are unitary and act on basis
states as printed, and one query to the bit oracle, with the target in `|−⟩`, applies the phase
oracle and leaves the target in `|−⟩`: `O_f(|φ⟩|−⟩) = (O_{f,±}|φ⟩)|−⟩` for every `φ`. -/
def PhaseFromBit : Prop :=
  ∀ (n : ℕ) (f : Qubits n → Fin 2),
    bitOracle f ∈ unitaryGroup (Qubits (n + 1)) ℂ ∧ phaseOracle f ∈ unitaryGroup (Qubits n) ℂ ∧
    (∀ (i : Qubits n) (b : Fin 2),
      act (bitOracle f) (ket (Fin.append i ![b])) = ket (Fin.append i ![b + f i])) ∧
    (∀ i : Qubits n, act (phaseOracle f) (ket i) = ((-1 : ℂ) ^ (f i : ℕ)) • ket i) ∧
    let P : Program Unit (fun _ => n + 1) (fun _ => ⟨false, false⟩) (n + 1) :=
      [⟨Sum.inr ⟨(), .fwd⟩, Function.Embedding.refl _⟩]
    P.queries = 1 ∧
    ∀ φ : State n,
      P.run (fun _ => bitOracle f) (tensor φ ketMinus) = tensor (act (phaseOracle f) φ) ketMinus

/-- **BHMT Eq. (1)**, and the iterate as a product of two reflections (library edge
`aa` → `rot2`): one round of the program has the operator `−𝒜 S₀ 𝒜⁻¹ S_χ`; `S_χ` is the reflection
`R_K = I − 2P_K` of the good subspace; for a unitary `𝒜`, `𝒜 S₀ 𝒜⁻¹` is the reflection
`R_ψ = I − 2|ψ⟩⟨ψ|` of `ψ = 𝒜|0⟩`, so the round is item `ROT2`'s `−R_ψ R_K`. -/
def Iterate : Prop :=
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2),
    (iterProg n).eval (boxes U χ) = -(U * refl0 n * Uᴴ * phaseOracle χ) ∧
    act (phaseOracle χ) = ROT2.reflSub (goodSub χ) ∧
    (U ∈ unitaryGroup (Qubits n) ℂ →
      act (U * refl0 n * Uᴴ) = ROT2.reflState (act U (ket 0)) ∧
      act ((iterProg n).eval (boxes U χ)) = ROT2.iter (goodSub χ) (act U (ket 0)))

/-- **Library block `aa`**: if `𝒜|0⟩ = sin θ |good⟩ + cos θ |bad⟩` with unit vectors in the good
and the bad subspace, then `Q^m 𝒜|0⟩ = sin((2m + 1)θ)|good⟩ + cos((2m + 1)θ)|bad⟩`, and measuring
it gives a good outcome with probability `sin²((2m + 1)θ)`. -/
def Rotation : Prop :=
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2) (g b : State n) (θ : ℝ),
    U ∈ unitaryGroup (Qubits n) ℂ → g ∈ goodSub χ → b ∈ (goodSub χ)ᗮ → ‖g‖ = 1 → ‖b‖ = 1 →
    act U (ket 0) = (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b →
    ∀ m : ℕ,
      (aaProgram n m).run (boxes U χ) (ket 0) =
          (Real.sin ((2 * m + 1) * θ) : ℂ) • g + (Real.cos ((2 * m + 1) * θ) : ℂ) • b ∧
        goodProb χ ((aaProgram n m).run (boxes U χ) (ket 0)) = Real.sin ((2 * m + 1) * θ) ^ 2

/-- **BHMT p. 7**: if `0 < a < 1`, measuring `Q^m 𝒜|0⟩` gives a good outcome with probability
`sin²((2m + 1)θ_a)`, with `θ_a` as in Eq. (5). -/
def MeasureAfter : Prop :=
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
    0 < goodProb χ (act U (ket 0)) → goodProb χ (act U (ket 0)) < 1 →
    ∀ θ : ℝ, Real.sin θ ^ 2 = goodProb χ (act U (ket 0)) → 0 ≤ θ → θ ≤ Real.pi / 2 →
    ∀ m : ℕ,
      goodProb χ ((aaProgram n m).run (boxes U χ) (ket 0)) = Real.sin ((2 * m + 1) * θ) ^ 2

/-- **BHMT Theorem 2**, with the program's query counts. The known `a` and its angle `θ_a` are
public data; the program `aaProgram n m` with `m = ⌊π/4θ_a⌋` is fixed from them; it calls `𝒜`
`m + 1` times, `𝒜⁻¹` `m` times and `S_χ` `m` times, and nothing else; and for every unitary `𝒜`
and every `χ` whose initial success probability is `a`, measuring its final state gives a good
outcome with probability at least `max(1 − a, a)`. -/
def Theorem2 : Prop :=
  ∀ (n : ℕ) (a θ : ℝ), 0 < a → Real.sin θ ^ 2 = a → 0 < θ → θ ≤ Real.pi / 2 →
    let m := ⌊Real.pi / (4 * θ)⌋₊
    (aaProgram n m).calls Box.A Call.fwd = m + 1 ∧
    (aaProgram n m).calls Box.A Call.inv = m ∧
    (aaProgram n m).calls Box.chi Call.fwd = m ∧
    (aaProgram n m).queries = 2 * m + 1 + m ∧
    ∀ (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
      goodProb χ (act U (ket 0)) = a →
      max (1 - a) a ≤ goodProb χ ((aaProgram n m).run (boxes U χ) (ket 0))

/-- The statement of item `AA`: the block `query`'s claim, BHMT Eq. (1) with the two
reflections, the block `aa`'s rotation, BHMT's measurement sentence (p. 7) and BHMT Theorem 2. -/
def Statement : Prop :=
  PhaseFromBit ∧ Iterate ∧ Rotation ∧ MeasureAfter ∧ Theorem2

end

end QCertBench.AA
