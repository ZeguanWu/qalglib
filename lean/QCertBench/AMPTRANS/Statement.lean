import QCertBench.ADDERS.Statement
import QCertBench.QFT.Defs

/-!
# AMPTRANS: amplitude transduction by an inequality test (statement)

Item `AMPTRANS` (`items/AMPTRANS/ITEM.md`), library block `amptrans`: from a register holding the
`n`-bit value `α^(n) = ⌊2^n α⌋`, a uniform superposition in a reference register, a comparison
written to a flag, and the reference unprepared give the component `|0^n⟩_ref |0⟩_flag` the exact
amplitude `α^(n)/2^n`. This file defines the program and states the item's claims; it proves
nothing. `QCertBench.AMPTRANS.Main` states `statement : Statement`.

## Sources

Formulas and figures were checked against rendered PDF pages on 2026-11-02.
* Y. R. Sanders, G. H. Low, A. Scherer, D. W. Berry, *Black-box quantum state preparation without
  arithmetic*, PRL 122, 020502 (2019), arXiv:1807.03206v2 (library source `SLSB18`): Eq. (1) the
  oracle `amp`, `0 ≤ α_ℓ < 1`, `α_ℓ^(n) = ⌊2^n α_ℓ⌋` (p. 1); Eq. (4) `comp` (p. 1); Eqs. (6)–(7)
  (p. 2); the cost sentence "`comp` can be executed using `n` Toffoli gates (non-Clifford) and `n`
  additional qubits", and the space count `3n + 1` (p. 3).
* C. Gidney, *Halving the cost of quantum addition*, Quantum 2, 74 (2018), arXiv:1709.06648v3
  (SLSB18's reference [20]): Fig. 2 (p. 2, the building block, nested once per bit), Fig. 3 (p. 3,
  the temporary logical-AND and its uncomputation by measurement; its caption gives the alternative
  of reversing the computation).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers.** The wires are, in order: `env` (`k` qubits: SLSB18's `out` and anything entangled
  with it), `data` (`n`), `ref` (`n`), `flag` (`1`) and the comparator's `n` additional qubits
  `anc`, so there are `k + 3n + 1` wires. `label e b x f c` is the basis label. Registers hold
  integers through CIRCUIT's `toNat`; digit `i` (least significant first) of an `n`-qubit register
  is its wire `Fin.rev i`.
* **The comparator.** SLSB18 cite Gidney for `comp` without printing a circuit, and Gidney prints an
  adder, not a comparator. `comparator` is Gidney's Fig. 2 nested once per bit: the carries of
  `¬a + b` go into `anc`, the last carry is copied to `flag`, and the nesting is undone. Eq. (4)
  needs `|1⟩` on the flag when `a ≥ b`, hence the `X` on the flag. The lowest block has no incoming
  carry (Gidney: blocks are "specialized based on the fact that they either have no carry input or
  no carry output"), which is the `Option` of `carryCnot`.
* **Measurement.** Gidney's uncomputation (Fig. 3, bottom) measures the AND qubit in the `X` basis
  and applies `CZ` to the two controls on outcome `1`. It is modelled by its branch: `MGate.outcome
  m` is the projection on outcome `m`, so a run with outcome string `m` is a `Circuit MGate` whose
  operator is the branch operator, and whose counts are read off the same list. On outcome `1` the
  AND qubit is also reset by `X`, so that `anc` ends in `|0⟩` (a Clifford gate the figure leaves
  open, since it discards the qubit).
* **Gates and counts.** Toffoli is ARITH's `toffoli`, one gate; each Toffoli here has its target in
  `|0⟩`, which is Gidney's logical-AND. `Cost` counts Toffoli gates, Hadamards and measurements
  apart. No `T` count is claimed.
* **Oracle.** `amp` (Eq. (1)) appears only in `Composite`, as a universally quantified operator with
  the action of Eq. (1), used once and forward.
-/

namespace QCertBench.AMPTRANS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.ADDERS

noncomputable section

/-! ## Runs with measurement outcomes -/

/-- The symbols of a run: a gate, or the projection on outcome `m` of a measured qubit. -/
inductive MGate : ℕ → Type
  /-- An elementary gate. -/
  | gate {k : ℕ} (g : Gate k) : MGate k
  /-- The computational-basis measurement of one qubit, with outcome `m`. -/
  | outcome (m : Fin 2) : MGate 1

/-- The matrix of a symbol: a gate's matrix, or the projection `|m⟩⟨m|`. -/
def MGate.mat : {k : ℕ} → MGate k → Op k
  | _, MGate.gate g => g.mat
  | _, MGate.outcome m => proj ![m]

/-- A circuit of gates, as a run. -/
def lift {M : ℕ} (C : Circuit Gate M) : Circuit MGate M :=
  C.map fun i => ⟨MGate.gate i.gate, i.wires⟩

/-- The operator of a run: the product of its gates and projections, which is the branch operator
of its outcomes; the squared norm of its image of a state is the probability of those outcomes. -/
def evalM {M : ℕ} (C : Circuit MGate M) : Op M :=
  Circuit.eval (fun _ g => MGate.mat g) C

/-- The operator of a circuit of gates. -/
def evalG {M : ℕ} (C : Circuit Gate M) : Op M :=
  Circuit.eval (fun _ g => Gate.mat g) C

/-! ## The comparator (Gidney Figs. 2 and 3) -/

section Blocks

variable {M : ℕ}

/-- A CNOT from the incoming carry, if there is one. -/
def carryCnot (c : Option (Fin M)) (t : Fin M) : Circuit Gate M :=
  match c with
  | none => []
  | some s => cnotC s t

/-- The Hadamard on wire `t`, as a circuit. -/
def hC (t : Fin M) : Circuit Gate M :=
  [QFT.hInstr t]

/-- The controlled-`Z` gate, `ctrl (phase π)`. -/
abbrev czGate : Gate 2 := Gate.ctrl (Gate.phase Real.pi)

/-- `CZ` on the wires `a`, `b`; no instruction if they are equal. -/
def czC (a b : Fin M) : Circuit Gate M :=
  if h : a = b then [] else [⟨czGate, ⟨![a, b], injective_vec2 h⟩⟩]

/-- The first half of Gidney's Fig. 2 for one bit, on the digits `a` (negated, since `a < b` is the
carry out of `¬a + b`) and `b`, with incoming carry `c` and outgoing carry `c'`: an `X` on `a`,
CNOTs from `c` to `a` and `b`, the logical-AND of `a` and `b` into `c'`, and a CNOT from `c` to
`c'`. -/
def blockUp (c : Option (Fin M)) (a b c' : Fin M) : Circuit Gate M :=
  xC a ++ carryCnot c a ++ carryCnot c b ++ toffC a b c' ++ carryCnot c c'

/-- The uncomputation of a logical-AND of `a` and `b` on wire `t` with outcome `m` (Gidney Fig. 3,
bottom): a Hadamard on `t`, its measurement, and on outcome `1` a `CZ` on `a`, `b` and the reset of
`t`. -/
def andUncompute (a b t : Fin M) (m : Fin 2) : Circuit MGate M :=
  lift (hC t) ++ [⟨MGate.outcome m, wire t⟩] ++ if m = 1 then lift (czC a b) ++ lift (xC t) else []

/-- The second half of Fig. 2 for one bit, without the sum: `blockUp` undone, with the logical-AND
uncomputed by measurement with outcome `m`. -/
def blockDown (c : Option (Fin M)) (a b c' : Fin M) (m : Fin 2) : Circuit MGate M :=
  lift (carryCnot c c') ++ andUncompute a b c' m ++ lift (carryCnot c b ++ carryCnot c a ++ xC a)

/-- The step at the center of the nesting: an `X` on the flag, and a CNOT from the last carry. With
no digit at all there is no carry. -/
def flagStep (c : Option (Fin M)) (f : Fin M) : Circuit Gate M :=
  xC f ++ carryCnot c f

/-- Fig. 2 nested once per digit, with measured uncomputation: `A i`, `B i` are digit `i` of the two
numbers, `C i` the carry out of digit `i`, `m i` the outcome of its measurement. -/
def nest (c : Option (Fin M)) (f : Fin M) :
    (k : ℕ) → (Fin k → Fin M) → (Fin k → Fin M) → (Fin k → Fin M) → (Fin k → Fin 2) →
      Circuit MGate M
  | 0, _, _, _, _ => lift (flagStep c f)
  | k + 1, A, B, C, m =>
    lift (blockUp c (A 0) (B 0) (C 0)) ++
      nest (some (C 0)) f k (A ∘ Fin.succ) (B ∘ Fin.succ) (C ∘ Fin.succ) (m ∘ Fin.succ) ++
      blockDown c (A 0) (B 0) (C 0) (m 0)

/-- The same nesting with Gidney's alternative uncomputation (Fig. 3, caption): "simply do the
reverse of the computation circuit". It is a unitary circuit. -/
def nestU (c : Option (Fin M)) (f : Fin M) :
    (k : ℕ) → (Fin k → Fin M) → (Fin k → Fin M) → (Fin k → Fin M) → Circuit Gate M
  | 0, _, _, _ => flagStep c f
  | k + 1, A, B, C =>
    blockUp c (A 0) (B 0) (C 0) ++
      nestU (some (C 0)) f k (A ∘ Fin.succ) (B ∘ Fin.succ) (C ∘ Fin.succ) ++
      reversed (blockUp c (A 0) (B 0) (C 0))

end Blocks

/-! ## Registers -/

/-- The number of wires: `env`, `data`, `ref`, `flag`, `anc`. -/
abbrev Size (k n : ℕ) : ℕ := k + n + n + 1 + n

/-- Digit `i` of the `data` register. -/
def dataW (k n : ℕ) (i : Fin n) : Fin (Size k n) :=
  Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd n (Fin.natAdd k i.rev)))

/-- Digit `i` of the `ref` register. -/
def refW (k n : ℕ) (i : Fin n) : Fin (Size k n) :=
  Fin.castAdd n (Fin.castAdd 1 (Fin.natAdd (k + n) i.rev))

/-- The `flag` qubit. -/
def flagW (k n : ℕ) : Fin (Size k n) :=
  Fin.castAdd n (Fin.natAdd (k + n + n) 0)

/-- The additional qubit that holds the carry out of digit `i`. -/
def ancW (k n : ℕ) (i : Fin n) : Fin (Size k n) :=
  Fin.natAdd (k + n + n + 1) i

/-- The basis label `|e⟩_env |b⟩_data |x⟩_ref |f⟩_flag |c⟩_anc`. -/
def label {k n : ℕ} (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) : Qubits (Size k n) :=
  Fin.append (Fin.append (Fin.append (Fin.append e b) x) ![f]) c

/-- **`comp`** (SLSB18 Eq. (4)) as a run with outcomes `m`: `a` is `ref`, `b` is `data`. -/
def comparator (k n : ℕ) (m : Fin n → Fin 2) : Circuit MGate (Size k n) :=
  nest none (flagW k n) n (refW k n) (dataW k n) (ancW k n) m

/-- `comp` as a unitary circuit, with the reversed uncomputation. -/
def comparatorU (k n : ℕ) : Circuit Gate (Size k n) :=
  nestU none (flagW k n) n (refW k n) (dataW k n) (ancW k n)

/-- The `n` Hadamards on `ref` (SLSB18, before Eq. (7): "with `n` Hadamard gates"). -/
def refH (k n : ℕ) : Circuit Gate (Size k n) :=
  (List.finRange n).map fun i => QFT.hInstr (refW k n i)

/-- **The transduction**, a run with outcomes `m`: prepare `ref`, compare, unprepare `ref`. -/
def run (k n : ℕ) (m : Fin n → Fin 2) : Circuit MGate (Size k n) :=
  lift (refH k n) ++ comparator k n m ++ lift (refH k n)

/-- The transduction as a unitary circuit, with the reversed uncomputation. -/
def runU (k n : ℕ) : Circuit Gate (Size k n) :=
  refH k n ++ comparatorU k n ++ refH k n

/-! ## States -/

/-- The input: any state `φ` of `env` and `data`, with `ref`, `flag` and `anc` in `|0⟩`. -/
def input {k n : ℕ} (φ : State (k + n)) : State (Size k n) :=
  tensor (tensor (tensor φ (ket (0 : Qubits n))) (ket ![(0 : Fin 2)])) (ket (0 : Qubits n))

/-- The flag value of Eq. (4) for `a = x`, `b`: `0` if `x < b`, `1` if `x ≥ b`. -/
def flagBit {n : ℕ} (x b : Qubits n) : Fin 2 :=
  if toNat x < toNat b then 0 else 1

/-- The factor of one run of the measured comparator, `2^{-n/2}`: each outcome string has
probability `2^{-n}`. -/
def branchScale (n : ℕ) : ℂ :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n

/-- The state of Eq. (6) in `env`, `data`, `ref`, `flag`, for any input `φ`:
`2^{-n/2} ∑ φ(e, b) |e⟩|b⟩ (∑_{x<b} |x⟩|0⟩ + ∑_{x≥b} |x⟩|1⟩)`, with `anc` in `|0⟩`. -/
def compState {k n : ℕ} (φ : State (k + n)) : State (Size k n) :=
  ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ •
    ∑ e : Qubits k, ∑ b : Qubits n, ∑ x : Qubits n,
      φ (Fin.append e b) • ket (label e b x (flagBit x b) 0)

/-- The sign of `|x⟩ ↦ |y⟩` under the Hadamards: `(-1)^{x·y}`. -/
def walsh {n : ℕ} (x y : Qubits n) : ℂ :=
  (-1 : ℂ) ^ ∑ i : Fin n, ((x i : ℕ) * (y i : ℕ))

/-- The amplitude of `|y⟩_ref |f⟩_flag` on the data value `b`:
`2^{-n} ∑_x (-1)^{x·y}`, over the `x` whose flag value is `f`. -/
def ampl {n : ℕ} (b y : Qubits n) (f : Fin 2) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ x : Qubits n, if flagBit x b = f then walsh x y else 0

/-- The whole output (Eq. (7), with the state `|ω⟩` written out). -/
def outState {k n : ℕ} (φ : State (k + n)) : State (Size k n) :=
  ∑ e : Qubits k, ∑ b : Qubits n, ∑ y : Qubits n, ∑ f : Fin 2,
    (φ (Fin.append e b) * ampl b y f) • ket (label e b y f 0)

/-! ## Counts -/

/-- Whether a symbol is a Toffoli gate. -/
def isToffoli : (Σ k, MGate k) → Bool
  | ⟨_, MGate.gate (Gate.ctrl (Gate.ctrl Gate.X))⟩ => true
  | _ => false

/-- Whether a symbol is a Hadamard gate. -/
def isHadamard : (Σ k, MGate k) → Bool
  | ⟨_, MGate.gate Gate.H⟩ => true
  | _ => false

/-- Whether a symbol is a measurement. -/
def isMeasurement : (Σ k, MGate k) → Bool
  | ⟨_, MGate.outcome _⟩ => true
  | _ => false

/-- An instruction of a run is a Toffoli gate, a measurement, or one of the Clifford gates `X`,
`H`, `CNOT`, `CZ`. -/
def IsAllowed {M : ℕ} (i : Instr MGate M) : Prop :=
  isToffoli ⟨i.arity, i.gate⟩ = true ∨ isMeasurement ⟨i.arity, i.gate⟩ = true ∨
    (⟨i.arity, i.gate⟩ : Σ k, MGate k) = ⟨1, MGate.gate Gate.X⟩ ∨
    (⟨i.arity, i.gate⟩ : Σ k, MGate k) = ⟨1, MGate.gate Gate.H⟩ ∨
    (⟨i.arity, i.gate⟩ : Σ k, MGate k) = ⟨2, MGate.gate Gate.CNOT⟩ ∨
    (⟨i.arity, i.gate⟩ : Σ k, MGate k) = ⟨2, MGate.gate czGate⟩

/-! ## Claims -/

/-- **Eq. (4), `comp`.** On any basis state with `anc` in `|0⟩`, whatever the outcomes `m`, the run
of the comparator gives `|e⟩|b⟩|x⟩|f ⊕ [x ≥ b]⟩|0⟩`, times `2^{-n/2}`; the unitary form gives the
same state with no factor. Eq. (4) is the case `f = 0`, where the flag is `0` if `x < b` and `1` if
`x ≥ b`; the printed definition does not say what happens on a flag in `|1⟩`. -/
def Comparison : Prop :=
  ∀ (k n : ℕ) (e : Qubits k) (b x : Qubits n) (f : Fin 2),
    (∀ m : Fin n → Fin 2,
      act (evalM (comparator k n m)) (ket (label e b x f 0)) =
        branchScale n • ket (label e b x (f + flagBit x b) 0)) ∧
    act (evalG (comparatorU k n)) (ket (label e b x f 0)) =
      ket (label e b x (f + flagBit x b) 0)

/-- **Eq. (6).** After the Hadamards on `ref` and the comparator, for any input, jointly with `env`,
`data` keeping its value. -/
def AfterComparison : Prop :=
  ∀ (k n : ℕ) (φ : State (k + n)) (m : Fin n → Fin 2),
    act (evalM (lift (refH k n) ++ comparator k n m)) (input φ) = branchScale n • compState φ

/-- **Eq. (7), the whole output.** For any input and any outcomes, the run gives `2^{-n/2} |out⟩`;
the unitary form gives `|out⟩`; and `|out⟩` has the norm of the input, so that each outcome string
has probability `2^{-n}` on a unit input. -/
def Output : Prop :=
  ∀ (k n : ℕ) (φ : State (k + n)),
    (∀ m : Fin n → Fin 2, act (evalM (run k n m)) (input φ) = branchScale n • outState φ) ∧
    act (evalG (runU k n)) (input φ) = outState φ ∧
    ‖outState φ‖ = ‖φ‖

/-- **The amplitudes of Eq. (7).** `|0^n⟩_ref |0⟩_flag` has amplitude exactly `b/2^n`. The failure
branches are: `|0^n⟩_ref |1⟩_flag` with `(2^n - b)/2^n`, and for `y ≠ 0` the amplitudes on the two
flag values are opposite. -/
def Amplitudes : Prop :=
  ∀ (n : ℕ) (b : Qubits n),
    ampl b 0 0 = (toNat b : ℂ) / 2 ^ n ∧
    ampl b 0 1 = ((2 : ℂ) ^ n - (toNat b : ℂ)) / 2 ^ n ∧
    ∀ y : Qubits n, y ≠ 0 → ampl b y 1 = -ampl b y 0

/-- **The value and the amplitude** (Eq. (1); SLSB18 p. 3: "this error scales as `2^{-n}`"). For
`0 ≤ α < 1`, `⌊2^n α⌋` fits in `n` bits, `⌊2^n α⌋/2^n` is below `α` by less than `2^{-n}`, and it is
at most `1 - 2^{-n}`. A local derivation. -/
def Approximation : Prop :=
  ∀ (n : ℕ) (α : ℝ), 0 ≤ α → α < 1 →
    ⌊(2 : ℝ) ^ n * α⌋₊ < 2 ^ n ∧
    0 ≤ α - (⌊(2 : ℝ) ^ n * α⌋₊ : ℝ) / 2 ^ n ∧
    α - (⌊(2 : ℝ) ^ n * α⌋₊ : ℝ) / 2 ^ n < 1 / 2 ^ n ∧
    (⌊(2 : ℝ) ^ n * α⌋₊ : ℝ) / 2 ^ n ≤ 1 - 1 / 2 ^ n

/-- **Eqs. (1), (6), (7) together, with the oracle.** Let `U` be any operator with the action of
`amp` (Eq. (1), bitwise `⊕` being `+` in `Fin 2`) for values `⌊2^n α_e⌋`, `0 ≤ α_e < 1`. For any
coefficients `c` (SLSB18: `c_ℓ = 1/√d` on `d` labels), writing the values with `U` once and running
the transduction gives `2^{-n/2}` times `∑_e c_e (α_e^(n)/2^n) |e⟩|α_e^(n)⟩|0^n⟩|0⟩|0⟩ + |ω⟩`, where
`|ω⟩` has no part with `ref` and `flag` in `|0^n⟩|0⟩`, and each `α_e^(n)/2^n` is below `α_e` by less
than `2^{-n}`. -/
def Composite : Prop :=
  ∀ (k n : ℕ) (α : Qubits k → ℝ) (val : Qubits k → Qubits n) (U : Op (k + n)) (c : Qubits k → ℂ)
    (m : Fin n → Fin 2),
    (∀ e, 0 ≤ α e ∧ α e < 1) →
    (∀ e, toNat (val e) = ⌊(2 : ℝ) ^ n * α e⌋₊) →
    (∀ (e : Qubits k) (z : Qubits n),
      act U (ket (Fin.append e z)) = ket (Fin.append e (z + val e))) →
    ∃ ω : State (Size k n),
      act (evalM (run k n m)) (input (act U (∑ e, c e • ket (Fin.append e (0 : Qubits n))))) =
        branchScale n •
          ((∑ e, (c e * ((toNat (val e) : ℂ) / 2 ^ n)) • ket (label e (val e) 0 0 0)) + ω) ∧
      (∀ (e : Qubits k) (b a : Qubits n), ω (label e b 0 0 a) = 0) ∧
      ∀ e, 0 ≤ α e - (toNat (val e) : ℝ) / 2 ^ n ∧ α e - (toNat (val e) : ℝ) / 2 ^ n < 1 / 2 ^ n

/-- **The cost.** For every outcome string, so on every run: the comparator has exactly `n` Toffoli
gates, as SLSB18 p. 3 prints it, with `n` additional qubits; the whole transduction has `n` Toffoli
gates, `2n` Hadamards on `ref` and `n` more for the measurements, `n` measurements, and otherwise
only `X`, `CNOT` and `CZ`; `data`, `ref`, `flag` and `anc` are `3n + 1` qubits. The unitary form has
`2n` Toffoli gates, `2n` Hadamards and no measurement. Toffoli gates are counted one each; no `T`
count is claimed. -/
def Cost : Prop :=
  ∀ (k n : ℕ),
    (∀ m : Fin n → Fin 2,
      Circuit.count (fun j s => isToffoli ⟨j, s⟩) (comparator k n m) = n ∧
      Circuit.count (fun j s => isToffoli ⟨j, s⟩) (run k n m) = n ∧
      Circuit.count (fun j s => isHadamard ⟨j, s⟩) (run k n m) = 3 * n ∧
      Circuit.count (fun j s => isMeasurement ⟨j, s⟩) (run k n m) = n ∧
      ∀ i ∈ run k n m, IsAllowed i) ∧
    Circuit.count (fun j s => isToffoli ⟨j, s⟩) (lift (comparatorU k n)) = 2 * n ∧
    Circuit.count (fun j s => isToffoli ⟨j, s⟩) (lift (runU k n)) = 2 * n ∧
    Circuit.count (fun j s => isHadamard ⟨j, s⟩) (lift (runU k n)) = 2 * n ∧
    Circuit.count (fun j s => isMeasurement ⟨j, s⟩) (lift (runU k n)) = 0 ∧
    Size k n = k + (3 * n + 1)

/-- The statement of item `AMPTRANS`. -/
def Statement : Prop :=
  Comparison ∧ AfterComparison ∧ Output ∧ Amplitudes ∧ Approximation ∧ Composite ∧ Cost

end

end QCertBench.AMPTRANS
