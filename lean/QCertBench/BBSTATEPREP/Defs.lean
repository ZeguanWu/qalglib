import QCertBench.AMPTRANS.Statement
import QCertBench.AA.Statement

/-!
# BBSTATEPREP: black-box state preparation without arithmetic (definitions)

Item `BBSTATEPREP` (`items/BBSTATEPREP/ITEM.md`), library block `bbstateprep`, the second target of
family SP. This file only defines; it states and proves nothing, except the injectivity of one
embedding of wires. `QCertBench.BBSTATEPREP.Statement` states the item's claims. Every definition
below is part of the frozen statement.

## Source

Y. R. Sanders, G. H. Low, A. Scherer, D. W. Berry, *Black-box quantum state preparation without
arithmetic*, PRL 122, 020502 (2019), arXiv:1807.03206v2 (library source `SLSB18`), checked on
rendered pages:
* p. 1: `amp|ℓ⟩|z⟩ := |ℓ⟩|z ⊕ α_ℓ^(n)⟩` with `0 ≤ α_ℓ < 1`, `α_ℓ^(n) = ⌊2^n α_ℓ⌋` (Eq. (1)); the target
  `|target⟩ := (1/‖α‖₂) ∑_{ℓ=0}^{d−1} α_ℓ|ℓ⟩` (Eq. (2)); the three steps: prepare `out` "in a uniform
  superposition of all computational basis states", "use `amp` to write the target amplitude to a
  new `n`-qubit register called `data`", and amplitude transduction.
* p. 2: transduction by `comp` (Eq. (7), item AMPTRANS); "The remainder of the algorithm works as
  before, except that success is indicated by zero on both `flag` and `ref`"; "before": amplitude
  amplification "where the register `flag` indicates the correct subspace. Following amplitude
  amplification, reset the `data` register by applying `amp` once more".
* p. 3: "Each round of amplitude amplification uses `amp` and its inverse once, then `amp` is used
  once after amplitude amplification to reset `data`"; "the number of rounds of amplitude
  amplification is `≈ (π/4)√d/‖α‖₂`"; "Each round of amplitude amplification uses `comp` and the
  oracle `amp` twice."
* p. 4: "the output of our algorithm is exactly proportional to `∑_ℓ α_ℓ^(n)|ℓ⟩`"; the error from the
  exact coefficients "scales as `2^{−n}`".

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are AMPTRANS's, in order: `out` (`k` qubits, so `d = 2^k` labels), `data` (`n`),
  `ref` (`n`), `flag` (`1`) and the comparator's `anc` (`n`): `AMPTRANS.Size k n` wires, with basis
  labels `AMPTRANS.label`.
* **The oracle** `amp` is the only black box: a universally quantified operator on `out ⊗ data` with
  the action of Eq. (1). It is called through the query model's box symbols with no inverse and no
  controlled access (`ampAccess`). Eq. (1) makes it its own inverse, so "`amp` and its inverse" are
  two forward calls.
* **The comparator is measured.** Each transduction is AMPTRANS's `run`: `n` Hadamards on `ref`, the
  comparator with Gidney's measured uncomputation, `n` Hadamards. A run of the whole algorithm is a
  list of gates, measurement projections (AMPTRANS's `MGate`) and oracle calls, one list for each
  outcome vector `o`: one outcome string per comparator, `2m + 1` comparators for `m` rounds. Its
  operator is the branch operator; its counts are read off the same list.
* **Amplitude amplification** is item AA's iterate `Q = −𝒜 S₀ 𝒜⁻¹ S_χ`. `𝒜` is the three steps
  (`prepA`, operator `prepOp`), `𝒜⁻¹` the same steps in reverse order (`unprepA`; the Hadamards, `amp`
  and the transduction are self-inverse), `S_χ` the phase flip of "zero on both `flag` and `ref`"
  (`goodχ`), and `S₀` the reflection about `|0⟩` of all wires. Both reflections are built from
  elementary gates with AA's `zeroRefl`.
* **Success** is measuring `ref` and `flag` in the computational basis after the reset and seeing
  `0`; the state of `out` is then read off.
-/

namespace QCertBench.BBSTATEPREP

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AMPTRANS

noncomputable section

/-! ## Wires -/

/-- The wires of `out ⊗ data`: the first `k + n` wires. -/
def edW (k n : ℕ) : Fin (k + n) ↪ Fin (Size k n) :=
  (Fin.castAddEmb n).trans ((Fin.castAddEmb 1).trans (Fin.castAddEmb n))

/-- The wires of `out`: the first `k` wires. -/
def outW (k n : ℕ) : Fin k ↪ Fin (Size k n) :=
  (Fin.castAddEmb n).trans (edW k n)

/-- The wires of `ref` and `flag`, in this order: wires `k + n, …, k + 2n`. -/
def rfW (k n : ℕ) : Fin (n + 1) ↪ Fin (Size k n) :=
  ⟨fun j => ⟨k + n + j, by have := j.isLt; show k + n + (j : ℕ) < k + n + n + 1 + n; omega⟩,
    fun a b h => by
    have h' := congrArg Fin.val h
    dsimp at h'
    exact Fin.ext (by omega)⟩

/-! ## Programs with measured comparators and the oracle -/

/-- The oracle's access: forward calls only. -/
def ampAccess : Access :=
  ⟨false, false⟩

/-- The symbols of a run: a symbol of an AMPTRANS run (a gate, or the projection on an outcome of a
measured qubit), or a call of the oracle `amp` on `k + n` wires. -/
inductive BSym (k n : ℕ) : ℕ → Type
  /-- A gate or a measurement outcome. -/
  | run {j : ℕ} (g : MGate j) : BSym k n j
  /-- A call of the oracle, through the query model's box symbols. -/
  | box {j : ℕ} (s : BoxSym (k + n) ampAccess j) : BSym k n j

/-- The operator of a symbol when the oracle is `U`. -/
def BSym.mat {k n : ℕ} (U : Op (k + n)) : {j : ℕ} → BSym k n j → Op j
  | _, BSym.run g => g.mat
  | _, BSym.box s => s.mat U

/-- A run on the registers of `SLSB18`. -/
abbrev BProgram (k n : ℕ) : Type :=
  Circuit (BSym k n) (Size k n)

/-- The operator of a run when the oracle is `U`: the branch operator of its outcomes. -/
def BProgram.eval {k n : ℕ} (U : Op (k + n)) (P : BProgram k n) : Op (Size k n) :=
  Circuit.eval (fun _ s => BSym.mat U s) P

/-- An AMPTRANS run as a run here. -/
def ofRun {k n : ℕ} (C : Circuit MGate (Size k n)) : BProgram k n :=
  C.map fun i => ⟨BSym.run i.gate, i.wires⟩

/-- A circuit of gates as a run here. -/
def ofGates {k n : ℕ} (C : Circuit Gate (Size k n)) : BProgram k n :=
  ofRun (lift C)

/-- A call of `amp` on `out ⊗ data`. -/
def callAmp (k n : ℕ) : Instr (BSym k n) (Size k n) :=
  ⟨BSym.box BoxSym.fwd, edW k n⟩

/-! ## The algorithm -/

/-- Step 1: a Hadamard on each wire of `out`, the uniform superposition of `d = 2^k` labels. -/
def outH (k n : ℕ) : Circuit Gate (Size k n) :=
  (List.finRange k).map fun i => QFT.hInstr (outW k n i)

/-- `𝒜` with the outcome string `o` for its comparator: the uniform superposition on `out`, `amp`
writes `data`, and the transduction (AMPTRANS's `run`). -/
def prepA (k n : ℕ) (o : Fin n → Fin 2) : BProgram k n :=
  ofGates (outH k n) ++ [callAmp k n] ++ ofRun (run k n o)

/-- `𝒜⁻¹` with the outcome string `o`: the same steps in reverse order (each is its own inverse). -/
def unprepA (k n : ℕ) (o : Fin n → Fin 2) : BProgram k n :=
  ofRun (run k n o) ++ [callAmp k n] ++ ofGates (outH k n)

/-- `S_χ`, the sign flip of the labels with `ref` and `flag` in `|0⟩` ("success is indicated by zero
on both `flag` and `ref`"): AA's `zeroRefl` on those `n + 1` wires (`2|0⟩⟨0| − I`), then `−I`. -/
def reflGood (k n : ℕ) : Circuit Gate (Size k n) :=
  Circuit.mapWires (rfW k n) (AA.zeroRefl (n + 1) ++ AA.negOne n)

/-- `−S₀ = 2|0⟩⟨0| − I` on all wires, AA's `zeroRefl`. -/
def reflZero (k n : ℕ) : Circuit Gate (Size k n) :=
  AA.zeroRefl (Size k n)

/-- One round of amplitude amplification, `Q = −𝒜 S₀ 𝒜⁻¹ S_χ`, in time order: `S_χ`, `𝒜⁻¹`, `−S₀`, `𝒜`
(AA's `iterProg`), with the outcome strings `o₁`, `o₂` for its two comparators. -/
def round (k n : ℕ) (o₁ o₂ : Fin n → Fin 2) : BProgram k n :=
  ofGates (reflGood k n) ++ unprepA k n o₁ ++ ofGates (reflZero k n) ++ prepA k n o₂

/-- **The algorithm** with `m` rounds and the outcome vector `o`, one outcome string for each of its
`2m + 1` comparators: `𝒜`, `m` rounds, and the reset of `data` by `amp`. -/
def bbRun (k n m : ℕ) (o : Fin (2 * m + 1) → Fin n → Fin 2) : BProgram k n :=
  prepA k n (o ⟨0, by omega⟩) ++
    ((List.finRange m).map fun r : Fin m =>
      round k n (o ⟨2 * r + 1, by have := r.isLt; omega⟩)
        (o ⟨2 * r + 2, by have := r.isLt; omega⟩)).flatten ++
    [callAmp k n]

/-! ## The operators for amplitude amplification -/

/-- The operator of `𝒜` with the unitary comparator: Hadamards on `out`, `amp`, AMPTRANS's `runU`. -/
def prepOp {k n : ℕ} (U : Op (k + n)) : Op (Size k n) :=
  evalG (runU k n) * embed (edW k n) U * evalG (outH k n)

/-- The good labels: `ref` and `flag` in `|0⟩`. -/
def goodχ (k n : ℕ) (z : Qubits (Size k n)) : Fin 2 :=
  if ∀ j, z (rfW k n j) = 0 then 1 else 0

/-! ## States and probabilities -/

/-- `α̃_ℓ = 2^{−n} α_ℓ^(n)`, the value the oracle writes, as a real number. -/
def tilde {k n : ℕ} (val : Qubits k → Qubits n) (e : Qubits k) : ℝ :=
  (toNat (val e) : ℝ) / 2 ^ n

/-- The Euclidean norm `‖v‖₂` of a real vector on the labels. -/
def norm2 {k : ℕ} (v : Qubits k → ℝ) : ℝ :=
  Real.sqrt (∑ e, v e ^ 2)

/-- The state `v/‖v‖₂ = (1/‖v‖₂) ∑_ℓ v_ℓ |ℓ⟩` on `out` (Eq. (2) for `v = α`). -/
def normalized {k : ℕ} (v : Qubits k → ℝ) : State k :=
  ((norm2 v : ℝ) : ℂ)⁻¹ • ∑ e, ((v e : ℝ) : ℂ) • ket e

/-- A state `ψ` of `out`, with every other register in `|0⟩`. -/
def placed {k n : ℕ} (ψ : State k) : State (Size k n) :=
  ∑ e, ψ e • ket (label e 0 0 0 0)

/-- The probability of success: over all outcome vectors of the comparators, the probability of
those outcomes and of `0` on `ref` and `flag` at the end (CIRCUIT's Born rule). -/
def succProb (k n m : ℕ) (U : Op (k + n)) : ℝ :=
  ∑ o : Fin (2 * m + 1) → Fin n → Fin 2,
    prob (measProj (rfW k n)) (act ((bbRun k n m o).eval U) (ket 0)) 0

/-! ## Counts -/

/-- Whether a symbol is a call of `amp`. -/
def isAmp {k n : ℕ} : (j : ℕ) → BSym k n j → Bool
  | _, BSym.run _ => false
  | _, BSym.box _ => true

/-- Whether a symbol is a Toffoli gate (AMPTRANS's `isToffoli`). -/
def isToff {k n : ℕ} : (j : ℕ) → BSym k n j → Bool
  | j, BSym.run g => isToffoli ⟨j, g⟩
  | _, BSym.box _ => false

/-- Whether a symbol is a measurement (AMPTRANS's `isMeasurement`). -/
def isMeas {k n : ℕ} : (j : ℕ) → BSym k n j → Bool
  | j, BSym.run g => isMeasurement ⟨j, g⟩
  | _, BSym.box _ => false

end

end QCertBench.BBSTATEPREP
