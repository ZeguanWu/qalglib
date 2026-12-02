import QCertBench.QLSP.Model
import QCertBench.BLOCKENC.Model

/-!
# CASQLSP: the general linear system and the oracles of Costa et al. Theorem 19 (definitions)

Item `CASQLSP` (`items/CASQLSP/ITEM.md`), library block `casqlsp` (family AQLSA). This file only
defines; it states and proves nothing. `QCertBench.CASQLSP.Statement` states the item's claim about
these definitions. Every definition below is part of the frozen statement.

## Source

**CAS22** (P. C. S. Costa, D. An, Y. R. Sanders, Y. Su, R. Babbush, D. W. Berry, *Optimal scaling
quantum linear systems solver via discrete adiabatic theorem*, arXiv:2111.08152v1), checked on
renders of the PDF pages:
* **Theorem 19** (p. 27): "Let `Ax = b` be a system of linear equations, where `A` is an `N`-by-`N`
  matrix with `‖A‖ = 1` and `‖A⁻¹‖ = κ`. Given an oracle block encoding the operator `A` and an oracle
  preparing `|b⟩`, there exists a quantum algorithm which produces the normalized state `|A⁻¹b⟩` to
  within error `ε` using a number `𝒪(κ log(1/ε))` (162) of oracle calls."
* Its proof (p. 27): "we use standard assumptions that access to the oracles includes forward,
  reverse, and controlled uses"; "In the case of success, one has produced the state `|A⁻¹b⟩` to
  within norm-distance `ε`. In the case of failure of the filtering, repeat the procedure. Since the
  probability of success may be made at least `1/2` …, the adiabatic and filtering steps need only be
  applied 2 times on average before success."
* Appendix E (p. 41): the oracles: `_a⟨0|U_A|0⟩_a = A` (E1), "acts on an ancilla denoted with
  subscript `a` and the system", and `U_b|0⟩ = |b⟩` (E2).
* §IV.A (p. 18): "for `A ∈ ℂ^{N×N}` an invertible matrix with `‖A‖ = 1`, and a normalized vector
  `|b⟩ ∈ ℂ^N` the goal is to prepare a normalized state `|x̃⟩`, which is an approximation of
  `|x⟩ = A⁻¹|b⟩/‖A⁻¹|b⟩‖`. For precision of the approximation, we require `‖|x̃⟩ − |x⟩‖ ≤ ε`."

## Model (each point is a reading choice in `ITEM.md`)

* **The matrix** (`IsCondMatrix`): `A` is any complex `2ⁿ × 2ⁿ` matrix (item `QLSP`'s registers; the
  source's `N`-by-`N`), not necessarily Hermitian, invertible, with `‖A‖ ≤ 1` and `‖A⁻¹‖ ≤ κ`, `κ ≥ 1`,
  in the `L²` operator norm. The printed `‖A‖ = 1`, `‖A⁻¹‖ = κ` is the case of equality; the proof
  uses only the inequalities. For Hermitian `A` this is item `QLSP`'s `IsQLSPMatrix`
  (`QLSP.ConditionNorm`).
* **The oracles** are item `QLSP`'s two kinds of black boxes in item `AA`'s query model:
  `prep` is `U_b` on `n + 0` qubits (`StatePrep.IsStatePrep` with no garbage register, so
  `U_b|0⟩ = |b⟩` up to a phase of modulus one, (E2)); the one box of `A`, `aBox`, is `U_A` on
  `s + n` qubits, its `s` ancillas first, an exact `(1, s, 0)`-block-encoding of `A` (item
  `BLOCKENC`'s `IsBlockEncoding`, (E1)). Both are granted inverse and controlled access
  (`fullAccess`), as the proof says.
* **Solving** (`SolvesGen`) is item `QLSP`'s `Solves` with `IsCondMatrix` in place of the Hermitian
  promise `IsQLSPMatrix`: a program fixed before `A`, `b` and the boxes runs from `|0⟩`; measuring the
  flag wires `w` gives the outcome `a` with probability at least `p`, and the state it leaves holds
  `solState A b` on the first `n` wires up to `ε`, jointly with any unit state of the other wires
  (`QLSP.IsApproxOutput`).
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.StatePrep QCertBench.QLSP
  QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-- **The matrix of Theorem 19** (CAS22 p. 27; §IV.A, p. 18): `κ ≥ 1`, `A` is invertible, and
`‖A‖ ≤ 1`, `‖A⁻¹‖ ≤ κ` in the `L²` operator norm. `A` need not be Hermitian. -/
def IsCondMatrix (κ : ℝ) (A : Op n) : Prop :=
  1 ≤ κ ∧ IsUnit A ∧ ‖A‖ ≤ 1 ∧ ‖A⁻¹‖ ≤ κ

/-- The boxes of the algorithm: `prep` (`Sum.inl ()`) is `U_b`, and `aBox` (`Sum.inr ()`) is `U_A`. -/
abbrev ABox : Type := QLSP.Box Unit

/-- The box `U_A`. -/
abbrev aBox : ABox := Sum.inr ()

/-- Box sizes: `U_b` on `n + 0` qubits, `U_A` on `s + n` qubits (its `s` ancillas first). -/
abbrev boxSizes (n s : ℕ) : ABox → ℕ :=
  QLSP.boxSize n 0 (fun _ : Unit => s + n)

/-- Forward, inverse, controlled and controlled-inverse access (CAS22 p. 27: "access to the oracles
includes forward, reverse, and controlled uses"). -/
def fullAccess : Access :=
  ⟨true, true⟩

/-- Both boxes have `fullAccess`. -/
abbrev boxAccess : ABox → Access :=
  QLSP.boxAcc fullAccess (fun _ : Unit => fullAccess)

/-- The access promise on `U_A` (CAS22 (E1)): it is an exact `(1, s, 0)`-block-encoding of `A`,
`(⟨0^s| ⊗ I) U_A (|0^s⟩ ⊗ I) = A`, which makes it unitary. -/
def HasBlockEnc (s : ℕ) (A : Op n) (UA : ∀ _ : Unit, Op (s + n)) : Prop :=
  IsBlockEncoding 1 s 0 A (UA ())

/-- **An algorithm solves the QLSP for general matrices.** Item `QLSP`'s `Solves`, word for word,
with the promise `IsCondMatrix` (any invertible `A` with `‖A‖ ≤ 1`, `‖A⁻¹‖ ≤ κ`) in place of the
Hermitian promise `IsQLSPMatrix`: for every such `A`, every unit vector `b`, every `B` that prepares
`|b⟩` and all unitary boxes `UA` of `A` with `HasA A UA`, the run from `|0^{n+m}⟩` gives outcome `a`
on the wires `w` with probability at least `p`, and the state it leaves satisfies
`IsApproxOutput ε (solState A b)`. The program is fixed before `A`, `b` and the boxes. -/
def SolvesGen {ι : Type} {sizeA : ι → ℕ} {accB : Access} {accA : ι → Access} {g m k : ℕ}
    (HasA : Op n → (∀ i, Op (sizeA i)) → Prop) (κ ε p : ℝ)
    (P : Program (QLSP.Box ι) (QLSP.boxSize n g sizeA) (QLSP.boxAcc accB accA) (n + m))
    (w : Fin k ↪ Fin (n + m)) (a : Qubits k) : Prop :=
  ∀ (A : Op n) (b : State n) (B : Op (n + g)) (UA : ∀ i, Op (sizeA i)),
    IsCondMatrix κ A → ‖b‖ = 1 → IsStatePrep b B →
    (∀ i, UA i ∈ unitaryGroup (Qubits (sizeA i)) ℂ) → HasA A UA →
    p ≤ prob (measProj w) (P.run (QLSP.boxes B UA) (ket 0)) a ∧
      IsApproxOutput ε (solState A b) (post (measProj w) (P.run (QLSP.boxes B UA) (ket 0)) a)

end

end QCertBench.CASQLSP
