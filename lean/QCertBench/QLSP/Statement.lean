import QCertBench.QLSP.Model

/-!
# QLSP: the quantum linear systems problem (statement)

Item `QLSP` (`items/QLSP/ITEM.md`), library block `qlsp` with the input block `stateprep`. The
definitions are in `QCertBench.QLSP.Model` and `QCertBench.QLSP.StatePrep`, whose headers record
the model and quote the sources. This file states; it proves nothing.
`QCertBench.QLSP.Main` states `statement : Statement`, which step 3 proves.

## What is stated

The block is a problem definition, so the item is mostly its definitions. The claims below are
what the sources say about those definitions, each with its locator:

* `Invertible`: de Wolf §10.1 assumes `A` invertible "in order to guarantee the existence of a
  unique solution vector `x`", and footnote 1: "the assumption that `A` is invertible is
  equivalent to having a finite condition number". The QLSP promise makes `A` invertible.
* `TargetUnit`: the target `|x⟩ = A⁻¹|b⟩/‖A⁻¹|b⟩‖` is a state, a unit vector (de Wolf: "the
  `n`-qubit state `|x⟩`"; Lin Lin (4.36); DHM (67); CKS (3)).
* `TargetsAgree`: the sources' targets are the same vector. de Wolf: `|x⟩ := x/‖x‖` for the
  solution of `Ax = b`, "which is then just `A⁻¹b`"; DHM (66)–(67) and CKS (3): `x := A⁻¹b` for
  an unnormalized `b`, `|b⟩ := b/‖b‖`, `|x⟩ := x/‖x‖`; Lin Lin (4.36): `A⁻¹|b⟩/‖A⁻¹|b⟩‖`.
* `ConditionNorm`: for Hermitian `A`, the spectrum condition is HHL's "`‖A‖ ≤ 1` and
  `‖A⁻¹‖ ≤ κ`" (HHL App. A; de Wolf §10.1: "smallest singular value is `≥ 1/κ` while the largest
  is `≤ 1`. In other words, all eigenvalues of `A` lie in the interval `[−1, −1/κ] ∪ [1/κ, 1]`";
  CKS p. 3: "Since `A` is Hermitian, its singular values and eigenvalues are equal in
  magnitude"). `‖·‖` is the operator norm (the largest singular value).
* `ErrorConvention`: HHL App. A, "`‖|α⟩ − |β⟩‖ = √(2(1 − Re⟨α|β⟩))`" for states.

Not stated (reasons in `ITEM.md`): de Wolf's remark that the methods extend to singular `A` with
the Moore–Penrose pseudoinverse, and the reduction of non-Hermitian `A` to Hermitian `A` (de Wolf
Exercise 1, Lin Lin (4.33)–(4.34), CKS footnote 1, block `dilation`); CKS's remarks after
Problem 1 on repeating the procedure (issue QLSP-3); DHM's "unit determinant" (issue QLSP-1);
HHL's remark that errors of `B` "necessarily translate directly into errors in the final state".
-/

namespace QCertBench.QLSP

open QCertBench.CIRCUIT Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-- **de Wolf §10.1 and footnote 1**: the QLSP promise makes `A` invertible. -/
def Invertible : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (A : Op n), IsQLSPMatrix κ A → IsUnit A

/-- **The target is a state** (de Wolf §10.1; Lin Lin (4.36); DHM (67); CKS (3)): for invertible
`A` and `b ≠ 0`, `‖A⁻¹|b⟩/‖A⁻¹|b⟩‖‖ = 1`. -/
def TargetUnit : Prop :=
  ∀ (n : ℕ) (A : Op n) (b : State n), IsUnit A → b ≠ 0 → ‖solState A b‖ = 1

/-- **The sources' targets agree** (de Wolf §10.1; DHM (66)–(67); CKS (3); Lin Lin (4.36)): if
`A` is invertible, `b ≠ 0` and `Ax = b`, then `A⁻¹|b⟩/‖A⁻¹|b⟩‖` with `|b⟩ = b/‖b‖` is `x/‖x‖`. -/
def TargetsAgree : Prop :=
  ∀ (n : ℕ) (A : Op n) (b x : State n), IsUnit A → b ≠ 0 → act A x = b →
    solState A (((‖b‖ : ℂ))⁻¹ • b) = ((‖x‖ : ℂ))⁻¹ • x

/-- **The spectrum condition in operator norms** (de Wolf §10.1, "In other words"; HHL App. A;
CKS p. 3): for Hermitian `A` and `κ ≥ 1`, `A` satisfies the QLSP promise exactly when `A` is
invertible, `‖A‖ ≤ 1` and `‖A⁻¹‖ ≤ κ`. -/
def ConditionNorm : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (A : Op n), 1 ≤ κ → A.IsHermitian →
    (IsQLSPMatrix κ A ↔ IsUnit A ∧ ‖A‖ ≤ 1 ∧ ‖A⁻¹‖ ≤ κ)

/-- **HHL App. A, the error convention**: for states `α`, `β`,
`‖α − β‖ = √(2(1 − Re⟨α|β⟩))`. -/
def ErrorConvention : Prop :=
  ∀ (N : ℕ) (α β : State N), ‖α‖ = 1 → ‖β‖ = 1 →
    ‖α - β‖ = Real.sqrt (2 * (1 - (⟪α, β⟫_ℂ).re))

/-- The statement of item `QLSP`: what the sources say about the QLSP's definitions. -/
def Statement : Prop :=
  Invertible ∧ TargetUnit ∧ TargetsAgree ∧ ConditionNorm ∧ ErrorConvention

end QCertBench.QLSP
