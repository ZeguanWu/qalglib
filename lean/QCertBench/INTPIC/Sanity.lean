import QCertBench.INTPIC.Statement

/-!
# INTPIC: sanity checks

Checks of the definitions in `QCertBench.INTPIC.Statement` and of the non-vacuity of its claims.
Not used by the proof.

* `B = 0`: the rotated operator of CSTWZ (12) and LW's `H_I` vanish (`rotated_zero`,
  `interactionH_zero`); the hypotheses of `Lemma2` hold for any continuous `A` with `B = 0`
  (`lemma2_hyps`).
* `A`, `B` commuting: `H_I(s) = B` for every `s` (`interactionH_of_commute`), and the rotated operator
  of a constant commuting pair is `B` (`rotated_const_of_commute`, with item TORDERED's constant case
  as a hypothesis, since this file proves nothing about `texp`).
* The hypotheses of LW's claims hold together: Hermitian `A`, `B` and a solution `ψ = 0` of the
  Schrödinger equation (`lw_hyps`).
-/

namespace QCertBench.INTPIC.Sanity

open Matrix QCertBench.TORDERED QCertBench.INTPIC
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `B = 0`: the rotated operator is `0`. -/
theorem rotated_zero (A : ℝ → Matrix ι ι ℂ) (τ : ℝ) : rotated A (fun _ => 0) τ = 0 := by
  simp [rotated]

/-- `B = 0`: `H_I = 0`. -/
theorem interactionH_zero (A : Matrix ι ι ℂ) (s : ℝ) : interactionH A 0 s = 0 := by
  simp [interactionH]

/-- `Lemma2`'s hypotheses hold for every continuous `A` with `B = 0`. -/
theorem lemma2_hyps {A : ℝ → Matrix ι ι ℂ} (hA : Continuous A) :
    Continuous A ∧ Continuous (fun _ : ℝ => (0 : Matrix ι ι ℂ)) :=
  ⟨hA, continuous_const⟩

/-- `e^{x}e^{−x} = 1`. -/
lemma exp_mul_exp_neg (x : Matrix ι ι ℂ) : NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
  rw [← Matrix.exp_add_of_commute x (-x) (Commute.neg_right (Commute.refl x)), add_neg_cancel,
    NormedSpace.exp_zero]

/-- `A`, `B` commuting: `H_I(s) = e^{iAs}Be^{−iAs} = B`. -/
theorem interactionH_of_commute {A B : Matrix ι ι ℂ} (h : Commute A B) (s : ℝ) :
    interactionH A B s = B := by
  have hc : Commute (NormedSpace.exp ((Complex.I * (s : ℂ)) • A)) B :=
    (h.smul_left _).exp_left
  rw [interactionH, schr, hc.eq, Matrix.mul_assoc,
    show (-(Complex.I * (s : ℂ))) • A = -((Complex.I * (s : ℂ)) • A) by rw [neg_smul],
    exp_mul_exp_neg, Matrix.mul_one]

/-- Constant commuting `A`, `B`: the rotated operator is `B`, given TORDERED's constant case
`exp_T(∫₀^τ A) = e^{τA}` (TORDERED's `ConstantCase`, a hypothesis here). -/
theorem rotated_const_of_commute {A B : Matrix ι ι ℂ} (h : Commute A B)
    (hconst : ∀ τ : ℝ, texp (fun _ => A) 0 τ = NormedSpace.exp ((τ - 0) • A)) (τ : ℝ) :
    rotated (fun _ => A) (fun _ => B) τ = B := by
  have hc : Commute (NormedSpace.exp ((τ - 0) • A)) B := (h.smul_left _).exp_left
  have hinv : (NormedSpace.exp ((τ - 0) • A))⁻¹ = NormedSpace.exp (-((τ - 0) • A)) :=
    Matrix.inv_eq_right_inv (exp_mul_exp_neg _)
  rw [rotated, hconst, hinv, Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc,
    show NormedSpace.exp (-((τ - 0) • A)) * NormedSpace.exp ((τ - 0) • A) = 1 by
      simpa using exp_mul_exp_neg (-((τ - 0) • A)),
    Matrix.one_mul]

/-- LW's hypotheses hold together: Hermitian `A = B = I` and `ψ = 0`. -/
theorem lw_hyps : (1 : Matrix ι ι ℂ).IsHermitian ∧
    ∀ t, HasDerivAt (fun _ : ℝ => (0 : ι → ℂ))
      (-(Complex.I • ((1 : Matrix ι ι ℂ) + 1) *ᵥ (fun _ : ℝ => (0 : ι → ℂ)) t)) t := by
  refine ⟨isHermitian_one, fun t => ?_⟩
  simpa using hasDerivAt_const t (0 : ι → ℂ)

/-- `A = 0`, `B = I`: `H_I = I`, of norm `‖I‖`. -/
theorem interactionH_zero_one (s : ℝ) : interactionH (0 : Matrix ι ι ℂ) 1 s = 1 := by
  simp [interactionH, schr]

end

end QCertBench.INTPIC.Sanity
