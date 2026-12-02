import QCertBench.MATPOWER.AlgBasic

/-!
# MATPOWER: CGJ Lemma 50

`‖e^{itH'} − e^{itH}‖ ≤ |t| ‖H' − H‖` for Hermitian `H, H'` (CGJ p. 53). CGJ integrates the formula (29) of
[KS48, Fey51]; here `F(u) = e^{uX} e^{(1−u)Y}` with `X = itH'`, `Y = itH` has derivative `e^{uX}(X − Y)e^{(1−u)Y}`, of
norm at most `‖X − Y‖` since both exponentials are unitary, and the mean value inequality bounds
`F(1) − F(0) = e^{X} − e^{Y}`.
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {s : ℕ}

lemma exp_smul_herm_mem (A : Op s) (hA : A.IsHermitian) (r : ℝ) :
    NormedSpace.exp ((Complex.I * (r : ℂ)) • A) ∈ unitaryGroup (Qubits s) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul,
    hA.eq]
  have hstar : star (Complex.I * (r : ℂ)) = -(Complex.I * (r : ℂ)) := by
    simp [Complex.conj_ofReal]
  rw [hstar, ← Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left _ |>.smul_right _),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

lemma expI_mem (A : Op s) (hA : A.IsHermitian) (t : ℝ) : expI t A ∈ unitaryGroup (Qubits s) ℂ :=
  exp_smul_herm_mem A hA t

lemma norm_exp_smul_le (A : Op s) (hA : A.IsHermitian) (t : ℝ) (u : ℝ) :
    ‖NormedSpace.exp ((u : ℂ) • ((Complex.I * (t : ℂ)) • A))‖ ≤ 1 := by
  rw [smul_smul, show (u : ℂ) * (Complex.I * (t : ℂ)) = Complex.I * ((u * t : ℝ) : ℂ) by push_cast; ring]
  exact HYBRID.norm_le_one_of_mem_unitaryGroup (exp_smul_herm_mem A hA _)

/-- **CGJ Lemma 50.** -/
theorem lemma50 : Lemma50 := by
  intro s H H' hH hH' t
  set X : Op s := (Complex.I * (t : ℂ)) • H'
  set Y : Op s := (Complex.I * (t : ℂ)) • H
  let G : ℂ → Op s := fun z => NormedSpace.exp (z • X) * NormedSpace.exp ((1 - z) • Y)
  let G' : ℂ → Op s := fun z =>
    NormedSpace.exp (z • X) * X * NormedSpace.exp ((1 - z) • Y) +
      NormedSpace.exp (z • X) * ((-1 : ℂ) • (Y * NormedSpace.exp ((1 - z) • Y)))
  have hG : ∀ z : ℂ, HasDerivAt G (G' z) z := by
    intro z
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) X z
    have h2 : HasDerivAt (fun w : ℂ => NormedSpace.exp ((1 - w) • Y))
        ((-1 : ℂ) • (Y * NormedSpace.exp ((1 - z) • Y))) z := by
      have hw : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
      exact (hasDerivAt_exp_smul_const' (𝕂 := ℂ) Y (1 - z)).scomp z hw
    exact h1.mul h2
  have hF : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => G u) (G' u) (Set.Icc 0 1) u :=
    fun u _ => by
      have h := (hG (u : ℂ)).scomp u (Complex.ofRealCLM.hasDerivAt (x := u))
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, Function.comp_def] at h
      exact h.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ico (0 : ℝ) 1, ‖G' u‖ ≤ |t| * ‖H' - H‖ := by
    intro u _
    have hG'eq : G' u = NormedSpace.exp ((u : ℂ) • X) * (X - Y) *
        NormedSpace.exp ((1 - (u : ℂ)) • Y) := by
      simp only [G', neg_one_smul, mul_neg, mul_sub, sub_mul, Matrix.mul_assoc]
      exact (sub_eq_add_neg _ _).symm
    have hXY : X - Y = (Complex.I * (t : ℂ)) • (H' - H) := by
      simp only [X, Y, smul_sub]
    have h1u : (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
    rw [hG'eq]
    calc ‖NormedSpace.exp ((u : ℂ) • X) * (X - Y) * NormedSpace.exp ((1 - (u : ℂ)) • Y)‖
        ≤ ‖NormedSpace.exp ((u : ℂ) • X)‖ * ‖X - Y‖ * ‖NormedSpace.exp ((1 - (u : ℂ)) • Y)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖X - Y‖ * 1 := by
          rw [h1u]
          gcongr
          · exact norm_exp_smul_le H' hH' t u
          · exact norm_exp_smul_le H hH t (1 - u)
      _ = |t| * ‖H' - H‖ := by
          rw [one_mul, mul_one, hXY, norm_smul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hF hbound
  have hG1 : G (1 : ℝ) = expI t H' := by
    simp only [G, Complex.ofReal_one, one_smul, sub_self, zero_smul, NormedSpace.exp_zero, mul_one]
    rfl
  have hG0 : G (0 : ℝ) = expI t H := by
    simp only [G, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul, sub_zero, one_smul]
    rfl
  have h1 := hmvt 1 ⟨zero_le_one, le_rfl⟩
  simp only [sub_zero, mul_one] at h1
  rw [hG1, hG0] at h1
  exact h1

end

end QCertBench.MATPOWER
