import QCertBench.BBHTAVG.Statement
import QCertBench.ROT2.Basic

/-!
# BBHTAVG: the register

The coordinates of `|Ψ₀⟩`, the projection onto the span of the solutions, and the probability of
a solution as item `ROT2`'s `succProb`.
-/

namespace QCertBench.BBHTAVG

open scoped InnerProductSpace

variable {N : ℕ}

theorem basisState_apply (i j : Fin N) : basisState i j = if j = i then 1 else 0 := by
  simp [basisState, PiLp.single_apply]

theorem inner_basisState_left (i : Fin N) (φ : Register N) : ⟪basisState i, φ⟫_ℂ = φ i := by
  simp [basisState, EuclideanSpace.inner_single_left]

theorem initialState_apply (i : Fin N) :
    initialState N i = ((1 / Real.sqrt N : ℝ) : ℂ) := by
  simp [initialState, basisState_apply]

/-- A vector is orthogonal to the solutions when its solution coordinates vanish. -/
theorem mem_orthogonal_of_apply {A : Finset (Fin N)} {φ : Register N}
    (h : ∀ i ∈ A, φ i = 0) : φ ∈ (solutionSpace A)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [inner_basisState_left, h i hi]
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]

theorem basisState_mem {A : Finset (Fin N)} {i : Fin N} (hi : i ∈ A) :
    basisState i ∈ solutionSpace A :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- The solution coordinates of a vector of `φ`, the others set to zero. -/
noncomputable def keep (A : Finset (Fin N)) (φ : Register N) : Register N :=
  ∑ i ∈ A, φ i • basisState i

theorem keep_apply (A : Finset (Fin N)) (φ : Register N) (j : Fin N) :
    keep A φ j = if j ∈ A then φ j else 0 := by
  simp only [keep, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    basisState_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

/-- The projection onto the span of the solutions keeps the solution coordinates. -/
theorem starProjection_solutionSpace (A : Finset (Fin N)) (φ : Register N) :
    (solutionSpace A).starProjection φ = keep A φ := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (basisState_mem hi)) fun w hw => ?_
  refine Submodule.inner_left_of_mem_orthogonal hw (mem_orthogonal_of_apply fun i hi => ?_)
  rw [PiLp.sub_apply, keep_apply, ite_eq_left hi, sub_self]

/-- The probability of a solution is `‖P_K φ‖²`, item `ROT2`'s `succProb`. -/
theorem solutionProb_eq_succProb (A : Finset (Fin N)) (φ : Register N) :
    solutionProb A φ = ROT2.succProb (solutionSpace A) φ := by
  rw [ROT2.succProb, ROT2.good, starProjection_solutionSpace, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), solutionProb,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
  have h0 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ A), ‖keep A φ x‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [keep_apply, ite_eq_right (Finset.mem_filter.mp hx).2]
      simp
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun x hx => by rw [keep_apply, ite_eq_left hx]

/-- `‖1/√N‖² = 1/N`. -/
theorem norm_coeff_sq (N : ℕ) : ‖((1 / Real.sqrt N : ℝ) : ℂ)‖ ^ 2 = 1 / (N : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Observing `|Ψ₀⟩` gives a solution with probability `t/N`. -/
theorem solutionProb_initialState (A : Finset (Fin N)) :
    solutionProb A (initialState N) = (A.card : ℝ) / N := by
  simp only [solutionProb, initialState_apply, norm_coeff_sq, Finset.sum_const, nsmul_eq_mul]
  ring

/-- `|Ψ₀⟩` is a unit vector. -/
theorem norm_initialState (hN : 0 < N) : ‖initialState N‖ = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [EuclideanSpace.norm_eq]
  simp only [initialState_apply, norm_coeff_sq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel hN', Real.sqrt_one]

/-- A vector `x g + y b`, with `g` a unit solution vector and `b` orthogonal to the solutions, is
observed as a solution with probability `x²`. -/
theorem solutionProb_comb (A : Finset (Fin N)) {g b : Register N} (hg : g ∈ solutionSpace A)
    (hb : b ∈ (solutionSpace A)ᗮ) (hg1 : ‖g‖ = 1) (x y : ℝ) :
    solutionProb A ((x : ℂ) • g + (y : ℂ) • b) = x ^ 2 := by
  rw [solutionProb_eq_succProb, ROT2.succProb, ROT2.good, map_add, map_smul, map_smul,
    Submodule.starProjection_eq_self_iff.mpr hg,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hb, smul_zero, add_zero, norm_smul,
    hg1, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end QCertBench.BBHTAVG
