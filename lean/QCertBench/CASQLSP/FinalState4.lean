import QCertBench.CASQLSP.FinalState3

/-!
# CASQLSP: the state after `T` walk steps (`final_state`)
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.DISCADIAB
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace WalkData

variable {R Z : Matrix ι ι ℂ} {U : ℕ → Matrix ι ι ℂ} (D : WalkData R Z U)
include D

/-- The algebra at the last step: from `W_T y = iy` and `Jy = y`, the vector `p = (y + Ry)/2`. -/
lemma last_step (T : ℕ) (y : EuclideanSpace ℂ ι) (hW : av (walk R U T) y = Complex.I • y)
    (hJ : av (Z * R) y = y) :
    av R ((1 / 2 : ℂ) • (y + av R y)) = (1 / 2 : ℂ) • (y + av R y) ∧
    av Z ((1 / 2 : ℂ) • (y + av R y)) = (1 / 2 : ℂ) • (y + av R y) ∧
    av R (av (U T) ((1 / 2 : ℂ) • (y + av R y))) = -av (U T) ((1 / 2 : ℂ) • (y + av R y)) ∧
    (2 : ℂ) • ((1 / 2 : ℂ) • (y + av R y)) = y + av Z y ∧
    ‖(2 : ℂ) • ((1 / 2 : ℂ) • (y + av R y))‖ ^ 2 = 2 * ‖y‖ ^ 2 := by
  have hZZ' : ∀ v, av Z (av Z v) = v := av_inv D.hZZ
  have hRR' : ∀ v, av R (av R v) = v := av_inv D.hRR
  have hZRy : av Z (av R y) = y := by rw [← av_mul]; exact hJ
  have hRy : av R y = av Z y := by
    conv_rhs => rw [← hZRy]
    rw [hZZ']
  have hU1 : av (U T) y = Complex.I • av R y := by
    have h := hW
    rw [walk, av_mul] at h
    rw [← hRR' (av (U T) y), h, map_smul]
  have hU2 : av (U T) (av R y) = -Complex.I • y := by
    have h := av_unitary_of (D.walk_mem T) y
    rw [hW, map_smul, D.star_walk, av_mul] at h
    calc av (U T) (av R y) = (-Complex.I) • (Complex.I • av (U T) (av R y)) := by
          rw [smul_smul, show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
            one_smul]
      _ = -Complex.I • y := by rw [h]
  have hUp : av (U T) ((1 / 2 : ℂ) • (y + av R y)) = (Complex.I / 2) • (av R y - y) := by
    rw [map_smul, map_add, hU1, hU2]
    module
  have hnUp := norm_av_unitary (D.U_mem T) ((1 / 2 : ℂ) • (y + av R y))
  have hnRy : ‖av R y‖ = ‖y‖ := norm_av_unitary D.R_mem y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [map_smul, map_add, hRR', add_comm]
  · rw [map_smul, map_add, hZRy, ← hRy, add_comm]
  · rw [hUp, map_smul, map_sub, hRR', smul_sub, smul_sub, neg_sub]
  · rw [smul_smul, ← hRy]; norm_num
  · have hpar : ‖y + av R y‖ = ‖y - av R y‖ := by
      have a1 : ‖Complex.I / 2‖ = 1 / 2 := by rw [norm_div, Complex.norm_I]; norm_num
      have a2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hUp, norm_smul, norm_smul, a1, a2, norm_sub_rev] at hnUp
      linarith
    have hpl := parallelogram_law_with_norm ℂ y (av R y)
    rw [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
    rw [← hpar, hnRy] at hpl
    nlinarith [hpl]

/-- **The state after `T` walk steps.** -/
theorem final_state {T : ℕ} {c₁ c₂ Δ : ℕ → ℝ} (H : Hyp3 T (walk R U) sigI c₁ c₂ Δ) (hT : Even T)
    (ψ : EuclideanSpace ℂ ι) (hψW : av (walk R U 0 * walk R U 0) ψ = -ψ) (hψZ : av Z ψ = ψ)
    (hψR : av R ψ = ψ) :
    ∃ p : EuclideanSpace ℂ ι, av R p = p ∧ av Z p = p ∧ av R (av (U T) p) = -av (U T) p ∧
      ‖(2 : ℂ) • p‖ = ‖ψ‖ ∧
      ‖av (evolution (walk R U) T) ψ - (2 : ℂ) • p‖ ≤ √2 * bound3 T c₁ c₂ Δ T * ‖ψ‖ := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = av (proj (walk R U) sigI 0) ψ := ⟨_, rfl⟩
  have hP4 := proposition4 (ι := ι) T (walk R U) sigI c₁ c₂ (fun _ n => Δ n) H.toHyp15
  obtain ⟨y, hy⟩ : ∃ y, y = av (adiabaticEvolution (walk R U) sigI T) φ := ⟨_, rfl⟩
  have hid := D.ideal_props H ψ hψZ hψR T le_rfl
  rw [← hφ, ← hy] at hid
  obtain ⟨hpR, hpZ, hpU, h2p, hn2p⟩ := D.last_step T y hid.1 hid.2
  set p := (1 / 2 : ℂ) • (y + av R y) with hp
  -- the `±i` decomposition of `ψ`
  have hdec : ψ = φ + av Z φ := by
    have := D.walk_normal 0
    have h := decomp_pm (walk R U 0) ψ hψW
    rw [hφ, ← av_mul, D.Z_proj 0, av_mul, hψZ, D.proj_eq]
    exact h
  have horth : ⟪φ, av Z φ⟫_ℂ = 0 := by
    have := D.walk_normal 0
    rw [hφ, ← av_mul, D.Z_proj 0, av_mul, hψZ, D.proj_eq, inner_av, ← av_mul,
      ← star_eq_conjTranspose, star_eproj, eproj_mul, if_neg two_ne_zero_I]
    simp [av]
  have hnψ : ‖ψ‖ ^ 2 = 2 * ‖φ‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero φ (av Z φ) horth
    rw [norm_av_unitary D.Z_mem φ] at h
    rw [hdec, sq, h]; ring
  have hny : ‖y‖ = ‖φ‖ := by rw [hy]; exact norm_av_unitary (hP4 T le_rfl).1 φ
  have hnorm : ‖(2 : ℂ) • p‖ = ‖ψ‖ := by
    have h : ‖(2 : ℂ) • p‖ ^ 2 = ‖ψ‖ ^ 2 := by rw [hn2p, hny, hnψ]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  refine ⟨p, hpR, hpZ, hpU, hnorm, ?_⟩
  -- the error
  obtain ⟨k, hk⟩ := hT
  have hE : Z * evolution (walk R U) T = evolution (walk R U) T * Z := by
    rw [hk, ← two_mul]; exact D.Z_evolution k
  obtain ⟨e, he⟩ : ∃ e, e = av (evolution (walk R U) T - adiabaticEvolution (walk R U) sigI T) φ :=
    ⟨_, rfl⟩
  have h1 : av (evolution (walk R U) T) ψ =
      av (evolution (walk R U) T) φ + av Z (av (evolution (walk R U) T) φ) := by
    conv_lhs => rw [hdec]
    rw [map_add, ← av_mul, ← av_mul, hE]
  have hsplit : av (evolution (walk R U) T) ψ - (2 : ℂ) • p = e + av Z e := by
    rw [h1, h2p, he, av_sub, map_sub, hy]
    abel
  have hb := theorem3 (ι := ι) T (walk R U) sigI c₁ c₂ Δ H T le_rfl
  have hne : ‖e‖ ≤ bound3 T c₁ c₂ Δ T * ‖φ‖ := by
    rw [he]; exact (norm_av_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hφψ : √2 * ‖φ‖ = ‖ψ‖ := by
    have h0 : (√2 * ‖φ‖) ^ 2 = ‖ψ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnψ]
    exact (sq_eq_sq₀ (by positivity) (norm_nonneg _)).1 h0
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc ‖av (evolution (walk R U) T) ψ - (2 : ℂ) • p‖ = ‖e + av Z e‖ := by rw [hsplit]
    _ ≤ ‖e‖ + ‖av Z e‖ := norm_add_le _ _
    _ = 2 * ‖e‖ := by rw [norm_av_unitary D.Z_mem e]; ring
    _ ≤ 2 * (bound3 T c₁ c₂ Δ T * ‖φ‖) := by linarith
    _ = √2 * bound3 T c₁ c₂ Δ T * (√2 * ‖φ‖) := by
        linear_combination (-(bound3 T c₁ c₂ Δ T * ‖φ‖)) * h22
    _ = √2 * bound3 T c₁ c₂ Δ T * ‖ψ‖ := by rw [hφψ]

end WalkData

end

end QCertBench.CASQLSP
