import QCertBench.SCHROD.Basic

/-!
# SCHROD: sanity checks

The hypotheses of every claim of `QCertBench.SCHROD.Statement` hold together, and the definitions
compute what the source says on simple cases:
* every Hermitian matrix has an orthonormal eigenbasis (`eigenbasis_exists`), so `IsEigenbasis` is
  never vacuous;
* `H = 0`: `u(t) = u₀`, `w(t, p) = e^{−p}u₀` and the evenly extended solution is `e^{−|p|}u₀` for all
  `t` (`heatSol_zero_H`, `warp_zero_H`, `evenSol_zero_H`);
* one eigenvector `u₀ = v_b` with eigenvalue `λ_b`: the evenly extended solution is
  `e^{−|p + λ_b t|}v_b` (`evenSol_eigenvector`), the formula of the library block;
* the hypotheses of `RecoveryRange`, `PSDRecovery` and `Projection` are met by `H = 0`, `t = 0` and a
  label set `R` with positive sample points (`hyps_*`);
* for every Hermitian `H` and every `t ≥ 0`, `Projection`'s hypotheses hold with `u₀ ≠ 0` and `R ≠ ∅`
  (`hyps_projection_general`, added after Astra's N4);
* the grid of `D` for `N = 2` is `μ = (0, π)` (`mu_two`).
-/

namespace QCertBench.SCHROD

open Matrix
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every Hermitian matrix has an orthonormal eigenbasis: Mathlib's `eigenvectorBasis`. -/
theorem eigenbasis_exists (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    IsEigenbasis H hH.eigenvectorBasis hH.eigenvalues := by
  intro a
  rw [mv_eq, hH.mulVec_eigenvectorBasis a]
  rfl

/-- The zero matrix: `e^{−t·0} = 1`. -/
theorem heatSol_zero_H (u₀ : EuclideanSpace ℂ ι) (t : ℝ) : heatSol 0 u₀ t = u₀ := by
  simp [heatSol, TROTTER.expPath]

theorem warp_zero_H (u₀ : EuclideanSpace ℂ ι) (t p : ℝ) :
    warp 0 u₀ t p = ((Real.exp (-p) : ℝ) : ℂ) • u₀ := by
  simp [warp, heatSol_zero_H]

/-- Any orthonormal basis is an eigenbasis of `0`, with all eigenvalues `0`. -/
theorem eigenbasis_zero (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    IsEigenbasis (0 : Matrix ι ι ℂ) v 0 := by
  intro a
  simp

/-- `H = 0`: the evenly extended solution is `e^{−|p|}u₀` at every time. -/
theorem evenSol_zero_H (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (u₀ : EuclideanSpace ℂ ι)
    (t p : ℝ) : evenSol v 0 u₀ t p = ((Real.exp (-|p|) : ℝ) : ℂ) • u₀ := by
  simp only [evenSol, Pi.zero_apply, zero_mul, add_zero]
  conv_rhs => rw [← v.sum_repr' u₀]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_smul]

/-- One eigenvector: for `u₀ = v_b`, the evenly extended solution is `e^{−|p + λ_b t|}v_b`. -/
theorem evenSol_eigenvector (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (b : ι) (t p : ℝ) :
    evenSol v lam (v b) t p = ((Real.exp (-|p + lam b * t|) : ℝ) : ℂ) • v b := by
  unfold evenSol
  rw [Finset.sum_eq_single b]
  · rw [orthonormal_iff_ite.1 v.orthonormal b b]
    simp
  · intro a _ hab
    rw [orthonormal_iff_ite.1 v.orthonormal a b]
    simp [hab]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

/-- The hypotheses of `RecoveryRange` and `PSDRecovery` hold together: `H = 0`, any orthonormal
basis with eigenvalues `0`, `λ_min = 0`, `t = 0`, `p = 1`. -/
theorem hyps_recovery (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    (0 : Matrix ι ι ℂ).IsHermitian ∧ (0 : Matrix ι ι ℂ).PosSemidef ∧
      IsEigenbasis (0 : Matrix ι ι ℂ) v 0 ∧ (∀ a, (0 : ℝ) ≤ (0 : ι → ℝ) a) ∧ (0 : ℝ) ≤ 0 ∧
      max 0 (-((0 : ℝ) * 0)) ≤ (1 : ℝ) := by
  refine ⟨isHermitian_zero, PosSemidef.zero, eigenbasis_zero v, fun _ => le_rfl, le_rfl, ?_⟩
  norm_num

/-- The hypotheses of `Projection` hold together, with a nonempty label set: two sample points
`p = (−1, 1)`, `R = {1}`, `H = 0`, `t = 0`, `λ_min = 0`. -/
theorem hyps_projection (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    (0 : Matrix ι ι ℂ).IsHermitian ∧ IsEigenbasis (0 : Matrix ι ι ℂ) v 0 ∧
      (∀ a, (0 : ℝ) ≤ (0 : ι → ℝ) a) ∧ (0 : ℝ) ≤ 0 ∧
      (∀ k ∈ ({1} : Finset (Fin 2)), max 0 (-((0 : ℝ) * 0)) ≤ (![-1, 1] : Fin 2 → ℝ) k) ∧
      ({1} : Finset (Fin 2)).Nonempty := by
  refine ⟨isHermitian_zero, eigenbasis_zero v, fun _ => le_rfl, le_rfl, ?_, ⟨1, by simp⟩⟩
  intro k hk
  rw [Finset.mem_singleton] at hk
  subst hk
  norm_num

/-- **Added 2026-11-10 (Astra's N4).** For every Hermitian `H` on a nonempty index type and every
`t ≥ 0`, the hypotheses of `Projection` hold together with `u₀ ≠ 0` and `R ≠ ∅`: Mathlib's eigenbasis,
`λ_min = −∑_a |λ_a|`, `u₀` an eigenvector, one sample point `p = max(0, −tλ_min) + 1`, `R = {0}`. -/
theorem hyps_projection_general [Nonempty ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (t : ℝ)
    (ht : 0 ≤ t) :
    ∃ (lmin : ℝ) (pk : Fin 1 → ℝ) (R : Finset (Fin 1)) (u₀ : EuclideanSpace ℂ ι),
      IsEigenbasis H hH.eigenvectorBasis hH.eigenvalues ∧ (∀ a, lmin ≤ hH.eigenvalues a) ∧
        0 ≤ t ∧ (∀ k ∈ R, max 0 (-(t * lmin)) ≤ pk k) ∧ u₀ ≠ 0 ∧ R.Nonempty := by
  obtain ⟨a0⟩ := ‹Nonempty ι›
  refine ⟨-∑ a, |hH.eigenvalues a|, fun _ => max 0 (-(t * -∑ a, |hH.eigenvalues a|)) + 1, {0},
    hH.eigenvectorBasis a0, eigenbasis_exists H hH, fun a => ?_, ht,
    fun _ _ => le_add_of_nonneg_right zero_le_one, ?_, ⟨0, by simp⟩⟩
  · have h1 : |hH.eigenvalues a| ≤ ∑ b, |hH.eigenvalues b| :=
      Finset.single_le_sum (f := fun b => |hH.eigenvalues b|) (fun b _ => abs_nonneg _)
        (Finset.mem_univ a)
    have h2 := neg_abs_le (hH.eigenvalues a)
    linarith
  · intro h
    have := hH.eigenvectorBasis.orthonormal.1 a0
    rw [h, norm_zero] at this
    exact zero_ne_one this

/-- `N = 2`: `μ_1 = π(1 − 1) = 0`, `μ_2 = π(2 − 1) = π`. -/
theorem mu_two : mu 2 0 = 0 ∧ mu 2 1 = Real.pi := by
  constructor <;> simp [mu]

end

end QCertBench.SCHROD
