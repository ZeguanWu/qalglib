import QCertBench.RMWEAK.Density
import QCertBench.DIAMOND.Reference

/-!
# RMWEAK: the trace distance to the target (block `rmweak` (iii), issue SSO-2)

A local derivation (`ITEM.md`, R7): for a density operator `ρ` and a unit vector `ψ`, with
`P = |ψ⟩⟨ψ|`, `P^⊥ = 1 − P`, `Pr = ⟨ψ, ρψ⟩` and `ξ = P^⊥ ρ ψ`,
`ρ − P = (Pr − 1) P + |ψ⟩⟨ξ| + |ξ⟩⟨ψ| + P^⊥ ρ P^⊥` (CXS14 §III B's decomposition of `ρ_j`), so
`‖ρ − P‖₁ ≤ (1 − Pr) + 2‖ξ‖ + Tr(P^⊥ρP^⊥) = 2(1 − Pr) + 2‖ξ‖`.

Reused: DIAMOND's `traceNorm_add_le`, `traceNorm_smul`, `traceNorm_ketbra`,
`traceNorm_outer_of_norm`, `traceNorm_zero`; FIDELITY's `traceNorm_of_posSemidef`; SVD's
`outer`. New: the rank-one bound `‖|u⟩⟨v|‖₁ ≤ ‖u‖‖v‖` (`traceNorm_outer_le`).
-/

namespace QCertBench.RMWEAK

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.SVD
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `M |u⟩⟨u| = |Mu⟩⟨u|`. -/
lemma mul_ketbra (M : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    M * ketbra u = outer (app M u) u := by
  ext x y
  simp only [mul_apply, ketbra_apply, outer, of_apply, app_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- `|u⟩⟨u| M = |u⟩⟨M†u|`. -/
lemma ketbra_mul (u : EuclideanSpace ℂ ι) (M : Matrix ι ι ℂ) :
    ketbra u * M = outer u (app Mᴴ u) := by
  ext x y
  simp only [mul_apply, ketbra_apply, outer, of_apply, app_apply, conjTranspose_apply, star_sum,
    star_mul', star_star, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

omit [Fintype ι] [DecidableEq ι] in
lemma outer_smul_left (c : ℂ) (v w : EuclideanSpace ℂ ι) : outer (c • v) w = c • outer v w := by
  ext x y
  simp only [outer, of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- `|u⟩⟨u| M |u⟩⟨u| = ⟨u, Mu⟩ |u⟩⟨u|`. -/
lemma ketbra_mul_mul_ketbra (u : EuclideanSpace ℂ ι) (M : Matrix ι ι ℂ) :
    ketbra u * M * ketbra u = ⟪u, app M u⟫_ℂ • ketbra u := by
  rw [mul_ketbra, app_mul, app_ketbra, outer_smul_left]
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma outer_zero_left (w : EuclideanSpace ℂ ι) : outer (0 : EuclideanSpace ℂ ι) w = 0 := by
  ext x y
  simp [outer]

omit [Fintype ι] [DecidableEq ι] in
lemma outer_zero_right (v : EuclideanSpace ℂ ι) : outer v (0 : EuclideanSpace ℂ ι) = 0 := by
  ext x y
  simp [outer]

/-- **The rank-one bound** `‖|u⟩⟨v|‖₁ ≤ ‖u‖ ‖v‖` (in fact an equality). -/
lemma traceNorm_outer_le (u v : EuclideanSpace ℂ ι) : traceNorm (outer u v) ≤ ‖u‖ * ‖v‖ := by
  rcases eq_or_ne u 0 with hu | hu
  · rw [hu, outer_zero_left, DIAMOND.traceNorm_zero, norm_zero, zero_mul]
  rcases eq_or_ne v 0 with hv | hv
  · rw [hv, outer_zero_right, DIAMOND.traceNorm_zero, norm_zero, mul_zero]
  obtain ⟨u₁, hu₁, hu'⟩ := exists_unit_smul hu
  obtain ⟨v₁, hv₁, hv'⟩ := exists_unit_smul hv
  have e : outer u v = ((‖u‖ * ‖v‖ : ℝ) : ℂ) • outer u₁ v₁ := by
    ext x y
    conv_lhs => rw [hu', hv']
    simp only [outer, of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  refine le_of_eq ?_
  rw [e, DIAMOND.traceNorm_smul, DIAMOND.traceNorm_outer_of_norm hu₁ hv₁, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- **Block `rmweak` (iii), for one state** (issue SSO-2): for a density operator `ρ` and a unit
vector `u`, `½‖ρ − |u⟩⟨u|‖₁ ≤ (1 − Pr) + c` with `Pr = ⟨u, ρu⟩` and `c = ‖P^⊥ ρ u‖`. -/
theorem traceDist_le_pop_coh {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) {u : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) : traceDist ρ (ketbra u) ≤ (1 - pop u ρ) + coh u ρ := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ, app (perp u) (app ρ u) = ξ := ⟨_, rfl⟩
  have hcoh : coh u ρ = ‖ξ‖ := by rw [coh, hξ]
  have hdecomp : ρ = ketbra u * ρ * ketbra u + ketbra u * ρ * perp u + perp u * ρ * ketbra u +
      perp u * ρ * perp u := by
    calc ρ = (ketbra u + perp u) * ρ * (ketbra u + perp u) := by
          rw [ketbra_add_perp, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
  have h1 : ketbra u * ρ * ketbra u = ((pop u ρ : ℝ) : ℂ) • ketbra u := by
    rw [ketbra_mul_mul_ketbra, inner_eq_pop hρ]
  have h2 : perp u * ρ * ketbra u = outer ξ u := by
    rw [mul_ketbra, app_mul, hξ]
  have h3 : ketbra u * ρ * perp u = outer u ξ := by
    rw [Matrix.mul_assoc, ketbra_mul, conjTranspose_mul, perp_conjTranspose,
      hρ.1.isHermitian.eq, app_mul, hξ]
  have hdiff : ρ - ketbra u = (((pop u ρ : ℝ) : ℂ) - 1) • ketbra u + outer u ξ + outer ξ u +
      perp u * ρ * perp u := by
    conv_lhs => rw [hdecomp]
    rw [h1, h2, h3, sub_smul, one_smul]
    abel
  have hP0 := pop_nonneg hρ u
  have hP1 := pop_le_one hρ hu
  have t1 : traceNorm ((((pop u ρ : ℝ) : ℂ) - 1) • ketbra u) = 1 - pop u ρ := by
    rw [DIAMOND.traceNorm_smul, DIAMOND.traceNorm_ketbra, hu, one_pow, mul_one,
      show ((pop u ρ : ℝ) : ℂ) - 1 = ((pop u ρ - 1 : ℝ) : ℂ) by simp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have t2 : traceNorm (outer u ξ) ≤ ‖ξ‖ := by
    have h := traceNorm_outer_le u ξ
    rwa [hu, one_mul] at h
  have t3 : traceNorm (outer ξ u) ≤ ‖ξ‖ := by
    have h := traceNorm_outer_le ξ u
    rwa [hu, mul_one] at h
  have t4 : traceNorm (perp u * ρ * perp u) = 1 - pop u ρ := by
    rw [FIDELITY.traceNorm_of_posSemidef (posSemidef_perp_mul_perp hρ.1 u),
      re_trace_perp_mul_perp hρ hu]
  have htn : traceNorm (ρ - ketbra u) ≤ 2 * (1 - pop u ρ) + 2 * ‖ξ‖ := by
    rw [hdiff]
    have a1 := DIAMOND.traceNorm_add_le ((((pop u ρ : ℝ) : ℂ) - 1) • ketbra u + outer u ξ +
      outer ξ u) (perp u * ρ * perp u)
    have a2 := DIAMOND.traceNorm_add_le ((((pop u ρ : ℝ) : ℂ) - 1) • ketbra u + outer u ξ)
      (outer ξ u)
    have a3 := DIAMOND.traceNorm_add_le ((((pop u ρ : ℝ) : ℂ) - 1) • ketbra u) (outer u ξ)
    linarith
  rw [traceDist, hcoh]
  linarith

end

end QCertBench.RMWEAK
