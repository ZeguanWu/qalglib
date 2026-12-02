import QCertBench.RMWEAK.Density

/-!
# RMWEAK: one step of the method (CXS14 Eqs. (13) and (C2))

For a density operator `ρ` (CXS14's `ρ_j`) and unit vectors `φ = ψ_j`, `χ = ψ_{j+1}`, write
`a = ⟨φ, χ⟩` (so `|a| = cos α_{j+1}`), `w = P_φ^⊥ χ` (so `‖w‖ = sin α_{j+1}`), `Pr = ⟨φ, ρφ⟩` and
`ξ = P_φ^⊥ ρ φ` (so `‖ξ‖ = c_j`). Then `χ = aφ + w` and `ρφ = Pr φ + ξ` (CXS14 §III B's
decomposition of `ρ_j`, App. C's `ρ_j|ψ(s_j)⟩ = Pr(j)|ψ(s_j)⟩ + |ξ_j⟩`).

* `pop_step` — CXS14 (13): `⟨χ, ρχ⟩ ≥ |a|² Pr − 2 sin α c`. CXS14 "assumed the worst case scenario"
  `⟨ξ_j|ψ(s_{j+1})⟩ = −c_j sin α_{j+1}`; here the bound is proved from `⟨w, ρw⟩ ≥ 0` and
  `|⟨w, ξ⟩| ≤ ‖w‖‖ξ‖`.
* `coh_step` — the bracket of CXS14 (C2): `‖P_χ^⊥ ρ χ‖ ≤ sin α + (1 + sin² α) c`, through
  App. C's triangle and Cauchy–Schwarz inequalities and `‖P_φ^⊥ ρ P_φ^⊥ w‖ ≤ (1 − Pr)‖w‖` (R9).
-/

namespace QCertBench.RMWEAK

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ : Matrix ι ι ℂ} {φ χ : EuclideanSpace ℂ ι}

/-- `‖P_χ^⊥ φ‖ = ‖P_φ^⊥ χ‖` for unit vectors: both are `√(1 − |⟨φ, χ⟩|²)`. -/
lemma norm_perp_symm (hφ : ‖φ‖ = 1) (hχ : ‖χ‖ = 1) :
    ‖app (perp χ) φ‖ = ‖app (perp φ) χ‖ := by
  rw [norm_perp_of_unit hχ hφ, norm_perp_of_unit hφ hχ, norm_inner_symm]

omit [DecidableEq ι] in
/-- `‖⟨u, v⟩‖ ≤ ‖u‖ ‖v‖` in the form used below. -/
lemma norm_inner_le_mul (u v : EuclideanSpace ℂ ι) : ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ :=
  norm_inner_le_norm u v

/-- **CXS14 Eq. (13), one step**: `Pr_χ(ρ) ≥ |⟨φ, χ⟩|² Pr_φ(ρ) − 2 ‖P_φ^⊥ χ‖ c_φ(ρ)`. -/
theorem pop_step (hρ : IsDensity ρ) (hφ : ‖φ‖ = 1) (hχ : ‖χ‖ = 1) :
    ‖⟪φ, χ⟫_ℂ‖ ^ 2 * pop φ ρ - 2 * ‖app (perp φ) χ‖ * coh φ ρ ≤ pop χ ρ := by
  set a := ⟪φ, χ⟫_ℂ with ha
  set w := app (perp φ) χ with hw
  set ξ := app (perp φ) (app ρ φ) with hξ
  have hcoh : coh φ ρ = ‖ξ‖ := rfl
  have hdec : χ = a • φ + w := decomp φ χ
  have hφw : ⟪φ, w⟫_ℂ = 0 := inner_app_perp hφ χ
  have hwφ : ⟪w, φ⟫_ℂ = 0 := inner_app_perp_left hφ χ
  have hρφ : app ρ φ = ((pop φ ρ : ℝ) : ℂ) • φ + ξ := app_eq_pop_add hρ φ
  have h1 : ⟪w, app ρ φ⟫_ℂ = ⟪w, ξ⟫_ℂ := by
    rw [hρφ, inner_add_right, inner_smul_right, hwφ, mul_zero, zero_add]
  have h2 : ⟪φ, app ρ w⟫_ℂ = ⟪ξ, w⟫_ℂ := by
    rw [← inner_app_herm hρ.1.isHermitian, hρφ, inner_add_left, inner_smul_left, hφw, mul_zero,
      zero_add]
  have hexp : ⟪χ, app ρ χ⟫_ℂ = (starRingEnd ℂ a * a) * ⟪φ, app ρ φ⟫_ℂ +
      starRingEnd ℂ a * ⟪φ, app ρ w⟫_ℂ + a * ⟪w, app ρ φ⟫_ℂ + ⟪w, app ρ w⟫_ℂ := by
    conv_lhs => rw [hdec]
    simp only [app_add, app_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right]
    ring
  have hfirst : (starRingEnd ℂ a * a) * ⟪φ, app ρ φ⟫_ℂ = ((‖a‖ ^ 2 * pop φ ρ : ℝ) : ℂ) := by
    rw [inner_eq_pop hρ φ, mul_comm (starRingEnd ℂ a) a, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hpop : pop χ ρ = (((‖a‖ ^ 2 * pop φ ρ : ℝ) : ℂ) + starRingEnd ℂ a * ⟪ξ, w⟫_ℂ +
      a * ⟪w, ξ⟫_ℂ + ⟪w, app ρ w⟫_ℂ).re := by
    rw [pop, hexp, h1, h2, hfirst]
  have hT1 : -(‖w‖ * ‖ξ‖) ≤ (starRingEnd ℂ a * ⟪ξ, w⟫_ℂ).re := by
    have hb : ‖starRingEnd ℂ a * ⟪ξ, w⟫_ℂ‖ ≤ ‖w‖ * ‖ξ‖ := by
      rw [norm_mul, Complex.norm_conj]
      have ha1 : ‖a‖ ≤ 1 := norm_inner_le_one_of_unit hφ hχ
      have hi := norm_inner_le_mul ξ w
      have h0 : 0 ≤ ‖⟪ξ, w⟫_ℂ‖ := norm_nonneg _
      nlinarith [norm_nonneg ξ, norm_nonneg w, norm_nonneg a]
    exact le_trans (neg_le_neg hb) (abs_le.1 (Complex.abs_re_le_norm _)).1
  have hT2 : -(‖w‖ * ‖ξ‖) ≤ (a * ⟪w, ξ⟫_ℂ).re := by
    have hb : ‖a * ⟪w, ξ⟫_ℂ‖ ≤ ‖w‖ * ‖ξ‖ := by
      rw [norm_mul]
      have ha1 : ‖a‖ ≤ 1 := norm_inner_le_one_of_unit hφ hχ
      have hi := norm_inner_le_mul w ξ
      have h0 : 0 ≤ ‖⟪w, ξ⟫_ℂ‖ := norm_nonneg _
      nlinarith [norm_nonneg ξ, norm_nonneg w, norm_nonneg a]
    exact le_trans (neg_le_neg hb) (abs_le.1 (Complex.abs_re_le_norm _)).1
  have hT3 : 0 ≤ (⟪w, app ρ w⟫_ℂ).re := re_inner_app_nonneg hρ.1 w
  rw [hpop, hcoh]
  simp only [Complex.add_re, Complex.ofReal_re]
  linarith

/-- **The bracket of CXS14 (C2), one step**:
`‖P_χ^⊥ ρ χ‖ ≤ ‖P_φ^⊥ χ‖ + (1 + ‖P_φ^⊥ χ‖²) c_φ(ρ)`. -/
theorem coh_step (hρ : IsDensity ρ) (hφ : ‖φ‖ = 1) (hχ : ‖χ‖ = 1) :
    ‖app (perp χ) (app ρ χ)‖ ≤
      ‖app (perp φ) χ‖ + (1 + ‖app (perp φ) χ‖ ^ 2) * coh φ ρ := by
  set a := ⟪φ, χ⟫_ℂ with ha
  set w := app (perp φ) χ with hw
  set ξ := app (perp φ) (app ρ φ) with hξ
  set M := perp φ * ρ * perp φ with hM
  have hcoh : coh φ ρ = ‖ξ‖ := rfl
  have hdec : χ = a • φ + w := decomp φ χ
  have hwφ : ⟪w, φ⟫_ℂ = 0 := inner_app_perp_left hφ χ
  have hφw : ⟪φ, w⟫_ℂ = 0 := inner_app_perp hφ χ
  have hρφ : app ρ φ = ((pop φ ρ : ℝ) : ℂ) • φ + ξ := app_eq_pop_add hρ φ
  have hww : app (perp φ) w = w := app_perp_perp hφ χ
  have hMw : app M w = app (perp φ) (app ρ w) := by
    rw [hM, app_mul, app_mul, hww]
  have hρw : app ρ w = ⟪φ, app ρ w⟫_ℂ • φ + app M w := by
    rw [hMw]
    exact decomp φ (app ρ w)
  have hρχ : app ρ χ = (a * ((pop φ ρ : ℝ) : ℂ)) • φ + a • ξ + ⟪φ, app ρ w⟫_ℂ • φ + app M w := by
    conv_lhs => rw [hdec, app_add, app_smul, hρφ, hρw]
    module
  have hexp : app (perp χ) (app ρ χ) =
      (a * ((pop φ ρ : ℝ) : ℂ)) • app (perp χ) φ + a • app (perp χ) ξ +
      ⟪φ, app ρ w⟫_ℂ • app (perp χ) φ + app (perp χ) (app M w) := by
    rw [hρχ]
    simp only [app_add, app_smul]
  have h2 : ⟪φ, app ρ w⟫_ℂ = ⟪ξ, w⟫_ℂ := by
    rw [← inner_app_herm hρ.1.isHermitian, hρφ, inner_add_left, inner_smul_left, hφw, mul_zero,
      zero_add]
  -- the four norms
  have hs : ‖app (perp χ) φ‖ = ‖w‖ := norm_perp_symm hφ hχ
  have ha1 : ‖a‖ ≤ 1 := norm_inner_le_one_of_unit hφ hχ
  have hP0 : 0 ≤ pop φ ρ := pop_nonneg hρ φ
  have hP1 : pop φ ρ ≤ 1 := pop_le_one hρ hφ
  have hn1 : ‖(a * ((pop φ ρ : ℝ) : ℂ)) • app (perp χ) φ‖ ≤ pop φ ρ * ‖w‖ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0, hs]
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 ha1) hP0) (norm_nonneg w)
    nlinarith [norm_nonneg a]
  have hn2 : ‖a • app (perp χ) ξ‖ ≤ ‖ξ‖ := by
    rw [norm_smul]
    have h := norm_perp_le hχ ξ
    nlinarith [norm_nonneg a, norm_nonneg (app (perp χ) ξ)]
  have hn3 : ‖⟪φ, app ρ w⟫_ℂ • app (perp χ) φ‖ ≤ ‖ξ‖ * ‖w‖ ^ 2 := by
    rw [norm_smul, h2, hs]
    have h := norm_inner_le_mul ξ w
    have := norm_nonneg w
    nlinarith
  have hn4 : ‖app (perp χ) (app M w)‖ ≤ (1 - pop φ ρ) * ‖w‖ :=
    (norm_perp_le hχ _).trans (norm_perp_mul_perp_le hρ hφ w)
  rw [hexp, hcoh]
  calc ‖(a * ((pop φ ρ : ℝ) : ℂ)) • app (perp χ) φ + a • app (perp χ) ξ + ⟪φ, app ρ w⟫_ℂ • app (perp χ) φ +
        app (perp χ) (app M w)‖
      ≤ ‖(a * ((pop φ ρ : ℝ) : ℂ)) • app (perp χ) φ‖ + ‖a • app (perp χ) ξ‖ +
          ‖⟪φ, app ρ w⟫_ℂ • app (perp χ) φ‖ + ‖app (perp χ) (app M w)‖ := by
        have h1 := norm_add_le ((a * ((pop φ ρ : ℝ) : ℂ)) • app (perp χ) φ) (a • app (perp χ) ξ)
        have h2 := norm_add_le ((a * ((pop φ ρ : ℝ) : ℂ)) • app (perp χ) φ + a • app (perp χ) ξ)
          (⟪φ, app ρ w⟫_ℂ • app (perp χ) φ)
        have h3 := norm_add_le ((a * ((pop φ ρ : ℝ) : ℂ)) • app (perp χ) φ + a • app (perp χ) ξ +
          ⟪φ, app ρ w⟫_ℂ • app (perp χ) φ) (app (perp χ) (app M w))
        linarith
    _ ≤ pop φ ρ * ‖w‖ + ‖ξ‖ + ‖ξ‖ * ‖w‖ ^ 2 + (1 - pop φ ρ) * ‖w‖ := by gcongr
    _ = ‖w‖ + (1 + ‖w‖ ^ 2) * ‖ξ‖ := by ring

end

end QCertBench.RMWEAK
