import QCertBench.CHEBTRUNC.Coeff

/-!
# CHEBTRUNC — Theorem 8.1

ATAP's proof (pp. 42–43): `a_k = (1/πi) ∮_{|z|=1} z^{-1-k} F(z) dz` (`2πi` for `k = 0`) with
`F(z) = f((z + z⁻¹)/2)`; `F` is analytic in the annulus `ρ⁻¹ < |z| < ρ`, so the contour moves to
`|z| = s` for every `1 ≤ s < ρ`; there `|z^{-1-k} F(z)| ≤ s^{-1-k} M` and the circle has length
`2πs`, so `|a_k| ≤ 2Ms^{-k}` (and `|a_0| ≤ M`); letting `s → ρ` gives the bound at `ρ`.
Nothing here uses the convergence of the Chebyshev series.
-/

namespace QCertBench.CHEBTRUNC

open Complex MeasureTheory Metric Filter Topology

local notation "π" => Real.pi

/-- The full-period integral `P_k = ∫_0^{2π} e^{-ikθ} f(cos θ) dθ`. -/
noncomputable def fullInt (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  ∫ θ in (0 : ℝ)..2 * π, exp (-((k * θ : ℝ) : ℂ) * I) * f (Real.cos θ)

lemma continuousOn_restrict {ρ : ℝ} {f : ℂ → ℂ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) :
    ContinuousOn (fun x : ℝ => f x) (Set.Icc (-1) 1) :=
  hf.continuousOn.comp continuous_ofReal.continuousOn fun _ hx => ofReal_mem_bernsteinEllipse hρ hx

/-- `a_k = (c_k / 2) P_k`, with `c_k = 2/π` (`1/π` for `k = 0`). -/
lemma chebCoeff_eq_fullInt {ρ : ℝ} {f : ℂ → ℂ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) (k : ℕ) :
    chebCoeff (fun x : ℝ => f x) k
      = ((if k = 0 then 1 / π else 2 / π : ℝ) : ℂ) / 2 * fullInt f k := by
  have h := integral_full_period (continuousOn_restrict hρ hf) (k : ℤ)
  simp only [Int.cast_natCast] at h
  rw [chebCoeff_eq_cos (continuousOn_restrict hρ hf), fullInt, h]
  ring

/-- The integrand `z^{-1-k} f(J z)` is differentiable on the annulus. -/
lemma differentiableAt_integrand {ρ : ℝ} {f : ℂ → ℂ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) (k : ℕ) {z : ℂ}
    (h1 : ρ⁻¹ < ‖z‖) (h2 : ‖z‖ < ρ) :
    DifferentiableAt ℂ (fun z => z ^ (-((k : ℤ) + 1)) * f (jouk z)) z := by
  have hρ0 : 0 < ρ := by linarith
  have hz : z ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith [inv_pos.2 hρ0]
  have hJ : DifferentiableAt ℂ jouk z :=
    (differentiableAt_id.add (differentiableAt_id.inv hz)).div_const 2
  have hfJ : DifferentiableAt ℂ f (jouk z) :=
    hf.differentiableAt ((isOpen_bernsteinEllipse ρ).mem_nhds (jouk_mem_bernsteinEllipse hρ h1 h2))
  exact (differentiableAt_zpow.2 (Or.inl hz)).mul (hfJ.comp z hJ)

/-- The elementary estimate after moving the contour to `|z| = s`, `1 ≤ s < ρ`:
`‖P_k‖ ≤ 2πM s^{-k}`. -/
lemma norm_fullInt_le {ρ M : ℝ} {f : ℂ → ℂ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (k : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < ρ) :
    ‖fullInt f k‖ ≤ 2 * π * M * s ^ (-(k : ℤ)) := by
  set g : ℂ → ℂ := fun z => z ^ (-((k : ℤ) + 1)) * f (jouk z) with hg
  have hin : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ s → ρ⁻¹ < ‖z‖ ∧ ‖z‖ < ρ := fun z h1 h2 =>
    ⟨lt_of_lt_of_le (inv_lt_one_of_one_lt₀ hρ) h1, lt_of_le_of_lt h2 hs2⟩
  have hd : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ s → DifferentiableAt ℂ g z := fun z h1 h2 =>
    differentiableAt_integrand hρ hf k (hin z h1 h2).1 (hin z h1 h2).2
  have hshift : (∮ z in C(0, s), g z) = ∮ z in C(0, 1), g z := by
    refine circleIntegral_eq_of_differentiable_on_annulus_off_countable one_pos hs1
      Set.countable_empty (fun z hz => ?_) (fun z hz => ?_)
    · obtain ⟨h1, h2⟩ := hz
      rw [mem_closedBall_zero_iff] at h1
      rw [mem_ball_zero_iff, not_lt] at h2
      exact (hd z h2 h1).continuousAt.continuousWithinAt
    · obtain ⟨⟨h1, h2⟩, _⟩ := hz
      rw [mem_ball_zero_iff] at h1
      rw [mem_closedBall_zero_iff, not_le] at h2
      exact hd z h2.le h1.le
  have hone : fullInt f k = -I * ∮ z in C(0, 1), g z := by
    rw [hg, circleIntegral_one, fullInt, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have hsph : ∀ z ∈ sphere (0 : ℂ) s, ‖g z‖ ≤ s ^ (-((k : ℤ) + 1)) * M := by
    intro z hz
    have hzs : ‖z‖ = s := by simpa using hz
    have hz' := hin z (hzs ▸ hs1) hzs.le
    simp only [hg, norm_mul, norm_zpow, hzs]
    exact mul_le_mul_of_nonneg_left (hM _ (jouk_mem_bernsteinEllipse hρ hz'.1 hz'.2))
      (by positivity)
  have hs0 : s ≠ 0 := by positivity
  rw [hone, norm_mul, norm_neg, norm_I, one_mul, ← hshift]
  calc ‖∮ z in C(0, s), g z‖ ≤ 2 * π * s * (s ^ (-((k : ℤ) + 1)) * M) :=
        circleIntegral.norm_integral_le_of_norm_le_const (by linarith) hsph
    _ = 2 * π * M * s ^ (-(k : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_add₀ hs0, zpow_one]
        field_simp

lemma norm_ofReal_div_two {c : ℝ} (hc : 0 ≤ c) (P : ℂ) : ‖((c : ℝ) : ℂ) / 2 * P‖ = c / 2 * ‖P‖ := by
  rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg hc]; norm_num

/-- **ATAP Theorem 8.1.** -/
theorem theorem81 : Theorem81 := by
  intro ρ M f hρ hf hM
  have hπ := Real.pi_pos
  refine ⟨?_, fun k hk => ?_⟩
  · rw [chebCoeff_eq_fullInt hρ hf 0]
    simp only [↓reduceIte]
    rw [norm_ofReal_div_two (by positivity)]
    have hb := norm_fullInt_le hρ hf hM 0 le_rfl hρ
    simp only [CharP.cast_eq_zero, neg_zero, zpow_zero, mul_one] at hb
    calc 1 / π / 2 * ‖fullInt f 0‖ ≤ 1 / π / 2 * (2 * π * M) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = M := by field_simp
  · have hk0 : k ≠ 0 := by omega
    have hbound : ∀ s, 1 < s → s < ρ →
        ‖chebCoeff (fun x : ℝ => f x) k‖ ≤ 2 * M * s ^ (-(k : ℤ)) := by
      intro s hs1 hs2
      rw [chebCoeff_eq_fullInt hρ hf k]
      simp only [hk0, ↓reduceIte]
      rw [norm_ofReal_div_two (by positivity)]
      have hb := norm_fullInt_le hρ hf hM k hs1.le hs2
      calc 2 / π / 2 * ‖fullInt f k‖ ≤ 2 / π / 2 * (2 * π * M * s ^ (-(k : ℤ))) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 2 * M * s ^ (-(k : ℤ)) := by field_simp
    have ht : Tendsto (fun s : ℝ => 2 * M * s ^ (-(k : ℤ))) (𝓝[<] ρ)
        (𝓝 (2 * M * ρ ^ (-(k : ℤ)))) :=
      ((continuousAt_const.mul (continuousAt_zpow₀ ρ _ (Or.inl (by linarith)))).tendsto).mono_left
        nhdsWithin_le_nhds
    exact ge_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsLT hρ) fun s hs => hbound s hs.1 hs.2)

end QCertBench.CHEBTRUNC
