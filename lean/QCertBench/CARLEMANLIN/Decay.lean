import QCertBench.CARLEMANLIN.Basic

/-!
# CARLEMANLIN: Lemma 1 (decay of the solution)

LKK20 Lemma 1 in the reading of `Statement.lean`. The proof follows (4.2)–(4.3): along a solution,
`d‖u‖²/dt ≤ 2‖u‖(‖F₂‖‖u‖² + ℓ‖u‖ + f₀)`, and `R < 1` makes the quadratic negative at `‖u_in‖`.
Instead of the comparison with the Riccati solution (4.4)–(4.10), a barrier argument at the level
`‖u_in‖` gives `‖u(t)‖ ≤ ‖u_in‖` (`decay_le`), and a slope argument gives the strict inequality
(`decay_lt`) (reading R12). The roots `r±` are handled by `roots`.
-/

namespace QCertBench.CARLEMANLIN.P

open Set Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- (4.2): `⟨u, F₂u^{⊗2} + F₁u + f⟩ ≤ ‖u‖(‖F₂‖‖u‖² + ℓ‖u‖ + f₀)` when `‖f‖ ≤ f₀` and
`⟨v, F₁v⟩ ≤ ℓ‖v‖²`. -/
theorem inner_rhs_le (F2 : Vec2 n →L[ℝ] Vec n) (F1 : Vec n →L[ℝ] Vec n) (ℓ : ℝ)
    (hF1 : ∀ v : Vec n, ⟪v, F1 v⟫ ≤ ℓ * ‖v‖ ^ 2) (f0 : ℝ) (u f : Vec n) (hf : ‖f‖ ≤ f0) :
    ⟪u, F2 (sq u) + F1 u + f⟫ ≤ ‖u‖ * (‖F2‖ * ‖u‖ ^ 2 + ℓ * ‖u‖ + f0) := by
  rw [inner_add_right, inner_add_right]
  have h1 : ⟪u, F2 (sq u)⟫ ≤ ‖u‖ * (‖F2‖ * ‖u‖ ^ 2) := by
    calc ⟪u, F2 (sq u)⟫ ≤ ‖u‖ * ‖F2 (sq u)‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖F2‖ * ‖u‖ ^ 2) := by
        gcongr
        calc ‖F2 (sq u)‖ ≤ ‖F2‖ * ‖sq u‖ := F2.le_opNorm _
          _ = ‖F2‖ * ‖u‖ ^ 2 := by rw [norm_sq']
  have h2 := hF1 u
  have h3 : ⟪u, f⟫ ≤ ‖u‖ * f0 :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
  have h4 : ‖u‖ * (‖F2‖ * ‖u‖ ^ 2 + ℓ * ‖u‖ + f0) =
      ‖u‖ * (‖F2‖ * ‖u‖ ^ 2) + ℓ * ‖u‖ ^ 2 + ‖u‖ * f0 := by ring
  linarith

/-- `R < 1` iff the quadratic `‖F₂‖x² + ℓx + f₀` is negative at `x = ‖u_in‖` (proof of Lemma 1). -/
theorem quad_neg (F2 : Vec2 n →L[ℝ] Vec n) (uin : Vec n) (ℓ f0 : ℝ) (hℓ : ℓ < 0)
    (huin : uin ≠ 0) (hR : Rnum F2 uin ℓ f0 < 1) :
    ‖F2‖ * ‖uin‖ ^ 2 + ℓ * ‖uin‖ + f0 < 0 := by
  have hx : 0 < ‖uin‖ := norm_pos_iff.mpr huin
  unfold Rnum at hR
  rw [abs_of_neg hℓ, div_lt_one (by linarith)] at hR
  have h := mul_lt_mul_of_pos_right hR hx
  rw [add_mul, div_mul_cancel₀ _ hx.ne'] at h
  nlinarith

/-- The roots of Lemma 1: `r±` are distinct real roots of `‖F₂‖x² + ℓx + f₀`, `0 ≤ r₋ < r₊`, and
`r₋ < ‖u_in‖ < r₊`. -/
theorem roots (F2 : Vec2 n →L[ℝ] Vec n) (uin : Vec n) (ℓ f0 : ℝ) (hℓ : ℓ < 0) (hf0 : 0 ≤ f0)
    (huin : uin ≠ 0) (hF2 : F2 ≠ 0) (hR : Rnum F2 uin ℓ f0 < 1) :
    0 < ℓ ^ 2 - 4 * ‖F2‖ * f0 ∧
      ‖F2‖ * rMinus F2 ℓ f0 ^ 2 + ℓ * rMinus F2 ℓ f0 + f0 = 0 ∧
      ‖F2‖ * rPlus F2 ℓ f0 ^ 2 + ℓ * rPlus F2 ℓ f0 + f0 = 0 ∧
      0 ≤ rMinus F2 ℓ f0 ∧ rMinus F2 ℓ f0 < rPlus F2 ℓ f0 ∧
      rMinus F2 ℓ f0 < ‖uin‖ ∧ ‖uin‖ < rPlus F2 ℓ f0 := by
  have ha : 0 < ‖F2‖ := norm_pos_iff.mpr hF2
  have hx : 0 < ‖uin‖ := norm_pos_iff.mpr huin
  have hp := quad_neg F2 uin ℓ f0 hℓ huin hR
  set a := ‖F2‖ with ha_def
  set x0 := ‖uin‖ with hx0_def
  have hD : 0 < ℓ ^ 2 - 4 * a * f0 := by nlinarith [sq_nonneg (2 * a * x0 + ℓ)]
  set s := √(ℓ ^ 2 - 4 * a * f0) with hs_def
  have hs : s ^ 2 = ℓ ^ 2 - 4 * a * f0 := Real.sq_sqrt hD.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hD
  have hsl : s ≤ -ℓ := norm_le_of_sq (by linarith) (by nlinarith) hs0.le
  have hm : rMinus F2 ℓ f0 = (-ℓ - s) / (2 * a) := rfl
  have hpl : rPlus F2 ℓ f0 = (-ℓ + s) / (2 * a) := rfl
  set rm := rMinus F2 ℓ f0
  set rp := rPlus F2 ℓ f0
  have h2m : 2 * a * rm + ℓ + s = 0 := by
    rw [hm]
    field_simp
    ring
  have h2p : 2 * a * rp + ℓ - s = 0 := by
    rw [hpl]
    field_simp
    ring
  have hroot_m : a * rm ^ 2 + ℓ * rm + f0 = 0 := by
    have : 4 * a * (a * rm ^ 2 + ℓ * rm + f0) = 0 := by
      linear_combination (2 * a * rm + ℓ - s) * h2m + hs
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hroot_p : a * rp ^ 2 + ℓ * rp + f0 = 0 := by
    have : 4 * a * (a * rp ^ 2 + ℓ * rp + f0) = 0 := by
      linear_combination (2 * a * rp + ℓ + s) * h2p + hs
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hlt : rm < rp := by
    rw [hm, hpl]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hfac : a * (x0 - rm) * (x0 - rp) = a * x0 ^ 2 + ℓ * x0 + f0 := by
    have hsum : a * (rm + rp) = -ℓ := by linear_combination (h2m + h2p) / 2
    have hprod : a * rm * rp = f0 := by
      have : 4 * a * (a * rm * rp - f0) = 0 := by
        linear_combination (2 * a * rp) * h2m + (-ℓ - s) * h2p - hs
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    linear_combination (-x0) * hsum + hprod
  have hneg : (x0 - rm) * (x0 - rp) < 0 := by
    have : a * ((x0 - rm) * (x0 - rp)) < 0 := by rw [← mul_assoc, hfac]; exact hp
    exact (mul_neg_iff.mp this).elim (fun h => h.2) (fun h => absurd h.1 (not_lt.mpr ha.le))
  refine ⟨hD, hroot_m, hroot_p, ?_, hlt, ?_, ?_⟩
  · rw [hm]
    exact div_nonneg (by linarith) (by positivity)
  · by_contra h
    have h' := not_lt.mp h
    nlinarith
  · by_contra h
    have h' := not_lt.mp h
    nlinarith

/-- The barrier at the level `‖u_in‖`: at a time where `‖u(t)‖ = ‖u_in‖`, `d‖u‖²/dt < 0`. -/
theorem barrier (F2 : Vec2 n →L[ℝ] Vec n) (F1 : Vec n →L[ℝ] Vec n) (f : Vec n) (uin v : Vec n)
    (ℓ f0 : ℝ) (hℓ : ℓ < 0) (hF1 : ∀ v : Vec n, ⟪v, F1 v⟫ ≤ ℓ * ‖v‖ ^ 2) (hf : ‖f‖ ≤ f0)
    (huin : uin ≠ 0) (hR : Rnum F2 uin ℓ f0 < 1) (hv : ‖v‖ = ‖uin‖) :
    2 * ⟪v, F2 (sq v) + F1 v + f⟫ < 0 := by
  have hx : 0 < ‖uin‖ := norm_pos_iff.mpr huin
  have hp := quad_neg F2 uin ℓ f0 hℓ huin hR
  have h := inner_rhs_le F2 F1 ℓ hF1 f0 v f hf
  rw [hv] at h
  nlinarith [mul_neg_of_pos_of_neg hx hp]

/-- `‖u(t)‖ ≤ ‖u_in‖` on `[0, T]`, and `< ‖u_in‖` on `(0, T]`. -/
theorem decay (F2 : Vec2 n →L[ℝ] Vec n) (F1 : Vec n →L[ℝ] Vec n) (F0 : ℝ → Vec n) (uin : Vec n)
    (u : ℝ → Vec n) (T ℓ f0 : ℝ) (hℓ : ℓ < 0) (hF1 : ∀ v : Vec n, ⟪v, F1 v⟫ ≤ ℓ * ‖v‖ ^ 2)
    (hF0 : ∀ t ∈ Icc 0 T, ‖F0 t‖ ≤ f0) (huin : uin ≠ 0) (hR : Rnum F2 uin ℓ f0 < 1)
    (hu : SolvesQuad F2 F1 F0 uin T u) :
    (∀ t ∈ Icc 0 T, ‖u t‖ ≤ ‖uin‖) ∧ ∀ t ∈ Ioc 0 T, ‖u t‖ < ‖uin‖ := by
  obtain ⟨hu0, hud⟩ := hu
  have hx : 0 < ‖uin‖ := norm_pos_iff.mpr huin
  set φ : ℝ → ℝ := fun t => ‖u t‖ ^ 2 with hφ_def
  set φ' : ℝ → ℝ := fun t => 2 * ⟪u t, F2 (sq (u t)) + F1 (u t) + F0 t⟫ with hφ'_def
  have hφ : ∀ t ∈ Icc 0 T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t := fun t ht =>
    (hud t ht).norm_sq
  have hkey : ∀ t ∈ Icc 0 T, φ t = ‖uin‖ ^ 2 → φ' t < 0 := by
    intro t ht he
    have hn : ‖u t‖ = ‖uin‖ := by
      have h1 : ‖u t‖ ^ 2 = ‖uin‖ ^ 2 := he
      rw [← Real.sqrt_sq (norm_nonneg (u t)), h1, Real.sqrt_sq hx.le]
    exact barrier F2 F1 (F0 t) uin (u t) ℓ f0 hℓ hF1 (hF0 t ht) huin hR hn
  have hle : ∀ t ∈ Icc 0 T, φ t ≤ ‖uin‖ ^ 2 := by
    intro t ht
    have hcont : ContinuousOn φ (Icc 0 T) := fun s hs => (hφ s hs).continuousWithinAt
    exact image_le_of_deriv_right_lt_deriv_boundary' hcont
      (fun s hs => (hφ s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (B := fun _ => ‖uin‖ ^ 2) (B' := fun _ => 0) (by simp [φ, hu0]) continuousOn_const
      (fun s _ => hasDerivWithinAt_const _ _ _)
      (fun s hs he => hkey s (Ico_subset_Icc_self hs) he) ht
  have hlt : ∀ t ∈ Ioc 0 T, φ t < ‖uin‖ ^ 2 := by
    intro t ht
    have htI : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    refine lt_of_le_of_ne (hle t htI) fun heq => ?_
    have hneg := hkey t htI heq
    have hd := (hasDerivWithinAt_iff_tendsto_slope).mp (hφ t htI)
    have hev : ∀ᶠ s in 𝓝[Icc 0 T \ {t}] t, slope φ t s < 0 := hd (Iio_mem_nhds hneg)
    have hsub : Icc 0 T \ {t} ∈ 𝓝[<] t :=
      mem_of_superset (Ioo_mem_nhdsLT ht.1) fun s hs =>
        ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, ne_of_lt hs.2⟩
    have hev2 : ∀ᶠ s in 𝓝[<] t, slope φ t s < 0 ∧ s ∈ Ioo 0 t :=
      (hev.filter_mono (nhdsWithin_le_of_mem hsub)).and (Ioo_mem_nhdsLT ht.1)
    obtain ⟨s, hsl, hs⟩ := hev2.exists
    rw [slope_def_field] at hsl
    have hst : s - t < 0 := by linarith [hs.2]
    have hgt : φ t < φ s := by
      rcases div_neg_iff.mp hsl with h | h
      · linarith [h.1]
      · linarith [h.2]
    have := hle s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    linarith
  refine ⟨fun t ht => norm_le_of_sq hx.le (hle t ht) (norm_nonneg _), fun t ht => ?_⟩
  exact lt_of_pow_lt_pow_left₀ 2 hx.le (hlt t ht)

end QCertBench.CARLEMANLIN.P
