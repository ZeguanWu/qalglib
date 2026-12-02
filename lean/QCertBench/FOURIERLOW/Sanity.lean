import QCertBench.FOURIERLOW.Main

/-!
# FOURIERLOW: sanity checks

Not part of the proof. They show that the definitions are the printed objects, that the hypotheses can
hold for every parameter the source covers, and that the conclusion is not trivial.
-/

namespace QCertBench.FOURIERLOW

open Finset

noncomputable section

/-- `M` is the printed `max(2⌈ln(4A/ε) 1/δ⌉, 0)`. -/
theorem degree_cast (A ε δ : ℝ) :
    (degree A ε δ : ℤ) = max (2 * ⌈Real.log (4 * A / ε) * (1 / δ)⌉) 0 :=
  Int.toNat_of_nonneg (le_max_right _ _)

/-- `c` has `2M + 1` entries. -/
theorem card_index (M : ℕ) : (Icc (-(M : ℤ)) M).card = 2 * M + 1 := by
  rw [Int.card_Icc]
  omega

/-- At `‖a‖₁ = 0`, `Real.log 0 = 0` gives `M = 0`. -/
theorem degree_zero (ε δ : ℝ) : degree 0 ε δ = 0 := by
  simp [degree, degreeInt]

/-- `M = 0` for `‖a‖₁ ≤ ε/4`, where the logarithm is not positive. -/
theorem degree_eq_zero_of_le {A ε δ : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hδ : 0 < δ) (h : A ≤ ε / 4) :
    degree A ε δ = 0 := by
  have h1 : 4 * A / ε ≤ 1 := by
    rw [div_le_one hε]
    linarith
  have h0 : 0 ≤ 4 * A / ε := by positivity
  have hlog : Real.log (4 * A / ε) ≤ 0 := Real.log_nonpos h0 h1
  have hmul : Real.log (4 * A / ε) * (1 / δ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hlog (by positivity)
  have hceil : ⌈Real.log (4 * A / ε) * (1 / δ)⌉ ≤ 0 := Int.ceil_le.mpr (by simpa using hmul)
  have : degreeInt A ε δ = 0 := by
    unfold degreeInt
    omega
  simp [degree, this]

/-- `M ≥ 2` once `‖a‖₁ > ε/4`: this is the printed formula, although the proof's first case says
"`M = 0`" up to `‖a‖₁ < ε/2` (reading R6). -/
theorem two_le_degree {A ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (h : ε / 4 < A) :
    2 ≤ degree A ε δ := by
  have h1 : 1 < 4 * A / ε := by
    rw [one_lt_div hε]
    linarith
  have hlog : 0 < Real.log (4 * A / ε) := Real.log_pos h1
  have hmul : 0 < Real.log (4 * A / ε) * (1 / δ) := mul_pos hlog (by positivity)
  have hceil : 1 ≤ ⌈Real.log (4 * A / ε) * (1 / δ)⌉ := by
    have := Int.ceil_pos.mpr hmul
    omega
  have hc := degree_cast A ε δ
  have hge : (2 : ℤ) ≤ (degree A ε δ : ℤ) := by
    rw [hc]
    exact le_max_of_le_left (by omega)
  exact_mod_cast hge

/-- The hypotheses hold for every `δ, ε, K, a`: take `f` to be the polynomial itself. -/
theorem hypothesis_holds (δ ε : ℝ) (hε : 0 < ε) (K : ℕ) (a : ℕ → ℂ) :
    ∀ x ∈ Set.Icc (-1 + δ) (1 - δ), ‖polySum K a x - polySum K a x‖ ≤ ε / 4 := by
  intro x _
  simp only [sub_self, norm_zero]
  positivity

/-- The interval of the source is not empty for any `δ ∈ (0, 1)`. -/
theorem interval_nonempty {δ : ℝ} (h : δ < 1) : (0 : ℝ) ∈ Set.Icc (-1 + δ) (1 - δ) := by
  constructor <;> linarith

/-- The weight bound says something: every approximation has `‖c‖₁ ≥ |f(x)| − ε`. -/
theorem weight_lower_bound (M : ℕ) (c : ℤ → ℂ) (f : ℝ → ℂ) (ε x : ℝ)
    (h : ‖f x - fourierSum M c x‖ ≤ ε) : ‖f x‖ - ε ≤ coeffWeight M c := by
  have hs : ‖fourierSum M c x‖ ≤ coeffWeight M c := by
    unfold fourierSum coeffWeight
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul]
    have : ‖Complex.exp (Complex.I * (Real.pi : ℂ) * (m : ℂ) / 2 * (x : ℂ))‖ = 1 := by
      have : Complex.I * (Real.pi : ℂ) * (m : ℂ) / 2 * (x : ℂ)
          = ((Real.pi * m / 2 * x : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [this, mul_one]
  have ht : ‖f x‖ ≤ ‖f x - fourierSum M c x‖ + ‖fourierSum M c x‖ := by
    simpa using norm_add_le (f x - fourierSum M c x) (fourierSum M c x)
  linarith

/-- The coefficients of the polynomial `x`. -/
def linearCoeff : ℕ → ℂ := fun k => if k = 1 then 1 else 0

theorem polySum_linear (x : ℝ) : polySum 1 linearCoeff x = x := by
  simp [polySum, linearCoeff]

theorem weight_linear : weight 1 linearCoeff = 1 := by
  simp [weight, linearCoeff, Finset.sum_range_succ]

/-- The frequencies matter: at `δ = 1/2`, `ε = 1/4`, the function `x` has no approximation with `M = 0`,
that is, by a constant. -/
theorem no_constant_approx (c : ℤ → ℂ) :
    ¬ ∀ x ∈ Set.Icc (-1 + (1 / 2 : ℝ)) (1 - 1 / 2), ‖(x : ℂ) - fourierSum 0 c x‖ ≤ 1 / 4 := by
  intro h
  have hp := h (1 / 2) (by constructor <;> norm_num)
  have hm := h (-1 / 2) (by constructor <;> norm_num)
  have h0 : ∀ x : ℝ, fourierSum 0 c x = c 0 := by
    intro x
    simp [fourierSum]
  rw [h0] at hp hm
  have ht := norm_sub_le (((1 / 2 : ℝ) : ℂ) - c 0) (((-1 / 2 : ℝ) : ℂ) - c 0)
  have e : ((1 / 2 : ℝ) : ℂ) - c 0 - (((-1 / 2 : ℝ) : ℂ) - c 0) = 1 := by
    push_cast
    ring
  rw [e, norm_one] at ht
  linarith

/-- And the formula gives more than `M = 0` there. -/
theorem degree_linear_pos : 2 ≤ degree (weight 1 linearCoeff) (1 / 4) (1 / 2) := by
  rw [weight_linear]
  exact two_le_degree (by norm_num) (by norm_num) (by norm_num)

/-- The main theorem at work on `f(x) = x`, `δ = 1/2`, `ε = 1/4`: an approximation exists with the printed
`M ≥ 2`, and its weight is at most `1`, although no constant approximates `x` there (`no_constant_approx`). -/
theorem linear_instance :
    ∃ c : ℤ → ℂ,
      (∀ x ∈ Set.Icc (-1 + (1 / 2 : ℝ)) (1 - 1 / 2),
        ‖(x : ℂ) - fourierSum (degree (weight 1 linearCoeff) (1 / 4) (1 / 2)) c x‖ ≤ 1 / 4) ∧
      coeffWeight (degree (weight 1 linearCoeff) (1 / 4) (1 / 2)) c ≤ 1 := by
  have h := statement (1 / 2) (1 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ 1 linearCoeff
    (fun x => (x : ℂ)) (fun x _ => by
      simp only [polySum_linear, sub_self, norm_zero]
      norm_num)
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, h1, h2.trans_eq weight_linear⟩

/-- `K` enters `M` only through `‖a‖₁`: the same weight gives the same `M` at any two degrees. -/
theorem degree_depends_only_on_weight (K K' : ℕ) (a a' : ℕ → ℂ) (ε δ : ℝ)
    (h : weight K a = weight K' a') : degree (weight K a) ε δ = degree (weight K' a') ε δ := by
  rw [h]

/-- The printed range of `m` in (18), `⌈ℓ/2⌉ − M' ≤ m ≤ ⌊ℓ/2⌋ + M'`, is the band `|2m − ℓ| ≤ 2M'` that `sinTrunc`
keeps. (Added 2026-10-31 after Astra's N1; it replaces a theorem whose source attribution was wrong: issue
FOURIERLOW-2 was withdrawn.) -/
theorem band_iff (ℓ M' m : ℕ) :
    (((ℓ + 1) / 2 : ℕ) : ℤ) - M' ≤ m ∧ (m : ℤ) ≤ ((ℓ / 2 : ℕ) : ℤ) + M' ↔ |freq ℓ m| ≤ 2 * (M' : ℤ) := by
  rw [abs_le]
  unfold freq
  omega

end

end QCertBench.FOURIERLOW
