import QCertBench.FOURIERLOW.Statement

/-!
# FOURIERLOW: `sin^ℓ` as a Fourier sum, and its truncation

`AGGW17` p. 49, (16), and pp. 49–50, (17). The source cites Chernoff's inequality [AS08, A.1.7] in the form
`∑_{m=⌈ℓ/2+M'⌉}^ℓ 2^{−ℓ} C(ℓ,m) ≤ e^{−2M'²/ℓ}`. It is proved here from `cosh s ≤ e^{s²/2}` (hard rule 4), for
both tails together.

The truncation is written by the frequency, `|2m − ℓ| ≤ 2M'`. That is the printed range
`⌈ℓ/2⌉ − M' ≤ m ≤ ⌊ℓ/2⌋ + M'` of (18) (`Sanity.band_iff`).
-/

namespace QCertBench.FOURIERLOW

open Finset Real

noncomputable section

/-- The frequency `2m − ℓ` of the `m`th term of (16). -/
def freq (ℓ m : ℕ) : ℤ := 2 * (m : ℤ) - ℓ

/-- The moment generating function of the binomial distribution. -/
theorem sum_choose_exp (ℓ : ℕ) (s : ℝ) :
    ∑ m ∈ range (ℓ + 1), (ℓ.choose m : ℝ) * exp (s * (freq ℓ m : ℝ)) = (2 * cosh s) ^ ℓ := by
  rw [show 2 * cosh s = exp s + exp (-s) by rw [Real.cosh_eq]; ring, add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, mul_comm]
  congr 2
  unfold freq
  push_cast [Nat.cast_sub hm']
  ring

/-- The total weight of the terms of (16) with `|2m − ℓ| > 2M'`. -/
def tailMass (ℓ M' : ℕ) : ℝ :=
  ∑ m ∈ (range (ℓ + 1)).filter (fun m => 2 * (M' : ℤ) < |freq ℓ m|), (ℓ.choose m : ℝ) / 2 ^ ℓ

/-- **Chernoff**, both tails: the mass with `|2m − ℓ| > 2M'` is at most `2 e^{−2M'²/ℓ}`. -/
theorem tailMass_le {ℓ : ℕ} (M' : ℕ) (hℓ : 0 < ℓ) :
    tailMass ℓ M' ≤ 2 * exp (-(2 * (M' : ℝ) ^ 2 / ℓ)) := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set s : ℝ := 2 * (M' : ℝ) / ℓ with hs
  have hs0 : 0 ≤ s := by positivity
  set t : ℝ := 2 * (M' : ℝ) with ht
  let E : ℕ → ℝ := fun m => exp (-(s * t)) * (exp (s * (freq ℓ m : ℝ)) + exp (-s * (freq ℓ m : ℝ)))
  have hE0 : ∀ m, 0 ≤ E m := fun m => by positivity
  have hE1 : ∀ m, 2 * (M' : ℤ) < |freq ℓ m| → 1 ≤ E m := by
    intro m hm
    have hcast : t < |(freq ℓ m : ℝ)| := by
      rw [ht]
      exact_mod_cast hm
    have hmain : exp (s * t) ≤ exp (s * (freq ℓ m : ℝ)) + exp (-s * (freq ℓ m : ℝ)) := by
      rcases lt_abs.mp hcast with h | h
      · have : exp (s * t) ≤ exp (s * (freq ℓ m : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hs0)
        have := Real.exp_pos (-s * (freq ℓ m : ℝ))
        linarith
      · have : exp (s * t) ≤ exp (-s * (freq ℓ m : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left h.le hs0
          linarith
        have := Real.exp_pos (s * (freq ℓ m : ℝ))
        linarith
    have : exp (-(s * t)) * exp (s * t) = 1 := by
      rw [← Real.exp_add]
      simp
    calc (1 : ℝ) = exp (-(s * t)) * exp (s * t) := this.symm
      _ ≤ E m := mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
  have hpow : (0 : ℝ) < 2 ^ ℓ := by positivity
  have h1 : tailMass ℓ M' ≤ ∑ m ∈ range (ℓ + 1), (ℓ.choose m : ℝ) / 2 ^ ℓ * E m := by
    unfold tailMass
    calc ∑ m ∈ (range (ℓ + 1)).filter (fun m => 2 * (M' : ℤ) < |freq ℓ m|), (ℓ.choose m : ℝ) / 2 ^ ℓ
        ≤ ∑ m ∈ (range (ℓ + 1)).filter (fun m => 2 * (M' : ℤ) < |freq ℓ m|),
            (ℓ.choose m : ℝ) / 2 ^ ℓ * E m := by
          refine Finset.sum_le_sum fun m hm => ?_
          have := hE1 m (Finset.mem_filter.mp hm).2
          exact le_mul_of_one_le_right (by positivity) this
      _ ≤ ∑ m ∈ range (ℓ + 1), (ℓ.choose m : ℝ) / 2 ^ ℓ * E m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun m _ _ => mul_nonneg (by positivity) (hE0 m)
  have h2 : ∑ m ∈ range (ℓ + 1), (ℓ.choose m : ℝ) / 2 ^ ℓ * E m
      = 2 * (exp (-(s * t)) * cosh s ^ ℓ) := by
    have ha := sum_choose_exp ℓ s
    have hb := sum_choose_exp ℓ (-s)
    rw [Real.cosh_neg] at hb
    have hsplit : ∀ m ∈ range (ℓ + 1), (ℓ.choose m : ℝ) / 2 ^ ℓ * E m
        = exp (-(s * t)) / 2 ^ ℓ * ((ℓ.choose m : ℝ) * exp (s * (freq ℓ m : ℝ)))
          + exp (-(s * t)) / 2 ^ ℓ * ((ℓ.choose m : ℝ) * exp (-s * (freq ℓ m : ℝ))) := by
      intro m _
      simp only [E]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb,
      mul_pow]
    field_simp
    ring
  have h3 : cosh s ^ ℓ ≤ exp (s ^ 2 / 2) ^ ℓ :=
    pow_le_pow_left₀ (Real.cosh_pos s).le (Real.cosh_le_exp_half_sq s) ℓ
  have h4 : exp (-(s * t)) * exp (s ^ 2 / 2) ^ ℓ = exp (-(2 * (M' : ℝ) ^ 2 / ℓ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hs, ht]
    field_simp
    ring
  calc tailMass ℓ M' ≤ 2 * (exp (-(s * t)) * cosh s ^ ℓ) := h1.trans_eq h2
    _ ≤ 2 * (exp (-(s * t)) * exp (s ^ 2 / 2) ^ ℓ) := by
        have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(s * t))).le
        linarith
    _ = 2 * exp (-(2 * (M' : ℝ) ^ 2 / ℓ)) := by rw [h4]

/-- There is nothing to truncate at `ℓ = 0`. -/
theorem tailMass_zero (M' : ℕ) : tailMass 0 M' = 0 := by
  unfold tailMass
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
  have : m = 0 := by simpa using hm1
  subst this
  simp [freq] at hm2
  omega

/-- The `m`th term of (16): `(i/2)^ℓ (−1)^m C(ℓ,m) e^{iz(2m−ℓ)}`. -/
def sinTerm (ℓ m : ℕ) (z : ℝ) : ℂ :=
  (Complex.I / 2) ^ ℓ * ((-1) ^ m * (ℓ.choose m : ℂ)) *
    Complex.exp (Complex.I * (z : ℂ) * (freq ℓ m : ℂ))

/-- **(16):** `sin^ℓ(z) = (i/2)^ℓ ∑_{m=0}^ℓ (−1)^m C(ℓ,m) e^{iz(2m−ℓ)}`. -/
theorem sin_pow_eq (ℓ : ℕ) (z : ℝ) :
    ((sin z : ℝ) : ℂ) ^ ℓ = ∑ m ∈ range (ℓ + 1), sinTerm ℓ m z := by
  have hs : ((sin z : ℝ) : ℂ)
      = Complex.I / 2 * (-Complex.exp (Complex.I * (z : ℂ)) + Complex.exp (-(Complex.I * (z : ℂ)))) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have e1 : -(z : ℂ) * Complex.I = -(Complex.I * (z : ℂ)) := by ring
    have e2 : (z : ℂ) * Complex.I = Complex.I * (z : ℂ) := by ring
    rw [e1, e2]
    ring
  rw [hs, mul_pow, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  unfold sinTerm
  rw [neg_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp : Complex.exp (Complex.I * (z : ℂ) * (freq ℓ m : ℂ))
      = Complex.exp ((m : ℂ) * (Complex.I * (z : ℂ))) *
        Complex.exp (((ℓ - m : ℕ) : ℂ) * -(Complex.I * (z : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    unfold freq
    push_cast [Nat.cast_sub hm']
    ring
  rw [hexp]
  ring

/-- The size of a term of (16). -/
theorem norm_sinTerm (ℓ m : ℕ) (z : ℝ) : ‖sinTerm ℓ m z‖ = (ℓ.choose m : ℝ) / 2 ^ ℓ := by
  unfold sinTerm
  have he : Complex.I * (z : ℂ) * (freq ℓ m : ℂ) = ((z * (freq ℓ m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_mul, norm_pow, norm_pow, norm_div,
    Complex.norm_I, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  simp only [mul_one, one_mul, Complex.norm_ofNat, one_div, inv_pow]
  field_simp

/-- The truncation of (16) to the frequencies `|2m − ℓ| ≤ 2M'`. -/
def sinTrunc (ℓ M' : ℕ) (z : ℝ) : ℂ :=
  ∑ m ∈ (range (ℓ + 1)).filter (fun m => |freq ℓ m| ≤ 2 * (M' : ℤ)), sinTerm ℓ m z

/-- The truncation error is at most the mass of what is dropped. -/
theorem norm_sin_pow_sub_trunc_le (ℓ M' : ℕ) (z : ℝ) :
    ‖((sin z : ℝ) : ℂ) ^ ℓ - sinTrunc ℓ M' z‖ ≤ tailMass ℓ M' := by
  rw [sin_pow_eq, ← Finset.sum_filter_add_sum_filter_not (range (ℓ + 1))
    (fun m => |freq ℓ m| ≤ 2 * (M' : ℤ)) (fun m => sinTerm ℓ m z)]
  unfold sinTrunc tailMass
  rw [add_sub_cancel_left]
  have hf : (range (ℓ + 1)).filter (fun m => ¬ |freq ℓ m| ≤ 2 * (M' : ℤ))
      = (range (ℓ + 1)).filter (fun m => 2 * (M' : ℤ) < |freq ℓ m|) :=
    Finset.filter_congr fun m _ => not_le
  rw [hf]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun m _ => norm_sinTerm ℓ m z

/-- The weights of the kept terms sum to at most `1`: `∑_{m=0}^ℓ C(ℓ,m) = 2^ℓ`. -/
theorem sum_norm_sinTerm_le (ℓ M' : ℕ) (z : ℝ) :
    ∑ m ∈ (range (ℓ + 1)).filter (fun m => |freq ℓ m| ≤ 2 * (M' : ℤ)), ‖sinTerm ℓ m z‖ ≤ 1 := by
  have hpow : (0 : ℝ) < 2 ^ ℓ := by positivity
  simp only [norm_sinTerm]
  calc ∑ m ∈ (range (ℓ + 1)).filter (fun m => |freq ℓ m| ≤ 2 * (M' : ℤ)), (ℓ.choose m : ℝ) / 2 ^ ℓ
      ≤ ∑ m ∈ range (ℓ + 1), (ℓ.choose m : ℝ) / 2 ^ ℓ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun m _ _ => by positivity
    _ = 1 := by
        rw [← Finset.sum_div]
        have : ∑ m ∈ range (ℓ + 1), (ℓ.choose m : ℝ) = 2 ^ ℓ := by
          exact_mod_cast Nat.sum_range_choose ℓ
        rw [this, div_self hpow.ne']

end

end QCertBench.FOURIERLOW
