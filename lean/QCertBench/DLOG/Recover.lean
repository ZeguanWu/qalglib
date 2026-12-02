import QCertBench.DLOG.Basic

/-!
# DLOG: (6.18)–(6.19), recovering `r` from one good pair

`c' = (c(p−1) − {c(p−1)}_q)/q` is the integer `⌈c(p−1)/q − 1/2⌉`. By (6.10) and `T = d + rqc'/(p−1)`,
`T` is within `1/2` of a multiple `qn` of `q`, which is (6.18) after dividing by `q`. Multiplying by
`p − 1` puts `(p−1)d/q` within `(p−1)/(2q) < 1/2` of the integer `(p−1)n − rc'`, so rounding gives it:
`round((p−1)d/q) ≡ −rc' (mod p − 1)`. If `c'` is prime to `p − 1`, any `s < p − 1` with the same
property has `(p − 1) ∣ (s − r)c'`, so `s = r`.
-/

namespace QCertBench.DLOG

open Finset

noncomputable section

lemma round_eq_of_abs_lt (y : ℝ) (z : ℤ) (h : |y - z| < 1 / 2) : round y = z := by
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith

theorem recover : Recover := by
  intro p g x r m k h c d hc hd hgood
  have hpos := setting_pm1_pos h
  have hpm1 := setting_pm1 h
  have hq : (0 : ℝ) < 2 ^ m := by positivity
  have hpq : (p : ℝ) < 2 ^ m := by exact_mod_cast h.2.2.2.2.1
  have hp3 := setting_three h
  have hqgt : (1 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    push_cast
    linarith
  -- (6.18)
  obtain ⟨n, hn⟩ := (abs_braceq_le_half_iff _ _ hqgt).1 hgood.1
  rw [tVal_eq p (2 ^ m) r c d hpos.ne'] at hn
  push_cast at hn
  have h618 : |(d : ℝ) / 2 ^ m + r * cPrime p (2 ^ m) c / ((p : ℝ) - 1) - n| ≤ 1 / (2 * 2 ^ m) := by
    have key : (d : ℝ) / 2 ^ m + r * cPrime p (2 ^ m) c / ((p : ℝ) - 1) - n =
        ((d : ℝ) + r * 2 ^ m * cPrime p (2 ^ m) c / ((p : ℝ) - 1) - 2 ^ m * n) / 2 ^ m := by
      field_simp
    rw [key, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    have e : 1 / (2 * (2 : ℝ) ^ m) * 2 ^ m = 1 / 2 := by
      field_simp
    rw [e]
    exact hn
  -- rounding
  have hround : round (((p : ℝ) - 1) * d / 2 ^ m) =
      ((p - 1 : ℕ) : ℤ) * n - r * cPrime p (2 ^ m) c := by
    apply round_eq_of_abs_lt
    push_cast
    rw [← hpm1]
    have e : ((p : ℝ) - 1) * d / 2 ^ m - (((p : ℝ) - 1) * n - r * cPrime p (2 ^ m) c) =
        ((p : ℝ) - 1) * ((d : ℝ) / 2 ^ m + r * cPrime p (2 ^ m) c / ((p : ℝ) - 1) - n) := by
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos hpos]
    calc _ ≤ ((p : ℝ) - 1) * (1 / (2 * 2 ^ m)) := mul_le_mul_of_nonneg_left h618 hpos.le
      _ < 1 / 2 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
  have hdvd : ((p - 1 : ℕ) : ℤ) ∣ round (((p : ℝ) - 1) * d / 2 ^ m) + r * cPrime p (2 ^ m) c := by
    rw [hround]
    exact ⟨n, by ring⟩
  refine ⟨?_, ⟨n, h618⟩, hdvd, ?_⟩
  · rw [braceq, cPrime]
    push_cast
    field_simp
    ring
  · intro hcop s hs hs'
    have h2 : ((p - 1 : ℕ) : ℤ) ∣ ((s : ℤ) - r) * cPrime p (2 ^ m) c := by
      have := dvd_sub hs' hdvd
      convert this using 1
      ring
    have h3 := hcop.symm.dvd_of_dvd_mul_right h2
    have hr := h.2.2.1
    have h4 : (s : ℤ) - r = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h3
      rw [abs_lt]
      constructor <;> omega
    omega

end

end QCertBench.DLOG
