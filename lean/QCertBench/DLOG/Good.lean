import QCertBench.DLOG.Eq67
import QCertBench.DLOG.Integral

/-!
# DLOG: (6.10)–(6.17), the probability of a good output

Shor's route. Replace `T` by `{T}_q` (the phase has period `q`); then the `b`-th term of the sum in
(6.7) is `e^{iψ_b}` up to the common factor `e^{iπ{T}_q(p−2)/q}`, with
`ψ_b = 2π{T}_q(b − N/2)/q + 2πV_b/q`, `N = p − 2`. By (6.10) `|{T}_q| ≤ 1/2`, and by (6.11) and
`|br/(p−1) − ⌊(br + j)/(p−1)⌋| ≤ 1` we have `|V_b| ≤ q/12`; so `|ψ_b| ≤ π/6 + π|b − N/2|/N` (as
`N < q`), and the component of the sum along the common direction is at least
`∑_b cos(π/6 + π|b/N − 1/2|)` ((6.12)–(6.15)). That sum is at least `N(√3 − 1)/π − 3`
(`QCertBench.DLOG.Integral`), whose square exceeds `(p − 1)²/20` once `p ≥ 400`; with (6.4)
the probability is at least `1/(20q²)` ((6.16)–(6.17)).
-/

namespace QCertBench.DLOG

open Complex Finset

noncomputable section

/-- **The component estimate (6.12)–(6.15)**: if `|τ| ≤ 1/2`, `|V_b| ≤ q/12` and `N ≤ q`, then
`|∑_{b=0}^{N} e^{2πibτ/q} e^{2πiV_b/q}| ≥ ∑_{b=0}^{N} cos(π/6 + π|b − N/2|/N)`. -/
lemma norm_sum_ge (N : ℕ) (hN : 0 < N) (q : ℕ) (hNq : (N : ℝ) ≤ q) (τ : ℝ) (hτ : |τ| ≤ 1 / 2)
    (V : ℕ → ℝ) (hV : ∀ b, |V b| ≤ (q : ℝ) / 12) :
    ∑ b ∈ range (N + 1), hfun N b ≤
      ‖∑ b ∈ range (N + 1), ephase q ((b : ℝ) * τ) * ephase q (V b)‖ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : (0 : ℝ) < q := lt_of_lt_of_le hN' hNq
  have hpi := Real.pi_pos
  have hterm : ∀ b : ℕ, cexp (((-(Real.pi * τ * N / q)) : ℝ) * I) *
      (ephase q ((b : ℝ) * τ) * ephase q (V b)) =
      cexp (((2 * Real.pi * ((b : ℝ) * τ + V b) / q - Real.pi * τ * N / q : ℝ) : ℂ) * I) := by
    intro b
    rw [ephase_mul, ephase_eq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc ∑ b ∈ range (N + 1), hfun N b
      ≤ ∑ b ∈ range (N + 1),
          Real.cos (2 * Real.pi * ((b : ℝ) * τ + V b) / q - Real.pi * τ * N / q) := by
        apply Finset.sum_le_sum
        intro b hb
        have hbN : (b : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
        apply hfun_le_cos N hN b _ (Nat.cast_nonneg b) hbN
        have hψ : 2 * Real.pi * ((b : ℝ) * τ + V b) / q - Real.pi * τ * N / q =
            (2 * Real.pi / q) * (τ * ((b : ℝ) - N / 2)) + 2 * Real.pi * V b / q := by
          ring
        have hA : |(2 * Real.pi / q) * (τ * ((b : ℝ) - N / 2))| ≤
            Real.pi * |(b : ℝ) - N / 2| / N := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / q), abs_mul]
          calc 2 * Real.pi / q * (|τ| * |(b : ℝ) - N / 2|)
              ≤ 2 * Real.pi / q * (1 / 2 * |(b : ℝ) - N / 2|) := by gcongr
            _ = Real.pi * |(b : ℝ) - N / 2| / q := by ring
            _ ≤ Real.pi * |(b : ℝ) - N / 2| / N :=
                div_le_div_of_nonneg_left (by positivity) hN' hNq
        have hB : |2 * Real.pi * V b / q| ≤ Real.pi / 6 := by
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hq,
            div_le_iff₀ hq]
          have := mul_le_mul_of_nonneg_left (hV b) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          linarith
        rw [hψ]
        calc _ ≤ |(2 * Real.pi / q) * (τ * ((b : ℝ) - N / 2))| + |2 * Real.pi * V b / q| :=
              abs_add_le _ _
          _ ≤ _ := by linarith
    _ = (cexp (((-(Real.pi * τ * N / q)) : ℝ) * I) *
          ∑ b ∈ range (N + 1), ephase q ((b : ℝ) * τ) * ephase q (V b)).re := by
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hterm, Complex.exp_ofReal_mul_I_re]
    _ ≤ ‖cexp (((-(Real.pi * τ * N / q)) : ℝ) * I) *
          ∑ b ∈ range (N + 1), ephase q ((b : ℝ) * τ) * ephase q (V b)‖ := Complex.re_le_norm _
    _ = _ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `|V_b| ≤ |{c(p−1)}_q|`, since `br/(p−1) − ⌊(br + j)/(p−1)⌋` lies in `(−1, 1)` for `j < p − 1`. -/
lemma abs_vVal_le {p g x r m k : ℕ} (h : Setting p g x r m k) (c b j : ℕ) (hj : j < p - 1) :
    |vVal p (2 ^ m) r c b j| ≤ |braceq ((2 ^ m : ℕ) : ℝ) ((c : ℝ) * ((p : ℝ) - 1))| := by
  rw [vVal, abs_mul]
  have hpos := setting_pm1_pos h
  have hfl1 := Int.floor_le (((b * r + j : ℕ) : ℝ) / ((p : ℝ) - 1))
  have hfl2 := Int.lt_floor_add_one (((b * r + j : ℕ) : ℝ) / ((p : ℝ) - 1))
  have hsplit : ((b * r + j : ℕ) : ℝ) / ((p : ℝ) - 1) =
      (b : ℝ) * r / ((p : ℝ) - 1) + (j : ℝ) / ((p : ℝ) - 1) := by
    push_cast
    ring
  have hj0 : 0 ≤ (j : ℝ) / ((p : ℝ) - 1) := by positivity
  have hj1 : (j : ℝ) / ((p : ℝ) - 1) < 1 := by
    rw [div_lt_one hpos, setting_pm1 h]
    exact_mod_cast hj
  have hfrac : |(b : ℝ) * r / ((p : ℝ) - 1) - ⌊((b * r + j : ℕ) : ℝ) / ((p : ℝ) - 1)⌋| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ 1 * |braceq ((2 ^ m : ℕ) : ℝ) ((c : ℝ) * ((p : ℝ) - 1))| :=
        mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
    _ = _ := one_mul _

theorem goodProb : GoodProb := by
  refine ⟨400, ?_⟩
  intro p g x r m k h hp400 c d j hc hd hj hgood
  have hp3 := setting_three h
  obtain ⟨N, hpN⟩ : ∃ N : ℕ, p - 1 = N + 1 := ⟨p - 2, by omega⟩
  have hN0 : 0 < N := by omega
  have hN398 : (398 : ℝ) ≤ N := by exact_mod_cast (show 398 ≤ N by omega)
  have hNq : (N : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
    have h1 := setting_p_lt_q h
    have h2 : (N : ℝ) + 1 = ((p - 1 : ℕ) : ℝ) := by rw [hpN]; push_cast; ring
    have h3 := setting_pm1 h
    linarith
  rw [eq64 p g x r m k h c d j hc hd hj, eq67 p g x r m k h c d j hc hd hj]
  have hSeq : ∑ b ∈ range (p - 1), ephase (2 ^ m) ((b : ℝ) * tVal p (2 ^ m) r c d) *
      ephase (2 ^ m) (vVal p (2 ^ m) r c b j) =
      ∑ b ∈ range (N + 1),
        ephase (2 ^ m) ((b : ℝ) * braceq ((2 ^ m : ℕ) : ℝ) (tVal p (2 ^ m) r c d)) *
          ephase (2 ^ m) (vVal p (2 ^ m) r c b j) := by
    rw [hpN]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have e := eq_braceq_add ((2 ^ m : ℕ) : ℝ) (tVal p (2 ^ m) r c d)
    rw [← ephase_add_int (2 ^ m) (by positivity)
      ((b : ℝ) * braceq ((2 ^ m : ℕ) : ℝ) (tVal p (2 ^ m) r c d))
      ((b : ℤ) * ⌈tVal p (2 ^ m) r c d / ((2 ^ m : ℕ) : ℝ) - 1 / 2⌉)]
    congr 1
    push_cast at e ⊢
    linear_combination (b : ℝ) * e
  have hV : ∀ b : ℕ, |vVal p (2 ^ m) r c b j| ≤ ((2 ^ m : ℕ) : ℝ) / 12 :=
    fun b => (abs_vVal_le h c b j hj).trans hgood.2
  have hS : ((N : ℝ) + 1) ^ 2 / 20 ≤
      ‖∑ b ∈ range (N + 1),
        ephase (2 ^ m) ((b : ℝ) * braceq ((2 ^ m : ℕ) : ℝ) (tVal p (2 ^ m) r c d)) *
          ephase (2 ^ m) (vVal p (2 ^ m) r c b j)‖ ^ 2 := by
    have h1 := norm_sum_ge N hN0 (2 ^ m) hNq _ hgood.1 (fun b => vVal p (2 ^ m) r c b j) hV
    have h2 := sum_hfun_ge N hN0
    obtain ⟨h3, h4⟩ := final_ineq N hN398 _ const_gt
    exact h3.trans (pow_le_pow_left₀ h4 (h2.trans h1) 2)
  have hX : 0 < ((p - 1 : ℕ) : ℝ) * 2 ^ m := by
    have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
    positivity
  rw [norm_mul, norm_mul, norm_ephase, one_mul, mul_pow, norm_inv, inv_pow, hSeq,
    Complex.norm_of_nonneg hX.le]
  have hpm1N : ((p - 1 : ℕ) : ℝ) = N + 1 := by rw [hpN]; push_cast; ring
  rw [hpm1N]
  have hq2 : (0 : ℝ) < 2 ^ m := by positivity
  calc 1 / (20 * ((2 : ℝ) ^ m) ^ 2)
      = ((((N : ℝ) + 1) * 2 ^ m) ^ 2)⁻¹ * (((N : ℝ) + 1) ^ 2 / 20) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)

end

end QCertBench.DLOG
