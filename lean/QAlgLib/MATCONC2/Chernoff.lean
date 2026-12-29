import Mathlib.Probability.Distributions.Binomial
import QAlgLib.MATCONC2.Scalar
import QAlgLib.MATCONC2.StatementB2

/-!
# MATCONC2: the scalar Chernoff step (`Liu26` p. 16)

`Liu26` (arXiv:2610.18589v1) p. 16 says only that the scalar Chernoff bound gives: a Binomial(`D`, `1/s`)
variable is at most `m₀ = D/s + √(2Dℓ/s) + ℓ` except with probability `e^{−ℓ}`. It cites nothing.
The proof here is that of `Tro12` (arXiv:1004.4389v7) Theorem 6.1(ii) at dimension `d = 1`, the theorem
the paper cites for the inequality just before (reading choice R5 in `ITEM.md`):

* Lemma 6.7 for one centered Bernoulli summand `ξ − q` (`q = 1/s`, `R = 1`): by `exp_le_quad` at the two
  values `−q` and `1 − q`, `E e^{θ(ξ − q)} ≤ 1 + g·q(1 − q) ≤ e^{gq}` with `g = bernG θ 1`
  (`one_sub_add_mul_exp_le`).
* The moment generating function of the sum: for the law `Bin(D, q)` it is computed from the law,
  `E e^{θX} = (1 − q + qe^θ)^D` (binomial theorem, `integral_exp_binomial`), in place of Lemma 3.4.
* Markov's inequality (Proposition 3.1 at `d = 1`), and the choice `θ = log(1 + t/μ)` with `μ = D/s`,
  which gives `exp(−t²/(2(μ + t/3)))` (`bennett_exponent_le`). For `t = √(2μℓ) + ℓ`,
  `t² − 2ℓ(μ + t/3) = (4/3)ℓ√(2μℓ) + ℓ²/3 ≥ 0`, so the bound is at most `e^{−ℓ}`.
-/

namespace QAlgLib.MATCONC2

open MeasureTheory ProbabilityTheory Real Finset

noncomputable section

universe u₁

/-- Every real function on `ℕ` is integrable for `Bin(D, p)`, a finite sum of point masses. -/
lemma integrable_binomial (D : ℕ) (p : unitInterval) (f : ℕ → ℝ) : Integrable f (binomial D p) := by
  rw [binomial_eq_sum_dirac]
  exact integrable_finsetSum_measure.2 fun k _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- The moment generating function of `Bin(D, p)`: `E e^{θX} = (1 − p + pe^θ)^D`. -/
lemma integral_exp_binomial (D : ℕ) (p : unitInterval) (θ : ℝ) :
    ∫ k, exp (θ * k) ∂(binomial D p) = (1 - (p : ℝ) + p * exp θ) ^ D := by
  rw [binomial_eq_sum_dirac, integral_finsetSum_measure fun k _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [show (1 - (p : ℝ) + p * exp θ) = p * exp θ + (1 - p) by ring, add_pow,
    ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.toReal_ofReal binomial_nonneg, mul_pow, mul_comm θ, Real.exp_nat_mul]
  ring

/-- **`Tro12` Lemma 6.7 at `d = 1`** for a centered Bernoulli(`q`) summand, with the factor `e^{θq}`
put back: `1 − q + qe^θ ≤ exp(θq + bernG θ 1 · q)` for `θ ≥ 0`. -/
lemma one_sub_add_mul_exp_le {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ : 0 ≤ θ) :
    1 - q + q * exp θ ≤ exp (θ * q + bernG θ 1 * q) := by
  have h1 := exp_le_quad hθ one_pos (show -q ≤ 1 by linarith)
  have h2 := exp_le_quad hθ one_pos (show 1 - q ≤ 1 by linarith)
  have hg := bernG_nonneg θ 1
  have key : (1 - q) * exp (θ * -q) + q * exp (θ * (1 - q)) ≤ 1 + bernG θ 1 * (q * (1 - q)) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - q),
      mul_le_mul_of_nonneg_left h2 hq0]
  have h1' : exp (θ * q) * exp (θ * -q) = 1 := by rw [← exp_add]; simp
  have h2' : exp (θ * q) * exp (θ * (1 - q)) = exp θ := by rw [← exp_add]; ring_nf
  have e : 1 - q + q * exp θ = exp (θ * q) * ((1 - q) * exp (θ * -q) + q * exp (θ * (1 - q))) := by
    linear_combination (-(1 - q)) * h1' + (-q) * h2'
  have h3 : 1 + bernG θ 1 * (q * (1 - q)) ≤ exp (bernG θ 1 * q) := by
    have := add_one_le_exp (bernG θ 1 * (q * (1 - q)))
    have h4 : bernG θ 1 * (q * (1 - q)) ≤ bernG θ 1 * q :=
      mul_le_mul_of_nonneg_left (by nlinarith) hg
    have h5 := exp_le_exp.2 h4
    linarith
  rw [e, exp_add]
  exact mul_le_mul_of_nonneg_left (key.trans h3) (exp_pos _).le

/-- **The scalar Chernoff step** (`Liu26` p. 16): `Pr(X > D/s + √(2Dℓ/s) + ℓ) ≤ e^{−ℓ}` for
`X ∼ Bin(D, 1/s)`. -/
theorem binomialChernoff : BinomialChernoff.{u₁} := by
  intro Ω _ P _ D s hs p hp X hX ℓ hℓ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set m₀ : ℝ := (D : ℝ) / s + √(2 * D * ℓ / s) + ℓ with hm₀
  have hlaw := hX.measureReal_eq (p := fun k : ℕ => m₀ < (k : ℝ)) MeasurableSet.of_discrete
  rw [hlaw]
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    have h0 : 0 ≤ m₀ := by positivity
    have hz : (binomial 0 p).real {k : ℕ | m₀ < (k : ℝ)} = 0 := by
      rw [binomial_zero, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp [not_lt.2 h0]
    rw [hz]
    positivity
  · set μ₀ : ℝ := (D : ℝ) / s with hμ₀
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    have hμpos : 0 < μ₀ := by positivity
    set t : ℝ := √(2 * μ₀ * ℓ) + ℓ with ht
    have ht0 : 0 ≤ t := by positivity
    have hmt : m₀ = μ₀ + t := by
      rw [hm₀, ht, show 2 * (D : ℝ) * ℓ / s = 2 * μ₀ * ℓ by rw [hμ₀]; ring]
      ring
    set θ : ℝ := log (1 + 1 * t / μ₀) / 1 with hθdef
    have hθ : 0 ≤ θ := by
      have : 0 ≤ 1 * t / μ₀ := by positivity
      rw [hθdef, div_one]
      exact log_nonneg (by linarith)
    -- Markov's inequality for `e^{θX}` (`Tro12` Proposition 3.1 at `d = 1`)
    have hint := integrable_binomial D p (fun k => exp (θ * k))
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun k : ℕ => (exp_pos (θ * k)).le)
      hint (exp (θ * m₀))
    have hsub : {k : ℕ | m₀ < (k : ℝ)} ⊆ {k : ℕ | exp (θ * m₀) ≤ exp (θ * k)} := fun k hk =>
      exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hk) hθ)
    have hle := measureReal_mono (μ := binomial D p) hsub (measure_ne_top _ _)
    rw [integral_exp_binomial] at hmk
    -- the moment generating function
    have hq0 : (0 : ℝ) ≤ p := p.2.1
    have hq1 : (p : ℝ) ≤ 1 := p.2.2
    have hb := one_sub_add_mul_exp_le hq0 hq1 hθ
    have hpow : (1 - (p : ℝ) + p * exp θ) ^ D ≤ exp (θ * p + bernG θ 1 * p) ^ D :=
      pow_le_pow_left₀ (by nlinarith [exp_pos θ]) hb D
    rw [← exp_nat_mul] at hpow
    have hDp : (D : ℝ) * (p : ℝ) = μ₀ := by
      rw [hp, hμ₀]
      field_simp
    have hpos := exp_pos (θ * m₀)
    have h1 : (binomial D p).real {k : ℕ | m₀ < (k : ℝ)} ≤
        exp (D * (θ * p + bernG θ 1 * p)) / exp (θ * m₀) := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact (mul_le_mul_of_nonneg_left hle hpos.le).trans (hmk.trans hpow)
    rw [← exp_sub] at h1
    have hmain : (binomial D p).real {k : ℕ | m₀ < (k : ℝ)} ≤ exp (-(θ * t) + bernG θ 1 * μ₀) := by
      convert h1 using 2
      rw [hmt, ← hDp]
      ring
    -- the choice of `θ` (`Tro12`, proof of Theorem 6.1) and `t² ≥ 2ℓ(μ + t/3)`
    have hb2 := bennett_exponent_le one_pos hμpos ht0
    have hfin : ℓ ≤ t ^ 2 / (2 * (μ₀ + 1 * t / 3)) := by
      rw [le_div_iff₀ (by positivity)]
      have hr := Real.sq_sqrt (show 0 ≤ 2 * μ₀ * ℓ by positivity)
      have hr0 := Real.sqrt_nonneg (2 * μ₀ * ℓ)
      rw [ht]
      nlinarith [mul_nonneg hr0 hℓ]
    calc _ ≤ exp (-(θ * t) + bernG θ 1 * μ₀) := hmain
      _ ≤ exp (-(t ^ 2 / (2 * (μ₀ + 1 * t / 3)))) := exp_le_exp.2 hb2
      _ ≤ exp (-ℓ) := exp_le_exp.2 (by linarith)

end

end QAlgLib.MATCONC2
