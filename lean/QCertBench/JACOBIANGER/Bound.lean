import QCertBench.JACOBIANGER.Expansion

/-!
# JACOBIANGER: the bound `|J_m(t)| ≤ |t/2|^m / m!`

`eq55 : Eq55` (GSLW (55), LC p. 4, [AS74, 9.1.62]). GSLW cite it without proof; it is proved
here (AGENTS.md rule 4) by induction on `m`:
* `abs_J_zero_le_one`: `|J₀(t)| ≤ 1`, from Bessel's integral `π J₀(t) = ∫_0^π cos(t cos θ) dθ`
  (`pi_mul_J_zero`), obtained by integrating the Jacobi–Anger expansion term by term;
* `integral_pow_mul_J`: `t^{m+1} J_{m+1}(t) = ∫_0^t s^{m+1} J_m(s) ds`, by integrating the
  series term by term; with the bound for `J_m` it gives the bound for `J_{m+1}` when `t > 0`;
* `J_neg`: `J_m(−t) = (−1)^m J_m(t)`, for `t < 0`.

Also `abs_J_le_crude` and `summable_abs_J_comp`, the absolute convergence the term-by-term
integration needs before (55) is known.
-/

namespace QCertBench.JACOBIANGER
open scoped Nat
open Real MeasureTheory

/-- One term of the series of `J_n(t)` is at most `(|t|/2)^n/n! · ((t/2)²)^k/k!`. -/
theorem abs_J_term_le (n k : ℕ) (t : ℝ) :
    |(-1) ^ k * (t / 2) ^ (n + 2 * k) / ((k ! : ℝ) * ((n + k) ! : ℝ))| ≤
      (|t| / 2) ^ n / n ! * (((t / 2) ^ 2) ^ k / k !) := by
  have hf : (n ! : ℝ) ≤ (n + k) ! := by exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
  have hn : (0 : ℝ) < n ! := by positivity
  have hk : (0 : ℝ) < k ! := by positivity
  have habs : |(-1) ^ k * (t / 2) ^ (n + 2 * k) / ((k ! : ℝ) * ((n + k) ! : ℝ))| =
      (|t| / 2) ^ n * ((t / 2) ^ 2) ^ k / ((k ! : ℝ) * ((n + k) ! : ℝ)) := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < k ! * (n + k) !), pow_add, pow_mul, abs_div,
      abs_two, show (|t| / 2) ^ 2 = (t / 2) ^ 2 by rw [div_pow, div_pow, sq_abs]]
  rw [habs]
  calc (|t| / 2) ^ n * ((t / 2) ^ 2) ^ k / ((k ! : ℝ) * ((n + k) ! : ℝ))
      ≤ (|t| / 2) ^ n * ((t / 2) ^ 2) ^ k / ((k ! : ℝ) * (n ! : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hf hk.le)
    _ = (|t| / 2) ^ n / n ! * (((t / 2) ^ 2) ^ k / k !) := by ring

/-- A crude bound from the series: `|J_n(t)| ≤ (|t|/2)^n/n! · e^{(t/2)²}`. -/
theorem abs_J_le_crude (n : ℕ) (t : ℝ) :
    |J n t| ≤ (|t| / 2) ^ n / n ! * exp ((t / 2) ^ 2) := by
  have hb : HasSum (fun k : ℕ => (|t| / 2) ^ n / n ! * (((t / 2) ^ 2) ^ k / k !))
      ((|t| / 2) ^ n / n ! * exp ((t / 2) ^ 2)) := by
    have := (NormedSpace.expSeries_div_hasSum_exp ((t / 2) ^ 2)).mul_left ((|t| / 2) ^ n / n !)
    rwa [← Real.exp_eq_exp_ℝ] at this
  exact (J_hasSum n t).norm_le_of_bounded hb fun k => abs_J_term_le n k t

/-- `∑_k |J_{g k}(t)|` converges for every injective `g`. -/
theorem summable_abs_J_comp (t : ℝ) {g : ℕ → ℕ} (hg : Function.Injective g) :
    Summable (fun k => |J (g k) t|) := by
  have hs : Summable (fun k => (|t| / 2) ^ (g k) / (g k) ! * exp ((t / 2) ^ 2)) :=
    ((Real.summable_pow_div_factorial (|t| / 2)).comp_injective hg).mul_right _
  exact hs.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => abs_J_le_crude _ _)

/-- Parity: `J_n(−t) = (−1)^n J_n(t)`. -/
theorem J_neg (n : ℕ) (t : ℝ) : J n (-t) = (-1) ^ n * J n t := by
  refine (J_hasSum n (-t)).unique ?_
  convert (J_hasSum n t).mul_left ((-1) ^ n) using 1
  funext k
  rw [neg_div, neg_pow (t / 2), pow_add (-1 : ℝ) n (2 * k), pow_mul, neg_one_sq, one_pow, mul_one]
  ring

theorem J_succ_zero (n : ℕ) : J (n + 1) 0 = 0 := by
  unfold J
  rw [Complex.ofReal_zero, Complex.besselJ_zero]
  have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp [this]

/-- Bessel's integral for `J₀`: `π J₀(t) = ∫_0^π cos(t cos θ) dθ`, by integrating the
Jacobi–Anger expansion term by term. -/
theorem pi_mul_J_zero (t : ℝ) : π * J 0 t = ∫ θ in (0 : ℝ)..π, cos (t * cos θ) := by
  have hser : ∀ θ : ℝ, HasSum (fun k : ℕ => 2 * (-1) ^ (k + 1) * J (2 * (k + 1)) t *
      cos (((2 * (k + 1) : ℕ) : ℝ) * θ)) (cos (t * cos θ) - J 0 t) := fun θ => by
    have := (jacobiAnger t (cos θ) ⟨neg_one_le_cos θ, cos_le_one θ⟩).1
    convert this using 2 with k
    rw [Polynomial.Chebyshev.T_real_cos]; push_cast; ring_nf
  have hinj : Function.Injective (fun k : ℕ => 2 * (k + 1)) := fun i j h => by
    simp only at h; omega
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := π)
    (F := fun k θ => 2 * (-1) ^ (k + 1) * J (2 * (k + 1)) t * cos (((2 * (k + 1) : ℕ) : ℝ) * θ))
    (f := fun θ => cos (t * cos θ) - J 0 t) (fun k _ => 2 * |J (2 * (k + 1)) t|)
    (fun k => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun θ _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        abs_two, mul_one]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
    (Filter.Eventually.of_forall fun θ _ => (summable_abs_J_comp t hinj).mul_left 2)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => hser θ)
  have hzero : ∀ k : ℕ, ∫ θ in (0 : ℝ)..π,
      2 * (-1) ^ (k + 1) * J (2 * (k + 1)) t * cos (((2 * (k + 1) : ℕ) : ℝ) * θ) = 0 := by
    intro k
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun θ => cos θ) (by positivity), integral_cos,
      mul_zero, sin_zero, sub_zero, sin_nat_mul_pi]
    simp
  simp only [hzero] at hint
  have h0 := hint.unique hasSum_zero
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun θ : ℝ => cos (t * cos θ)).intervalIntegrable 0 π)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h0
  linarith

theorem abs_J_zero_le_one (t : ℝ) : |J 0 t| ≤ 1 := by
  have h := pi_mul_J_zero t
  have hb : ‖∫ θ in (0 : ℝ)..π, cos (t * cos θ)‖ ≤ 1 * |π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
      rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  rw [← h, Real.norm_eq_abs, abs_mul, abs_of_pos pi_pos, sub_zero, abs_of_pos pi_pos] at hb
  nlinarith [pi_pos]

/-- `t^{m+1} J_{m+1}(t) = ∫_0^t s^{m+1} J_m(s) ds`, by integrating the series term by term. -/
theorem integral_pow_mul_J (m : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, s ^ (m + 1) * J m s = t ^ (m + 1) * J (m + 1) t := by
  set c : ℕ → ℝ := fun k => (-1) ^ k / (2 ^ (m + 2 * k) * ((k ! : ℝ) * ((m + k) ! : ℝ))) with hc
  have hF : ∀ k : ℕ, (fun s : ℝ => s ^ (m + 1) *
      ((-1) ^ k * (s / 2) ^ (m + 2 * k) / ((k ! : ℝ) * ((m + k) ! : ℝ)))) =
      fun s => c k * s ^ (2 * m + 2 * k + 1) := by
    intro k; funext s; rw [hc, div_pow]; field_simp; ring
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := t)
    (F := fun k s => s ^ (m + 1) * ((-1) ^ k * (s / 2) ^ (m + 2 * k) / ((k ! : ℝ) * ((m + k) ! : ℝ))))
    (f := fun s => s ^ (m + 1) * J m s)
    (fun k _ => |t| ^ (m + 1) * ((|t| / 2) ^ m / m ! * (((t / 2) ^ 2) ^ k / k !)))
    (fun k => by rw [hF k]; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun s hs => by
      have hst : |s| ≤ |t| := by
        rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_pos h1, abs_of_pos (h1.trans_le h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_neg (h1.trans_le h2)]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hst _)
        ((abs_J_term_le m k s).trans ?_) (abs_nonneg _) (by positivity)
      have h2 : (s / 2) ^ 2 ≤ (t / 2) ^ 2 := by
        rw [div_pow, div_pow, ← sq_abs s, ← sq_abs t]
        gcongr
      gcongr)
    (Filter.Eventually.of_forall fun _ _ =>
      ((NormedSpace.expSeries_div_hasSum_exp ((t / 2) ^ 2)).summable.mul_left
        ((|t| / 2) ^ m / m !)).mul_left _)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s _ => (J_hasSum m s).mul_left (s ^ (m + 1)))
  simp only [hF, intervalIntegral.integral_const_mul, integral_pow, zero_pow
    (Nat.succ_ne_zero _), sub_zero] at hint
  refine hint.unique ?_
  convert (J_hasSum (m + 1) t).mul_left (t ^ (m + 1)) using 1
  funext k
  simp only [hc]
  rw [show m + 1 + k = (m + k) + 1 by ring, Nat.factorial_succ, div_pow,
    show (2 : ℝ) ^ (m + 1 + 2 * k) = 2 * 2 ^ (m + 2 * k) by ring,
    show t ^ (2 * m + 2 * k + 1 + 1) = t ^ (m + 1) * t ^ (m + 1 + 2 * k) by ring]
  generalize (2 : ℝ) ^ (m + 2 * k) = P
  generalize t ^ (m + 1) = T1
  generalize t ^ (m + 1 + 2 * k) = T2
  push_cast
  field_simp
  ring

theorem eq55 : Eq55 := by
  intro m
  induction m with
  | zero => intro t; simpa using abs_J_zero_le_one t
  | succ m ih =>
    have key : ∀ t : ℝ, 0 < t → |J (m + 1) t| ≤ |t / 2| ^ (m + 1) / (m + 1)! := by
      intro t ht
      have hI := integral_pow_mul_J m t
      have hle : ‖∫ s in (0 : ℝ)..t, s ^ (m + 1) * J m s‖ ≤
          ∫ s in (0 : ℝ)..t, s ^ (m + 1) * ((s / 2) ^ m / m !) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.le
          (Filter.Eventually.of_forall fun s hs => ?_)
          ((by fun_prop : Continuous fun s : ℝ => s ^ (m + 1) * ((s / 2) ^ m / m !)).intervalIntegrable
            0 t)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hs.1 _)]
        have := ih s
        rw [abs_of_pos (by linarith [hs.1] : 0 < s / 2)] at this
        exact mul_le_mul_of_nonneg_left this (pow_pos hs.1 _).le
      have hcomp : ∫ s in (0 : ℝ)..t, s ^ (m + 1) * ((s / 2) ^ m / m !) =
          t ^ (2 * m + 2) / ((2 * m + 2) * (2 ^ m * m !)) := by
        have : (fun s : ℝ => s ^ (m + 1) * ((s / 2) ^ m / m !)) =
            fun s : ℝ => (1 / (2 ^ m * (m ! : ℝ))) * s ^ (2 * m + 1) := by
          funext s; rw [div_pow]; field_simp; ring
        rw [this, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
          sub_zero]
        push_cast; field_simp; ring
      rw [hI, hcomp, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht _)] at hle
      have htp : 0 < t ^ (m + 1) := pow_pos ht _
      have h2 : t ^ (2 * m + 2) = t ^ (m + 1) * t ^ (m + 1) := by ring
      rw [h2] at hle
      have h3 : |J (m + 1) t| ≤ t ^ (m + 1) / ((2 * m + 2) * (2 ^ m * m !)) := by
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ (by positivity)] at hle
        nlinarith
      have heq : |t / 2| ^ (m + 1) / ((m + 1)! : ℝ) = t ^ (m + 1) / ((2 * m + 2) * (2 ^ m * m !)) := by
        rw [abs_of_pos (by linarith : 0 < t / 2), div_pow, Nat.factorial_succ, pow_succ (2 : ℝ) m]
        push_cast; field_simp
      rw [heq]; exact h3
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have := key (-t) (neg_pos.mpr ht)
      rwa [J_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, neg_div, abs_neg] at this
    · rw [J_succ_zero]; simp
    · exact key t ht

end QCertBench.JACOBIANGER
