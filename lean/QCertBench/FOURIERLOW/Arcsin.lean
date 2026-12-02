import QCertBench.FOURIERLOW.Statement

/-!
# FOURIERLOW: the coefficients `b^{(k)}`

`AGGW17` p. 48: `b^{(k)}` are the power-series coefficients of `(arcsin(y)/(π/2))^k`, with
`b^{(1)}_{2ℓ} = 0`, `b^{(1)}_{2ℓ+1} = C(2ℓ,ℓ) 2^{−2ℓ}/(2ℓ+1) · 2/π`, and `b^{(k+1)}` the convolution of
`b^{(k)}` with `b^{(1)}`; all are nonnegative, with `‖b^{(k)}‖₁ = 1`.

The source takes the Taylor series of `arcsin` as known. It is proved here (hard rule 4): from Mathlib's
binomial series of `(1 − z)^{−1/2}`, integrated term by term. The sum `‖b^{(k)}‖₁` is bounded by `1` from
below `y = 1`, which is all the proof needs (`bPow_sum_le`); the source's `= 1` is not needed.
-/

namespace QCertBench.FOURIERLOW

open Finset Real Filter Topology

noncomputable section

/-- `C(2n, n) / 4^n`, the coefficient of `(1 − z)^{−1/2}`. -/
def w (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

theorem w_nonneg (n : ℕ) : 0 ≤ w n := by
  unfold w
  positivity

theorem succ_mul_w (n : ℕ) : ((n : ℝ) + 1) * w (n + 1) = w n * (1 / 2 + n) := by
  have h := Nat.succ_mul_centralBinom_succ n
  have h' : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1) * Nat.centralBinom n := by
    exact_mod_cast h
  unfold w
  rw [pow_succ]
  calc ((n : ℝ) + 1) * ((Nat.centralBinom (n + 1) : ℝ) / (4 ^ n * 4))
      = (((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ)) / (4 ^ n * 4) := by ring
    _ = (2 * (2 * n + 1) * Nat.centralBinom n) / (4 ^ n * 4) := by rw [h']
    _ = (Nat.centralBinom n : ℝ) / 4 ^ n * (1 / 2 + n) := by
      field_simp
      ring

theorem factorial_mul_w (n : ℕ) :
    (n.factorial : ℝ) * w n = (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
  induction n with
  | zero => simp [w]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ← ih, Nat.factorial_succ]
    push_cast
    have := succ_mul_w n
    linear_combination (n.factorial : ℝ) * this

theorem choose_half (n : ℕ) : Ring.choose ((1 / 2 : ℝ) + n - 1) n = w n := by
  rw [← Ring.multichoose_eq]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul, ← factorial_mul_w] at h
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) h

/-- The binomial series of `(1 − z)^{−1/2}`. -/
theorem hasSum_w {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n => w n * z ^ n) (1 / (1 - z) ^ (1 / 2 : ℝ)) := by
  have h := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)
  have hz' : z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.eball, Set.mem_ofPred_eq, edist_zero_right, enorm_eq_nnnorm]
    have : ‖z‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe]
      simpa using hz
    exact_mod_cast this
  have := h.hasSum hz'
  have hc : ∀ n : ℕ, Ring.choose ((2 : ℝ)⁻¹ + n - 1) n = w n := by
    simpa using choose_half
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, hc, smul_eq_mul, mul_comm] using this

/-- The `n`th term of the Taylor series of `arcsin`. -/
def arcTerm (n : ℕ) (y : ℝ) : ℝ := w n * y ^ (2 * n + 1) / (2 * n + 1)

/-- **The Taylor series of `arcsin`** on `(−1, 1)`. -/
theorem hasSum_arcsin {y : ℝ} (hy : |y| < 1) : HasSum (fun n => arcTerm n y) (arcsin y) := by
  set r : ℝ := (|y| + 1) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hyr : |y| < r := by rw [hr]; linarith
  have hsq : ∀ z : ℝ, |z| < 1 → |z ^ 2| < 1 := by
    intro z hz
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg z) hz (by norm_num)
  have hu : Summable fun n => w n * (r ^ 2) ^ n :=
    (hasSum_w (hsq r (by rw [abs_of_pos hr0]; exact hr1))).summable
  have hmem : ∀ z ∈ Set.Ioo (-r) r, |z| < 1 := fun z hz => by
    have := abs_lt.mpr ⟨hz.1, hz.2⟩
    linarith
  have hderiv : ∀ z ∈ Set.Ioo (-r) r,
      HasDerivAt (fun x => ∑' n, arcTerm n x) (∑' n, w n * z ^ (2 * n)) z := by
    intro z hz
    refine hasDerivAt_tsum_of_isPreconnected (u := fun n => w n * (r ^ 2) ^ n)
      (g := arcTerm) (g' := fun n x => w n * x ^ (2 * n)) (y₀ := 0)
      hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ ⟨by linarith, hr0⟩ ?_ hz
    · intro n x _
      have h := ((hasDerivAt_pow (2 * n + 1) x).const_mul (w n)).div_const ((2 : ℝ) * n + 1)
      have hne : (2 : ℝ) * n + 1 ≠ 0 := by positivity
      have e : w n * (((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n + 1 - 1)) / ((2 : ℝ) * n + 1)
          = w n * x ^ (2 * n) := by
        rw [Nat.add_sub_cancel]
        push_cast
        field_simp
      rw [e] at h
      exact h
    · intro n x hx
      rw [norm_mul, Real.norm_of_nonneg (w_nonneg n), norm_pow, Real.norm_eq_abs, pow_mul]
      refine mul_le_mul_of_nonneg_left ?_ (w_nonneg n)
      refine pow_le_pow_left₀ (by positivity) ?_ n
      have : |x| ≤ r := (abs_lt.mpr ⟨hx.1, hx.2⟩).le
      exact pow_le_pow_left₀ (abs_nonneg x) this 2
    · simp [arcTerm]
  have hval : ∀ z ∈ Set.Ioo (-r) r, ∑' n, w n * z ^ (2 * n) = 1 / √(1 - z ^ 2) := by
    intro z hz
    have h := (hasSum_w (hsq z (hmem z hz))).tsum_eq
    rw [Real.sqrt_eq_rpow, ← h]
    simp only [pow_mul]
  have harc : ∀ z ∈ Set.Ioo (-r) r, HasDerivAt arcsin (1 / √(1 - z ^ 2)) z := by
    intro z hz
    have := abs_lt.mp (hmem z hz)
    exact Real.hasDerivAt_arcsin (by linarith [this.1]) (by linarith [this.2])
  have hdiff : ∀ z ∈ Set.Ioo (-r) r,
      HasDerivAt (fun x => (∑' n, arcTerm n x) - arcsin x) 0 z := by
    intro z hz
    have := (hderiv z hz).sub (harc z hz)
    rwa [hval z hz, sub_self] at this
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (𝕜 := ℝ) (s := Set.Ioo (-r) r)
    (f := fun x => (∑' n, arcTerm n x) - arcsin x) isPreconnected_Ioo
    (fun z hz => (hdiff z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hdiff z hz).deriv) (x := y) (y := 0)
    ⟨by linarith [(abs_lt.mp hyr).1], (abs_lt.mp hyr).2⟩ ⟨by linarith, hr0⟩
  have h0 : ∑' n, arcTerm n 0 = 0 := by simp [arcTerm]
  simp only [h0, Real.arcsin_zero, sub_zero] at hconst
  have hs : Summable fun n => arcTerm n y := by
    have hb : Summable fun n => |y| * (w n * (y ^ 2) ^ n) :=
      ((hasSum_w (hsq y hy)).summable).mul_left _
    refine Summable.of_norm_bounded hb fun n => ?_
    unfold arcTerm
    rw [norm_div, norm_mul, Real.norm_of_nonneg (w_nonneg n), norm_pow, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
    have hone : (1 : ℝ) ≤ 2 * n + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine (div_le_self (by have := w_nonneg n; positivity) hone).trans (le_of_eq ?_)
    rw [pow_succ, pow_mul, sq_abs]
    ring
  have : arcsin y = ∑' n, arcTerm n y := by linarith
  rw [this]
  exact hs.hasSum

/-- `b^{(1)}`: `b^{(1)}_{2ℓ} = 0` and `b^{(1)}_{2ℓ+1} = C(2ℓ,ℓ) 2^{−2ℓ}/(2ℓ+1) · 2/π`. -/
def b1 (n : ℕ) : ℝ :=
  if n % 2 = 1 then 2 / π * (w (n / 2) / (2 * ((n / 2 : ℕ) : ℝ) + 1)) else 0

theorem b1_nonneg (n : ℕ) : 0 ≤ b1 n := by
  unfold b1
  split_ifs
  · have := w_nonneg (n / 2)
    have := Real.pi_pos
    positivity
  · exact le_rfl

/-- The power series of `arcsin(y)/(π/2)`. -/
theorem hasSum_b1 {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n => b1 n * y ^ n) (2 / π * arcsin y) := by
  have hinj : Function.Injective fun ℓ : ℕ => 2 * ℓ + 1 := fun a b h => by
    simp only at h
    omega
  rw [← hinj.hasSum_iff]
  · have := (hasSum_arcsin hy).mul_left (2 / π)
    convert this using 2 with ℓ
    have h1 : (2 * ℓ + 1) % 2 = 1 := by omega
    have h2 : (2 * ℓ + 1) / 2 = ℓ := by omega
    simp only [Function.comp, b1, h1, h2, ite_true, arcTerm]
    ring
  · intro n hn
    have : n % 2 ≠ 1 := fun h => hn ⟨n / 2, by simp only; omega⟩
    simp [b1, this]

/-- `b^{(k)}`, by the recursion of `AGGW17` p. 48. -/
def bPow : ℕ → ℕ → ℝ
  | 0, ℓ => if ℓ = 0 then 1 else 0
  | k + 1, ℓ => ∑ p ∈ antidiagonal ℓ, bPow k p.1 * b1 p.2

theorem bPow_nonneg (k ℓ : ℕ) : 0 ≤ bPow k ℓ := by
  induction k generalizing ℓ with
  | zero =>
    simp only [bPow]
    split_ifs <;> norm_num
  | succ k ih =>
    simp only [bPow]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (ih _) (b1_nonneg _)

/-- A power series with nonnegative coefficients converges absolutely wherever it converges at `|y|`. -/
theorem summable_norm_of {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {y : ℝ}
    (h : Summable fun n => b n * |y| ^ n) : Summable fun n => ‖b n * y ^ n‖ := by
  refine h.congr fun n => ?_
  rw [norm_mul, Real.norm_of_nonneg (hb n), norm_pow, Real.norm_eq_abs]

/-- `(arcsin(y)/(π/2))^k = ∑_ℓ b^{(k)}_ℓ y^ℓ` on `(−1, 1)`. -/
theorem hasSum_bPow (k : ℕ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun ℓ => bPow k ℓ * y ^ ℓ) ((2 / π * arcsin y) ^ k) := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero]
    convert hasSum_single (f := fun ℓ => bPow 0 ℓ * y ^ ℓ) 0 (fun ℓ hℓ => by simp [bPow, hℓ]) using 1
    simp [bPow]
  | succ k ih =>
    have hy' : |(|y|)| < 1 := by rwa [abs_abs]
    have hf : Summable fun ℓ => ‖bPow k ℓ * y ^ ℓ‖ :=
      summable_norm_of (bPow_nonneg k) (ih hy').summable
    have hg : Summable fun ℓ => ‖b1 ℓ * y ^ ℓ‖ :=
      summable_norm_of b1_nonneg (hasSum_b1 hy').summable
    have e := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
    have s := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm
    have hs := s.hasSum
    rw [← e, (ih hy).tsum_eq, (hasSum_b1 hy).tsum_eq, ← pow_succ] at hs
    convert hs using 2 with ℓ
    simp only [bPow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have : p.1 + p.2 = ℓ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← this, pow_add]
    ring

/-- `‖b^{(k)}‖₁ ≤ 1`: every partial sum is at most `(arcsin(1)/(π/2))^k = 1`, from below `y = 1`. -/
theorem bPow_sum_le (k N : ℕ) : ∑ ℓ ∈ range N, bPow k ℓ ≤ 1 := by
  have hc : Tendsto (fun y : ℝ => ∑ ℓ ∈ range N, bPow k ℓ * y ^ ℓ) (𝓝[<] 1)
      (𝓝 (∑ ℓ ∈ range N, bPow k ℓ * (1 : ℝ) ^ ℓ)) := by
    have : Continuous fun y : ℝ => ∑ ℓ ∈ range N, bPow k ℓ * y ^ ℓ := by fun_prop
    exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
  simp only [one_pow, mul_one] at hc
  refine le_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with y hy
  have hy' : |y| < 1 := by rw [abs_of_pos hy.1]; exact hy.2
  have hs := hasSum_bPow k hy'
  have hle : ∑ ℓ ∈ range N, bPow k ℓ * y ^ ℓ ≤ (2 / π * arcsin y) ^ k :=
    sum_le_hasSum _ (fun ℓ _ => mul_nonneg (bPow_nonneg k ℓ) (pow_nonneg hy.1.le ℓ)) hs
  refine hle.trans (pow_le_one₀ ?_ ?_)
  · have := Real.arcsin_nonneg.mpr hy.1.le
    have := Real.pi_pos
    positivity
  · have hu := Real.arcsin_le_pi_div_two y
    have hpi := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_one hpi]
    linarith

/-- The tail of the series at `|y| ≤ r`, from `‖b^{(k)}‖₁ ≤ 1`: the display of `AGGW17` p. 49. -/
theorem tail_le (k n : ℕ) {y r : ℝ} (hy : |y| ≤ r) (hr : r < 1) :
    |(2 / π * arcsin y) ^ k - ∑ ℓ ∈ range n, bPow k ℓ * y ^ ℓ| ≤ r ^ n := by
  have hr0 : 0 ≤ r := (abs_nonneg y).trans hy
  have hs := (hasSum_bPow k (lt_of_le_of_lt hy hr)).tendsto_sum_nat
  have hlim : Tendsto (fun N => |∑ ℓ ∈ range N, bPow k ℓ * y ^ ℓ - ∑ ℓ ∈ range n, bPow k ℓ * y ^ ℓ|)
      atTop (𝓝 |(2 / π * arcsin y) ^ k - ∑ ℓ ∈ range n, bPow k ℓ * y ^ ℓ|) :=
    (hs.sub_const _).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  rw [← Finset.sum_Ico_eq_sub _ hN]
  have hterm : ∀ ℓ ∈ Ico n N, |bPow k ℓ * y ^ ℓ| ≤ bPow k ℓ * r ^ n := by
    intro ℓ hℓ
    rw [abs_mul, abs_of_nonneg (bPow_nonneg k ℓ), abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (bPow_nonneg k ℓ)
    calc |y| ^ ℓ ≤ r ^ ℓ := pow_le_pow_left₀ (abs_nonneg y) hy ℓ
      _ ≤ r ^ n := pow_le_pow_of_le_one hr0 hr.le (Finset.mem_Ico.mp hℓ).1
  have hsum : ∑ ℓ ∈ Ico n N, bPow k ℓ ≤ 1 := by
    refine le_trans ?_ (bPow_sum_le k N)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ℓ _ _ => bPow_nonneg k ℓ
    intro ℓ hℓ
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hℓ).2
  calc |∑ ℓ ∈ Ico n N, bPow k ℓ * y ^ ℓ| ≤ ∑ ℓ ∈ Ico n N, |bPow k ℓ * y ^ ℓ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ℓ ∈ Ico n N, bPow k ℓ * r ^ n := Finset.sum_le_sum hterm
    _ = (∑ ℓ ∈ Ico n N, bPow k ℓ) * r ^ n := by rw [Finset.sum_mul]
    _ ≤ 1 * r ^ n := mul_le_mul_of_nonneg_right hsum (pow_nonneg hr0 n)
    _ = r ^ n := one_mul _

end

end QCertBench.FOURIERLOW
