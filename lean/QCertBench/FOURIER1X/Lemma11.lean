import QCertBench.FOURIER1X.Error11

/-!
# FOURIER1X: Lemma 11, the times and the coefficient sum

The parameters (R4; the proof's `Δ_y = y_J/J`, `Δ_z = z_K/K`): with `M = log(16κ/ε)`, `t = √M`, `u = √2`,
`y_J = κut = κ√(2M)`, `z_K = ut = √(2M)`, `J = ⌈16κM/ε⌉`, `K = ⌈3κM/π⌉`, `Δ_y = y_J/J`, `Δ_z = z_K/K`
(`jOf`, `kOf`, `dyOf`, `dzOf`). With `ℓ = √log(κ/ε)`, `ℓ ≤ t`, `t² ≤ 5ℓ²` (`logs`), so every order of
`Orders11` holds with `C = 100`, and:
* `Δ_yz_K ≤ ε/8 ≤ 1` and `2π/Δ_z ≥ 3y_J`, the hypotheses of `hFun_sub_le`;
* its bound is at most `3ε/8 + κ(2η + η + η/8 + η/8) = 37ε/64` with `η = e^{−M} = ε/(16κ)`;
* the times are `|y_jz_k| ≤ y_Jz_K = 2κM ≤ 10κ log(κ/ε)`;
* the coefficient sum is `α = (y_J/√(2π)) Σ_k Δ_z|z_k|e_k ≤ (y_J/√(2π))·2√π ≤ 2y_J ≤ 9κ√log(κ/ε)`
  (`sum_abs_gauss_le`).
-/

namespace QCertBench.FOURIER1X

open QCertBench.APPROXINV

noncomputable section

/-- `M = log(16κ/ε)`. -/
def mOf (κ ε : ℝ) : ℝ := Real.log (16 * κ / ε)

/-- `J = ⌈16κM/ε⌉`. -/
def jOf (κ ε : ℝ) : ℕ := ⌈16 * κ * mOf κ ε / ε⌉₊

/-- `K = ⌈3κM/π⌉`. -/
def kOf (κ ε : ℝ) : ℕ := ⌈3 * κ * mOf κ ε / Real.pi⌉₊

/-- `Δ_y = κ√2·√M/J`. -/
def dyOf (κ ε : ℝ) : ℝ := κ * (Real.sqrt 2 * Real.sqrt (mOf κ ε)) / jOf κ ε

/-- `Δ_z = √2·√M/K`. -/
def dzOf (κ ε : ℝ) : ℝ := Real.sqrt 2 * Real.sqrt (mOf κ ε) / kOf κ ε

/-- The facts the choices rest on. -/
lemma facts {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    0 < Real.sqrt (Real.log (κ / ε)) ∧ 1 ≤ Real.sqrt (mOf κ ε) ∧
      Real.sqrt (Real.log (κ / ε)) ≤ Real.sqrt (mOf κ ε) ∧
      Real.sqrt (mOf κ ε) ^ 2 ≤ 5 * Real.sqrt (Real.log (κ / ε)) ^ 2 ∧
      1 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 3 / 2 ∧ Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt (mOf κ ε) ^ 2 = mOf κ ε ∧
      Real.sqrt (Real.log (κ / ε)) ^ 2 = Real.log (κ / ε) ∧
      16 * κ * Real.sqrt (mOf κ ε) ^ 2 / ε ≤ (jOf κ ε : ℝ) ∧
      (jOf κ ε : ℝ) ≤ 17 * κ * Real.sqrt (mOf κ ε) ^ 2 / ε ∧
      3 * κ * Real.sqrt (mOf κ ε) ^ 2 / Real.pi ≤ (kOf κ ε : ℝ) ∧
      (kOf κ ε : ℝ) ≤ 2 * κ * Real.sqrt (mOf κ ε) ^ 2 ∧
      Real.exp (-mOf κ ε) = ε / (16 * κ) := by
  obtain ⟨hL2, hLM, hM5, hM1, hexp⟩ := logs hκ hε hε2
  have hκ0 : 0 < κ := by linarith
  have hL0 : 0 < Real.log (κ / ε) := lt_trans (Real.log_pos (by norm_num)) hL2
  have hm0 : 0 < mOf κ ε := by unfold mOf; linarith
  have ht2 : Real.sqrt (mOf κ ε) ^ 2 = mOf κ ε := Real.sq_sqrt hm0.le
  have hℓ2 : Real.sqrt (Real.log (κ / ε)) ^ 2 = Real.log (κ / ε) := Real.sq_sqrt hL0.le
  have hke : 1 ≤ κ / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hm1 : 1 ≤ κ / ε * mOf κ ε := by
    have : 1 ≤ mOf κ ε := hM1
    nlinarith
  have hJ1 : 16 * κ * mOf κ ε / ε ≤ (jOf κ ε : ℝ) := Nat.le_ceil _
  have hJ2 : (jOf κ ε : ℝ) ≤ 16 * κ * mOf κ ε / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK1 : 3 * κ * mOf κ ε / Real.pi ≤ (kOf κ ε : ℝ) := Nat.le_ceil _
  have hK2 : (kOf κ ε : ℝ) ≤ 3 * κ * mOf κ ε / Real.pi + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK3 : 3 * κ * mOf κ ε / Real.pi ≤ κ * mOf κ ε := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le (by positivity : 0 ≤ κ * mOf κ ε)]
  have hkm : 1 ≤ κ * mOf κ ε := by nlinarith [show (1 : ℝ) ≤ mOf κ ε from hM1]
  refine ⟨Real.sqrt_pos.2 hL0, Real.one_le_sqrt.2 hM1, Real.sqrt_le_sqrt hLM, ?_, Real.one_le_sqrt.2 (by norm_num),
    ?_, Real.sq_sqrt (by norm_num), ht2, hℓ2, ?_, ?_, ?_, ?_, hexp⟩
  · rw [ht2, hℓ2]
    exact hM5
  · rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [ht2]
    exact hJ1
  · rw [ht2, show 17 * κ * mOf κ ε / ε = 16 * κ * mOf κ ε / ε + κ / ε * mOf κ ε by ring]
    linarith
  · rw [ht2]
    exact hK1
  · rw [ht2]
    linarith

/-! ## The orders -/

lemma orders_JK {κ ε ℓ t J K : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hℓt : 0 ≤ ℓ ∧ ℓ ≤ t) (ht5 : t ^ 2 ≤ 5 * ℓ ^ 2)
    (hJ1 : 16 * κ * t ^ 2 / ε ≤ J) (hJ2 : J ≤ 17 * κ * t ^ 2 / ε)
    (hK1 : 3 * κ * t ^ 2 / Real.pi ≤ K) (hK2 : K ≤ 2 * κ * t ^ 2) :
    J ≤ 100 * (κ / ε * ℓ ^ 2) ∧ κ / ε * ℓ ^ 2 ≤ 100 * J ∧ K ≤ 100 * (κ * ℓ ^ 2) ∧ κ * ℓ ^ 2 ≤ 100 * K := by
  have hκ0 : 0 < κ := by linarith
  have ha : 0 < κ / ε := by positivity
  have hlt : ℓ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hℓt.1 hℓt.2 2
  have e1 : 16 * κ * t ^ 2 / ε = 16 * (κ / ε * t ^ 2) := by ring
  have e2 : 17 * κ * t ^ 2 / ε = 17 * (κ / ε * t ^ 2) := by ring
  rw [e1] at hJ1
  rw [e2] at hJ2
  have h1 := mul_le_mul_of_nonneg_left ht5 ha.le
  have h2 := mul_le_mul_of_nonneg_left hlt ha.le
  have h3 := mul_le_mul_of_nonneg_left ht5 hκ0.le
  have h4 := mul_le_mul_of_nonneg_left hlt hκ0.le
  have hK4 : 3 * κ * t ^ 2 / 4 ≤ 3 * κ * t ^ 2 / Real.pi :=
    div_le_div_of_nonneg_left (by positivity) Real.pi_pos Real.pi_lt_four.le
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma orders_Δ {κ ε ℓ t u J K : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hℓ : 0 < ℓ) (hℓt : ℓ ≤ t) (ht3 : t ≤ 3 * ℓ)
    (hu1 : 1 ≤ u) (hu2 : u ≤ 3 / 2) (hJ1 : 16 * κ * t ^ 2 / ε ≤ J) (hJ2 : J ≤ 17 * κ * t ^ 2 / ε)
    (hK1 : 3 * κ * t ^ 2 / Real.pi ≤ K) (hK2 : K ≤ 2 * κ * t ^ 2) :
    κ * (u * t) / J ≤ 100 * (ε / ℓ) ∧ ε / ℓ ≤ 100 * (κ * (u * t) / J) ∧
      u * t / K ≤ 100 * (κ * ℓ)⁻¹ ∧ (κ * ℓ)⁻¹ ≤ 100 * (u * t / K) := by
  have hκ0 : 0 < κ := by linarith
  have ht : 0 < t := by linarith
  have hJ0 : 0 < 16 * κ * t ^ 2 / ε := by positivity
  have hK0 : 0 < 3 * κ * t ^ 2 / Real.pi := by positivity
  have hJp : 0 < J := lt_of_lt_of_le hJ0 hJ1
  have hKp : 0 < K := lt_of_lt_of_le hK0 hK1
  have hπ4 := Real.pi_lt_four
  have hdy : κ * (u * t) / J ≤ ε * u / (16 * t) := by
    calc κ * (u * t) / J ≤ κ * (u * t) / (16 * κ * t ^ 2 / ε) :=
          div_le_div_of_nonneg_left (by positivity) hJ0 hJ1
      _ = ε * u / (16 * t) := by field_simp
  have hdy' : ε * u / (17 * t) ≤ κ * (u * t) / J := by
    calc ε * u / (17 * t) = κ * (u * t) / (17 * κ * t ^ 2 / ε) := by field_simp
      _ ≤ κ * (u * t) / J := div_le_div_of_nonneg_left (by positivity) hJp hJ2
  have hdz : u * t / K ≤ Real.pi * u / (3 * κ * t) := by
    calc u * t / K ≤ u * t / (3 * κ * t ^ 2 / Real.pi) := div_le_div_of_nonneg_left (by positivity) hK0 hK1
      _ = Real.pi * u / (3 * κ * t) := by field_simp
  have hdz' : u / (2 * κ * t) ≤ u * t / K := by
    calc u / (2 * κ * t) = u * t / (2 * κ * t ^ 2) := by field_simp
      _ ≤ u * t / K := div_le_div_of_nonneg_left (by positivity) hKp hK2
  refine ⟨hdy.trans ?_, le_trans ?_ (mul_le_mul_of_nonneg_left hdy' (by norm_num)), hdz.trans ?_,
    le_trans ?_ (mul_le_mul_of_nonneg_left hdz' (by norm_num))⟩
  · rw [show 100 * (ε / ℓ) = 100 * ε / ℓ by ring, div_le_div_iff₀ (by positivity) hℓ]
    have h1 : u * ℓ ≤ 3 / 2 * t := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]
  · rw [show 100 * (ε * u / (17 * t)) = 100 * ε * u / (17 * t) by ring, div_le_div_iff₀ hℓ (by positivity)]
    have h2 : 17 * t ≤ 100 * u * ℓ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]
  · rw [show 100 * (κ * ℓ)⁻¹ = 100 / (κ * ℓ) by ring, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : Real.pi * u ≤ 6 := by nlinarith [Real.pi_pos]
    have h4 : Real.pi * u * ℓ ≤ 6 * t := by nlinarith [mul_le_mul_of_nonneg_right h3 hℓ.le]
    nlinarith [mul_le_mul_of_nonneg_left h4 hκ0.le]
  · rw [show 100 * (u / (2 * κ * t)) = 100 * u / (2 * κ * t) by ring, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : 2 * t ≤ 100 * u * ℓ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h5 hκ0.le]

/-- **`Orders11`** for the choices, with `C = 100`. -/
lemma orders_choice {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    Orders11 100 κ ε (jOf κ ε) (kOf κ ε) (dyOf κ ε) (dzOf κ ε) := by
  obtain ⟨hℓ, ht1, hℓt, ht5, hu1, hu15, -, -, hℓ2, hJ1, hJ2, hK1, hK2, -⟩ := facts hκ hε hε2
  unfold Orders11 dyOf dzOf
  rw [← hℓ2]
  generalize Real.sqrt (Real.log (κ / ε)) = ℓ at *
  generalize Real.sqrt (mOf κ ε) = t at *
  generalize Real.sqrt 2 = u at *
  generalize (jOf κ ε : ℝ) = J at *
  generalize (kOf κ ε : ℝ) = K at *
  have ht3 : t ≤ 3 * ℓ := by nlinarith
  obtain ⟨a1, a2, a3, a4⟩ := orders_JK hκ hε ⟨hℓ.le, hℓt⟩ ht5 hJ1 hJ2 hK1 hK2
  obtain ⟨b1, b2, b3, b4⟩ := orders_Δ hκ hε hℓ hℓt ht3 hu1 hu15 hJ1 hJ2 hK1 hK2
  rw [Real.sqrt_sq hℓ.le]
  exact ⟨a1, a2, a3, a4, b1, b2, b3, b4⟩

/-! ## The closeness -/

/-- The numbers of the error budget. -/
lemma budget {Δy κ ε xa η e2 r1 r0 : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hdy : 4 * Δy ≤ 3 * ε / 8)
    (hxa : xa ≤ κ) (he2 : e2 ≤ η) (he20 : 0 ≤ e2) (hr1 : 2 * r1 ≤ η / 8) (hr10 : 0 ≤ r1)
    (hr0 : 2 * r0 ≤ η / 8) (hr00 : 0 ≤ r0) (hη : η = ε / (16 * κ)) :
    4 * Δy + xa * (2 * η + (e2 + 2 * r1) + 2 * r0) ≤ ε := by
  have hκ0 : 0 < κ := by linarith
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  have hB : 2 * η + (e2 + 2 * r1) + 2 * r0 ≤ 13 / 4 * η := by linarith
  have hB0 : 0 ≤ 2 * η + (e2 + 2 * r1) + 2 * r0 := by linarith
  have h1 : xa * (2 * η + (e2 + 2 * r1) + 2 * r0) ≤ κ * (13 / 4 * η) := mul_le_mul hxa hB hB0 hκ0.le
  have h2 : κ * (13 / 4 * η) = 13 * ε / 64 := by rw [hη]; field_simp; ring
  linarith

/-- `2q/(1 − q) ≤ η/8` for `0 ≤ q ≤ η²`, `0 ≤ η ≤ 1/32`. -/
lemma frac_le {q η : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ η ^ 2) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32) :
    2 * (q / (1 - q)) ≤ η / 8 ∧ 0 ≤ q / (1 - q) := by
  have h1 : q ≤ 1 / 1024 := by nlinarith
  have h2 : q / (1 - q) ≤ 2 * q := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact ⟨by nlinarith, div_nonneg hq0 (by linarith)⟩

/-- `e^{−c²/2} ≤ η²` when `c ≥ d ≥ 0`, `d² ≥ 4M` and `e^{−M} = η`. -/
lemma exp_le_sq {c d M η : ℝ} (hcd : d ≤ c) (hd : 0 ≤ d) (hdM : 4 * M ≤ d ^ 2) (hη : Real.exp (-M) = η) :
    Real.exp (-c ^ 2 / 2) ≤ η ^ 2 := by
  have hsq : d ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hd hcd 2
  rw [← hη, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by push_cast; linarith)

/-- The hypotheses of `hFun_sub_le` and the term `4Δ_y` for abstract `J`, `K`. -/
lemma choice_hyps {κ ε t u J K : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε2 : ε < 1 / 2) (ht1 : 1 ≤ t)
    (hu2 : u ^ 2 = 2) (hu1 : 1 ≤ u) (hu15 : u ≤ 3 / 2) (hJ1 : 16 * κ * t ^ 2 / ε ≤ J)
    (hK1 : 3 * κ * t ^ 2 / Real.pi ≤ K) :
    κ * (u * t) / J * (u * t) ≤ 1 ∧ 3 * (κ * (u * t)) ≤ 2 * Real.pi / (u * t / K) ∧
      4 * (κ * (u * t) / J) ≤ 3 * ε / 8 := by
  have hκ0 : 0 < κ := by linarith
  have ht : 0 < t := by linarith
  have hJ0 : 0 < 16 * κ * t ^ 2 / ε := by positivity
  have hK0 : 0 < 3 * κ * t ^ 2 / Real.pi := by positivity
  have hKp : 0 < K := lt_of_lt_of_le hK0 hK1
  have hdy : κ * (u * t) / J ≤ ε * u / (16 * t) := by
    calc κ * (u * t) / J ≤ κ * (u * t) / (16 * κ * t ^ 2 / ε) :=
          div_le_div_of_nonneg_left (by positivity) hJ0 hJ1
      _ = ε * u / (16 * t) := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · calc κ * (u * t) / J * (u * t) ≤ ε * u / (16 * t) * (u * t) :=
          mul_le_mul_of_nonneg_right hdy (by positivity)
      _ = ε * u ^ 2 / 16 := by field_simp
      _ ≤ 1 := by rw [hu2]; linarith
  · rw [le_div_iff₀ (by positivity)]
    calc 3 * (κ * (u * t)) * (u * t / K) = 6 * κ * t ^ 2 / K := by
          rw [show 6 * κ * t ^ 2 = 3 * κ * (u ^ 2 * t ^ 2) by rw [hu2]; ring]
          field_simp
      _ ≤ 6 * κ * t ^ 2 / (3 * κ * t ^ 2 / Real.pi) := div_le_div_of_nonneg_left (by positivity) hK0 hK1
      _ = 2 * Real.pi := by field_simp; ring
  · have : ε * u / (16 * t) ≤ 3 * ε / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

/-- **The closeness of Lemma 11** for the choices. -/
lemma close_choice {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε2 : ε < 1 / 2) {x : ℝ} (hx : x ∈ domainD κ) :
    ‖hFun (jOf κ ε) (kOf κ ε) (dyOf κ ε) (dzOf κ ε) x - ((x⁻¹ : ℝ) : ℂ)‖ ≤ ε := by
  obtain ⟨hℓ, ht1, hℓt, ht5, hu1, hu15, hu2, ht2, -, hJ1, -, hK1, -, hexp⟩ := facts hκ hε hε2
  have hκ0 : 0 < κ := by linarith
  obtain ⟨hlo, hhi⟩ := abs_bounds hκ hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, abs_zero] at hlo
    have : 0 < 1 / κ := by positivity
    linarith
  have hxa : 0 < |x| := abs_pos.2 hx0
  have hinv : |x|⁻¹ ≤ κ := by
    rw [inv_le_comm₀ hxa hκ0]
    rwa [one_div] at hlo
  have hxk : 1 ≤ (x * κ) ^ 2 := by
    have h1 : 1 ≤ |x| * κ := by
      have := mul_le_mul_of_nonneg_right hlo hκ0.le
      rwa [div_mul_cancel₀ _ hκ0.ne'] at this
    rw [show (x * κ) ^ 2 = (|x| * κ) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]
    exact one_le_pow₀ h1
  have hJ0 : (0 : ℝ) < jOf κ ε := lt_of_lt_of_le (by positivity) hJ1
  have hK0 : (0 : ℝ) < kOf κ ε := lt_of_lt_of_le (by positivity) hK1
  obtain ⟨hθ, h2π, hdy4⟩ := choice_hyps hκ hε hε2 ht1 hu2 hu1 hu15 hJ1 hK1
  have hyJ : (jOf κ ε : ℝ) * dyOf κ ε = κ * (Real.sqrt 2 * Real.sqrt (mOf κ ε)) := by
    unfold dyOf
    field_simp
  have hzK : (kOf κ ε : ℝ) * dzOf κ ε = Real.sqrt 2 * Real.sqrt (mOf κ ε) := by
    unfold dzOf
    field_simp
  have hθ' : dyOf κ ε * (kOf κ ε * dzOf κ ε) ≤ 1 := by
    rw [hzK]
    exact hθ
  have hb : (jOf κ ε : ℝ) * dyOf κ ε < 2 * Real.pi / dzOf κ ε := by
    rw [hyJ]
    have : 0 < κ * (Real.sqrt 2 * Real.sqrt (mOf κ ε)) := by positivity
    unfold dzOf
    linarith
  have hmain := hFun_sub_le hx0 hhi (by unfold dyOf; positivity) (by unfold dzOf; positivity) hθ' hb
  rw [hyJ, hzK] at hmain
  refine hmain.trans ?_
  unfold dyOf dzOf at *
  generalize Real.sqrt (mOf κ ε) = t at *
  generalize Real.sqrt 2 = u at *
  generalize (jOf κ ε : ℝ) = J at *
  generalize (kOf κ ε : ℝ) = K at *
  have hη0 : 0 ≤ ε / (16 * κ) := by positivity
  have hη32 : ε / (16 * κ) ≤ 1 / 32 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hut2 : (u * t) ^ 2 = 2 * mOf κ ε := by rw [mul_pow, hu2, ht2]
  have e1 : Real.exp (-(u * t) ^ 2 / 2) = ε / (16 * κ) := by
    rw [hut2, show -(2 * mOf κ ε) / 2 = -mOf κ ε by ring, hexp]
  have e2 : Real.exp (-(x * (κ * (u * t))) ^ 2 / 2) ≤ ε / (16 * κ) := by
    rw [← hexp]
    apply Real.exp_le_exp.2
    have : (x * (κ * (u * t))) ^ 2 = (x * κ) ^ 2 * (u * t) ^ 2 := by ring
    rw [this, hut2]
    have hm0 : 0 ≤ mOf κ ε := by rw [← ht2]; positivity
    nlinarith
  have hkut : 0 ≤ κ * (u * t) := by positivity
  have hd2 : 4 * mOf κ ε ≤ (2 * (κ * (u * t))) ^ 2 := by
    have : (2 * (κ * (u * t))) ^ 2 = 8 * κ ^ 2 * mOf κ ε := by rw [mul_pow, mul_pow, hut2]; ring
    have hm0 : 0 ≤ mOf κ ε := by rw [← ht2]; positivity
    have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
    nlinarith [mul_le_mul_of_nonneg_right hκ2 hm0]
  have hq1 := exp_le_sq (c := 2 * Real.pi / (u * t / K) - κ * (u * t)) (d := 2 * (κ * (u * t)))
    (by linarith) (by positivity) hd2 hexp
  have hq0 := exp_le_sq (c := 2 * Real.pi / (u * t / K) - 0) (d := 2 * (κ * (u * t)))
    (by linarith) (by positivity) hd2 hexp
  obtain ⟨f1, f10⟩ := frac_le (Real.exp_pos _).le hq1 hη0 hη32
  obtain ⟨f0, f00⟩ := frac_le (Real.exp_pos _).le hq0 hη0 hη32
  rw [e1]
  exact budget hκ hε hdy4 hinv e2 (Real.exp_pos _).le f1 f10 f0 f00 rfl

/-! ## The times and the coefficient sum -/

lemma times_choice {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∀ j ∈ Finset.range (jOf κ ε), ∀ k ∈ Finset.Icc (-((kOf κ ε : ℕ) : ℤ)) (kOf κ ε),
      |gridY (dyOf κ ε) j * gridZ (dzOf κ ε) k| ≤ 100 * (κ * Real.log (κ / ε)) := by
  obtain ⟨hℓ, ht1, -, ht5, hu1, -, hu2, -, hℓ2, hJ1, -, hK1, -, -⟩ := facts hκ hε hε2
  have hκ0 : 0 < κ := by linarith
  have hJ0 : (0 : ℝ) < jOf κ ε := lt_of_lt_of_le (by positivity) hJ1
  have hK0 : (0 : ℝ) < kOf κ ε := lt_of_lt_of_le (by positivity) hK1
  intro j hj k hk
  rw [Finset.mem_range] at hj
  rw [Finset.mem_Icc] at hk
  have hkK : |(k : ℝ)| ≤ kOf κ ε := by
    have : |k| ≤ ((kOf κ ε : ℕ) : ℤ) := abs_le.2 hk
    exact_mod_cast this
  have hjJ : (j : ℝ) ≤ jOf κ ε := by exact_mod_cast hj.le
  unfold gridY gridZ dyOf dzOf
  rw [← hℓ2]
  generalize Real.sqrt (Real.log (κ / ε)) = ℓ at *
  generalize Real.sqrt (mOf κ ε) = t at *
  generalize Real.sqrt 2 = u at *
  generalize (jOf κ ε : ℝ) = J at *
  generalize (kOf κ ε : ℝ) = K at *
  have hut : 0 < u * t := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
    abs_of_pos (by positivity : 0 < κ * (u * t) / J), abs_of_pos (by positivity : 0 < u * t / K)]
  calc (j : ℝ) * (κ * (u * t) / J) * (|(k : ℝ)| * (u * t / K))
      ≤ J * (κ * (u * t) / J) * (K * (u * t / K)) := by gcongr
    _ = 2 * κ * t ^ 2 := by
        rw [show (J : ℝ) * (κ * (u * t) / J) = κ * (u * t) by field_simp,
          show K * (u * t / K) = u * t by field_simp,
          show κ * (u * t) * (u * t) = κ * u ^ 2 * t ^ 2 by ring, hu2]
        ring
    _ ≤ 100 * (κ * ℓ ^ 2) := by nlinarith

lemma coeff_choice {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    coeffSum (jOf κ ε) (kOf κ ε) (dyOf κ ε) (dzOf κ ε) ≤ 100 * (κ * Real.sqrt (Real.log (κ / ε))) := by
  obtain ⟨hℓ, ht1, hℓt, ht5, hu1, hu15, -, -, -, hJ1, -, hK1, -, -⟩ := facts hκ hε hε2
  have hκ0 : 0 < κ := by linarith
  have hJ0 : (0 : ℝ) < jOf κ ε := lt_of_lt_of_le (by positivity) hJ1
  have hK0 : (0 : ℝ) < kOf κ ε := lt_of_lt_of_le (by positivity) hK1
  have hS := sum_abs_gauss_le (by unfold dzOf; positivity : (0 : ℝ) < dzOf κ ε) (kOf κ ε)
  have hs := sqrt_two_pi_pos
  have hpi : Real.sqrt Real.pi ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
  have hS0 : 0 ≤ ∑ k ∈ Finset.Icc (-((kOf κ ε : ℕ) : ℤ)) (kOf κ ε),
      dzOf κ ε * |gridZ (dzOf κ ε) k| * Real.exp (-(gridZ (dzOf κ ε) k) ^ 2 / 2) :=
    Finset.sum_nonneg fun k _ => by unfold dzOf; positivity
  unfold coeffSum
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  generalize ∑ k ∈ Finset.Icc (-((kOf κ ε : ℕ) : ℤ)) (kOf κ ε),
      dzOf κ ε * |gridZ (dzOf κ ε) k| * Real.exp (-(gridZ (dzOf κ ε) k) ^ 2 / 2) = S at *
  unfold dyOf
  generalize Real.sqrt (Real.log (κ / ε)) = ℓ at *
  generalize Real.sqrt (mOf κ ε) = t at *
  generalize Real.sqrt 2 = u at *
  generalize (jOf κ ε : ℝ) = J at *
  have ht3 : t ≤ 3 * ℓ := by nlinarith
  calc 1 / Real.sqrt (2 * Real.pi) * (J * (κ * (u * t) / J * S))
      = κ * (u * t) * S / Real.sqrt (2 * Real.pi) := by field_simp
    _ ≤ κ * (u * t) * (2 * Real.sqrt (2 * Real.pi)) / Real.sqrt (2 * Real.pi) := by
        gcongr
        linarith
    _ = 2 * κ * (u * t) := by field_simp
    _ ≤ 100 * (κ * ℓ) := by
        have h1 : u * t ≤ 9 / 2 * ℓ := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 hκ0.le]

/-- **`CKS` Lemma 11 with the terms of `h`** (Theorem 3's (29)–(31)), with `C = 100`. -/
theorem lemma11Terms : Lemma11Terms := by
  refine ⟨100, by norm_num, fun κ ε hκ hε hε2 => ?_⟩
  obtain ⟨-, ht1, -, -, -, -, -, -, -, hJ1, -, hK1, -, -⟩ := facts hκ hε hε2
  have hκ0 : 0 < κ := by linarith
  have hJ0 : (0 : ℝ) < jOf κ ε := lt_of_lt_of_le (by positivity) hJ1
  have hK0 : (0 : ℝ) < kOf κ ε := lt_of_lt_of_le (by positivity) hK1
  exact ⟨jOf κ ε, kOf κ ε, dyOf κ ε, dzOf κ ε, by exact_mod_cast hJ0, by exact_mod_cast hK0,
    by unfold dyOf; positivity, by unfold dzOf; positivity, orders_choice hκ hε hε2,
    fun x hx => close_choice hκ hε hε2 hx, times_choice hκ hε hε2, coeff_choice hκ hε hε2⟩

/-- **`CKS` Lemma 11.** -/
theorem lemma11 : Lemma11 := by
  obtain ⟨C, hC, h⟩ := lemma11Terms
  exact ⟨C, hC, fun κ ε hκ hε hε2 => by
    obtain ⟨J, K, Δy, Δz, hJ, hK, hy, hz, hO, hcl, -, -⟩ := h κ ε hκ hε hε2
    exact ⟨J, K, Δy, Δz, hJ, hK, hy, hz, hO, hcl⟩⟩

end

end QCertBench.FOURIER1X
