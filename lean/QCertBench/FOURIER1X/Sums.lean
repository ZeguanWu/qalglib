import QCertBench.FOURIER1X.Plot

/-!
# FOURIER1X: sums over the grid `z_k = kΔ_z`

* `sum_Icc_even`, `tsum_int_even`, `tsum_sub_sum_Icc`: sums of even functions over `{−K, …, K}` and over `ℤ`.
* `sum_le_sqrt_pi`: `Σ_{n=1}^{K} Δ_z e^{−z_n²/4} ≤ ∫_0^∞ e^{−z²/4} dz = √π` (the sum–integral step (40), with the term
  `k = 0` left out; issue (d)).
* `tail_sum_le`: `Σ_{n>K} Δ_z e^{−z_n²/2} ≤ ∫_{z_K}^∞ e^{−z²/2} dz` ((43)).
* `S_bound`: for `|ω| ≤ b < 2π/Δ_z`, `Σ_k e^{−(ω+2πk/Δ_z)²/2} ≤ e^{−ω²/2} + 2q/(1−q)` with `q = e^{−(2π/Δ_z−b)²/2}`
  ((46) with the exponent `|k|a²/2`; issue (e)), and the same for `ω = 0` ((47)–(49)).
-/

namespace QCertBench.FOURIER1X

open MeasureTheory

noncomputable section

/-- `Σ_{k=−K}^{K} g(k) = g(0) + 2 Σ_{n=1}^{K} g(n)` for even `g`. -/
lemma sum_Icc_even (g : ℤ → ℝ) (hg : ∀ k, g (-k) = g k) (K : ℕ) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) K, g k = g 0 + 2 * ∑ n ∈ Finset.range K, g (n + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert ((K : ℤ) + 1) (insert (-((K : ℤ) + 1)) (Finset.Icc (-(K : ℤ)) K)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ, hg]
    ring

/-- `Σ_{k∈ℤ} g(k) = g(0) + 2 Σ_{n≥1} g(n)` for even summable `g`. -/
lemma tsum_int_even (g : ℤ → ℝ) (hg : ∀ k, g (-k) = g k) (hs : Summable g) :
    ∑' k : ℤ, g k = g 0 + 2 * ∑' n : ℕ, g ((n : ℤ) + 1) := by
  have h1 : Summable (fun n : ℕ => g n) := hs.comp_injective Nat.cast_injective
  have h2 : Summable (fun n : ℕ => g (-((n : ℤ) + 1))) :=
    hs.comp_injective (fun a b h => by simpa using h)
  rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add]
  simp_rw [hg]
  push_cast
  ring

/-- `Σ_{k∈ℤ} g(k) − Σ_{|k|≤K} g(k) = 2 Σ_{n≥0} g(n + K + 1)` for even summable `g`. -/
lemma tsum_sub_sum_Icc (g : ℤ → ℝ) (hg : ∀ k, g (-k) = g k) (hs : Summable g) (K : ℕ) :
    ∑' k : ℤ, g k - ∑ k ∈ Finset.Icc (-(K : ℤ)) K, g k = 2 * ∑' n : ℕ, g ((n : ℤ) + K + 1) := by
  have h1 : Summable (fun n : ℕ => g ((n : ℤ) + 1)) :=
    hs.comp_injective (fun a b h => by simpa using h)
  have h2 := h1.sum_add_tsum_nat_add K
  have e : (∑' i : ℕ, g (((i + K : ℕ) : ℤ) + 1)) = ∑' n : ℕ, g ((n : ℤ) + K + 1) := by
    congr 1
  rw [e] at h2
  rw [tsum_int_even g hg hs, sum_Icc_even g hg K]
  linarith

/-- `Σ_{n=1}^{K} Δ_z e^{−(nΔ_z)²/4} ≤ √π`. -/
lemma sum_le_sqrt_pi {Δz : ℝ} (hΔ : 0 < Δz) (K : ℕ) :
    ∑ n ∈ Finset.range K, Δz * Real.exp (-(((n : ℝ) + 1) * Δz) ^ 2 / 4) ≤ Real.sqrt Real.pi := by
  have hanti : AntitoneOn (fun t : ℝ => Δz * Real.exp (-(t * Δz) ^ 2 / 4)) (Set.Icc 0 (0 + K)) := by
    intro s hs t ht hst
    simp only
    apply mul_le_mul_of_nonneg_left _ hΔ.le
    apply Real.exp_le_exp.2
    have : s * Δz ≤ t * Δz := mul_le_mul_of_nonneg_right hst hΔ.le
    have : 0 ≤ s * Δz := mul_nonneg hs.1 hΔ.le
    nlinarith
  have h := hanti.sum_le_integral
  simp only [zero_add] at h
  have e1 : ∑ i ∈ Finset.range K, Δz * Real.exp (-(((i + 1 : ℕ) : ℝ) * Δz) ^ 2 / 4) =
      ∑ n ∈ Finset.range K, Δz * Real.exp (-(((n : ℝ) + 1) * Δz) ^ 2 / 4) := by
    push_cast
    rfl
  rw [e1] at h
  refine h.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right
    (fun u => Real.exp (-u ^ 2 / 4)) hΔ.ne', zero_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hΔ.ne', one_mul]
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 / 4)) (Set.Ioi 0) := by
    refine (integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).integrableOn.congr_fun
      (fun u _ => ?_) measurableSet_Ioi
    simp only
    congr 1
    ring
  calc ∫ u in (0 : ℝ)..K * Δz, Real.exp (-u ^ 2 / 4)
      ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / 4) := by
        rw [intervalIntegral.integral_of_le (by positivity)]
        exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
    _ = Real.sqrt Real.pi := by
        have h := integral_gaussian_Ioi (1 / 4)
        have e : (fun x : ℝ => Real.exp (-(1 / 4) * x ^ 2)) = fun x => Real.exp (-x ^ 2 / 4) := by
          funext x
          congr 1
          ring
        rw [e] at h
        rw [h, show Real.pi / (1 / 4) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
        ring

/-- The partial sums of (43): `Σ_{n<N} Δ_z e^{−((n+K+1)Δ_z)²/2} ≤ ∫_{KΔ_z}^∞ e^{−z²/2} dz`. -/
lemma partial_tail_le {Δz : ℝ} (hΔ : 0 < Δz) (K N : ℕ) :
    ∑ n ∈ Finset.range N, Δz * Real.exp (-(((n : ℝ) + K + 1) * Δz) ^ 2 / 2) ≤
      ∫ u in Set.Ioi ((K : ℝ) * Δz), Real.exp (-u ^ 2 / 2) := by
  have hanti : AntitoneOn (fun t : ℝ => Δz * Real.exp (-(t * Δz) ^ 2 / 2)) (Set.Icc (K : ℝ) (K + N)) := by
    intro s hs t ht hst
    simp only
    apply mul_le_mul_of_nonneg_left _ hΔ.le
    apply Real.exp_le_exp.2
    have : s * Δz ≤ t * Δz := mul_le_mul_of_nonneg_right hst hΔ.le
    have : 0 ≤ s * Δz := mul_nonneg ((Nat.cast_nonneg K).trans hs.1) hΔ.le
    nlinarith
  have h := hanti.sum_le_integral
  have e1 : ∑ i ∈ Finset.range N, Δz * Real.exp (-(((K : ℝ) + ((i + 1 : ℕ) : ℝ)) * Δz) ^ 2 / 2) =
      ∑ n ∈ Finset.range N, Δz * Real.exp (-(((n : ℝ) + K + 1) * Δz) ^ 2 / 2) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring_nf
  rw [e1] at h
  refine h.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right
    (fun u => Real.exp (-u ^ 2 / 2)) hΔ.ne', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul,
    intervalIntegral.integral_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) N])]
  exact setIntegral_mono_set integrable_gauss.integrableOn
    (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)

/-- **(43)**: `Σ_{n≥0} Δ_z e^{−((n+K+1)Δ_z)²/2} ≤ ∫_{KΔ_z}^∞ e^{−z²/2} dz`. -/
lemma tail_sum_le {Δz : ℝ} (hΔ : 0 < Δz) (K : ℕ) :
    ∑' n : ℕ, Δz * Real.exp (-(((n : ℝ) + K + 1) * Δz) ^ 2 / 2) ≤
      ∫ u in Set.Ioi ((K : ℝ) * Δz), Real.exp (-u ^ 2 / 2) :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (partial_tail_le hΔ K)

lemma summable_tail {Δz : ℝ} (hΔ : 0 < Δz) (K : ℕ) :
    Summable (fun n : ℕ => Δz * Real.exp (-(((n : ℝ) + K + 1) * Δz) ^ 2 / 2)) :=
  summable_of_sum_range_le (fun n => by positivity) (partial_tail_le hΔ K)

/-- One term of the series of (45)–(46): `e^{−(ω ± 2π(n+1)/Δ_z)²/2} ≤ q^{n+1}`. -/
lemma term_le {ω b Δz : ℝ} (hΔ : 0 < Δz) (hω : |ω| ≤ b) (hb : 0 ≤ b) (hab : b ≤ 2 * Real.pi / Δz)
    (n : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Real.exp (-(ω + 2 * Real.pi * (σ * ((n : ℝ) + 1)) / Δz) ^ 2 / 2) ≤
      Real.exp (-(2 * Real.pi / Δz - b) ^ 2 / 2) ^ (n + 1) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  set a := 2 * Real.pi / Δz - b with ha
  have ha0 : 0 ≤ a := by linarith
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : 2 * Real.pi * (σ * ((n : ℝ) + 1)) / Δz = σ * (((n : ℝ) + 1) * (2 * Real.pi / Δz)) := by
    field_simp
  have key : ((n : ℝ) + 1) * a ≤ |ω + 2 * Real.pi * (σ * ((n : ℝ) + 1)) / Δz| := by
    rw [hc]
    have h1 : ((n : ℝ) + 1) * a ≤ ((n : ℝ) + 1) * (2 * Real.pi / Δz) - |ω| := by
      rw [ha]
      nlinarith [abs_nonneg ω]
    rcases hσ with h | h <;> subst h
    · rw [le_abs]
      left
      linarith [neg_abs_le ω]
    · rw [le_abs]
      right
      linarith [le_abs_self ω]
  have hsq : (((n : ℝ) + 1) * a) ^ 2 ≤ (ω + 2 * Real.pi * (σ * ((n : ℝ) + 1)) / Δz) ^ 2 := by
    rw [← sq_abs (ω + _)]
    exact pow_le_pow_left₀ (by positivity) key 2
  have h2 : ((n : ℝ) + 1) * a ^ 2 ≤ (((n : ℝ) + 1) * a) ^ 2 := by
    nlinarith [sq_nonneg a]
  push_cast
  nlinarith

/-- **(45)–(49)**: for `|ω| ≤ b`, `0 ≤ b < 2π/Δ_z`, with `q = e^{−(2π/Δ_z − b)²/2}`:
`Σ_k e^{−(ω+2πk/Δ_z)²/2} ≤ e^{−ω²/2} + 2q/(1−q)`. -/
lemma S_bound {ω b Δz : ℝ} (hΔ : 0 < Δz) (hω : |ω| ≤ b) (hb : 0 ≤ b) (hab : b < 2 * Real.pi / Δz) :
    ∑' k : ℤ, Real.exp (-(ω + 2 * Real.pi * k / Δz) ^ 2 / 2) ≤
      Real.exp (-ω ^ 2 / 2) + 2 * (Real.exp (-(2 * Real.pi / Δz - b) ^ 2 / 2) /
        (1 - Real.exp (-(2 * Real.pi / Δz - b) ^ 2 / 2))) := by
  set q := Real.exp (-(2 * Real.pi / Δz - b) ^ 2 / 2) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    have : 0 < 2 * Real.pi / Δz - b := by linarith
    have hneg : -(2 * Real.pi / Δz - b) ^ 2 / 2 < 0 := by nlinarith
    calc q = Real.exp (-(2 * Real.pi / Δz - b) ^ 2 / 2) := hq
      _ < Real.exp 0 := Real.exp_lt_exp.2 hneg
      _ = 1 := Real.exp_zero
  have hs := (lemma13 ω Δz hΔ).1
  set f : ℤ → ℝ := fun k => Real.exp (-(ω + 2 * Real.pi * k / Δz) ^ 2 / 2) with hf
  have h1 : Summable (fun n : ℕ => f n) := hs.comp_injective Nat.cast_injective
  have h2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := hs.comp_injective (fun a b h => by simpa using h)
  have h1' : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) := (summable_nat_add_iff 1).2 h1
  have hgeo : Summable (fun n : ℕ => q ^ (n + 1)) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q |>.congr fun n => by ring
  have hgeo_sum : ∑' n : ℕ, q ^ (n + 1) = q / (1 - q) := by
    simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
    field_simp
  have hpos : ∀ n : ℕ, f ((n + 1 : ℕ) : ℤ) ≤ q ^ (n + 1) := by
    intro n
    have := term_le hΔ hω hb hab.le n 1 (Or.inl rfl)
    simp only [hf]
    convert this using 3
    push_cast
    ring
  have hneg : ∀ n : ℕ, f (-((n : ℤ) + 1)) ≤ q ^ (n + 1) := by
    intro n
    have := term_le hΔ hω hb hab.le n (-1) (Or.inr rfl)
    simp only [hf]
    convert this using 3
    push_cast
    ring
  rw [tsum_of_nat_of_neg_add_one h1 h2, h1.tsum_eq_zero_add]
  have hA : ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) ≤ q / (1 - q) := by
    rw [← hgeo_sum]
    exact h1'.tsum_le_tsum hpos hgeo
  have hB : ∑' n : ℕ, f (-((n : ℤ) + 1)) ≤ q / (1 - q) := by
    rw [← hgeo_sum]
    exact h2.tsum_le_tsum hneg hgeo
  have h0 : f ((0 : ℕ) : ℤ) = Real.exp (-ω ^ 2 / 2) := by
    simp [hf]
  rw [h0]
  linarith

end

end QCertBench.FOURIER1X
