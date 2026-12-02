import QCertBench.JACOBIANGER.Bound

/-!
# JACOBIANGER: the tail bounds GSLW (56) and LC (17)

* `eq56 : Eq56`: GSLW's argument (after [BCK15]): by (55), `|J_{q+2ℓ}(t)| ≤ |t/2|^q/q! · 4^{−ℓ}`
  when `|t| ≤ q + 1` (`pow_div_factorial_add_le'`, from `(q+k)! ≥ q!(q+1)^k`); the geometric sum
  gives `8/3`, and Stirling (`Stirling.le_factorial_stirling`) with `(8/3)/√(2π) < 1.07` the last
  step.
* `lc17 : LC17`: LC (16) as one series `lcTerm` for `e^{−iτ sin θ}`; the error of `lcTrunc` is the
  tail, each term at most `2|J_k(τ)|`; by (55) and `τ ≤ q − 1`, `|J_{q+k}(τ)| ≤ (τ/2)^q/q! · 2^{−k}`;
  Stirling gives `C = 4`.
-/

namespace QCertBench.JACOBIANGER
open scoped Nat
open Real

/-- `a^{q+k}/(q+k)! ≤ (a^q/q!) (a/(q+1))^k` for `a ≥ 0`, since `(q+k)! ≥ q! (q+1)^k`. -/
theorem pow_div_factorial_add_le (a : ℝ) (ha : 0 ≤ a) (q k : ℕ) :
    a ^ (q + k) / (q + k)! ≤ a ^ q / q ! * (a / (q + 1)) ^ k := by
  have hf : ((q ! * (q + 1) ^ k : ℕ) : ℝ) ≤ (q + k)! := by
    exact_mod_cast Nat.factorial_mul_pow_le_factorial
  push_cast at hf
  have hq : (0 : ℝ) < q ! := by positivity
  calc a ^ (q + k) / (q + k)! ≤ a ^ (q + k) / (q ! * ((q : ℝ) + 1) ^ k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    _ = a ^ q / q ! * (a / (q + 1)) ^ k := by rw [div_pow, pow_add]; field_simp

/-- The tail bound behind GSLW (56) and LC (17): if `0 ≤ a ≤ ρ (q + 1)`, then
`a^{q+k}/(q+k)! ≤ (a^q/q!) ρ^k`. -/
theorem pow_div_factorial_add_le' (a ρ : ℝ) (ha : 0 ≤ a) (q k : ℕ)
    (h : a ≤ ρ * (q + 1)) : a ^ (q + k) / (q + k)! ≤ a ^ q / q ! * ρ ^ k := by
  refine (pow_div_factorial_add_le a ha q k).trans ?_
  gcongr
  rwa [div_le_iff₀ (by positivity)]

/-- `(8/3)/√(2π) < 1.07`. -/
theorem eight_thirds_le : (8 / 3 : ℝ) ≤ 1.07 * √(2 * π) := by
  have h1 : (2.5 : ℝ) ≤ √(2 * π) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have := Real.pi_gt_d2; norm_num; linarith
  nlinarith

/-- Stirling: `x^q/q! ≤ (e x/q)^q / √(2πq)` for `x ≥ 0`, `q ≥ 1`. -/
theorem pow_div_factorial_le_stirling (x : ℝ) (hx : 0 ≤ x) (q : ℕ) (hq : 1 ≤ q) :
    x ^ q / q ! ≤ (exp 1 * x / q) ^ q / √(2 * π * q) := by
  have hs := Stirling.le_factorial_stirling q
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : 0 < √(2 * π * q) * (q / exp 1) ^ q := by positivity
  calc x ^ q / q ! ≤ x ^ q / (√(2 * π * q) * (q / exp 1) ^ q) :=
        div_le_div_of_nonneg_left (by positivity) hpos hs
    _ = (exp 1 * x / q) ^ q / √(2 * π * q) := by
        rw [div_pow, div_pow, mul_pow]; field_simp

theorem eq56 : Eq56 := by
  intro q hq t ht
  have hinj : Function.Injective (fun ℓ : ℕ => q + 2 * ℓ) := fun i j h => by simp only at h; omega
  have hsum : Summable (fun ℓ : ℕ => |J (q + 2 * ℓ) t|) := summable_abs_J_comp t hinj
  have ha : |t / 2| ≤ (1 / 2) * (q + 1) := by rw [abs_div, abs_two]; linarith
  have hterm : ∀ ℓ : ℕ, |J (q + 2 * ℓ) t| ≤ |t / 2| ^ q / q ! * (1 / 4) ^ ℓ := by
    intro ℓ
    refine (eq55 _ t).trans ?_
    have := pow_div_factorial_add_le' (|t / 2|) (1 / 2) (abs_nonneg _) q (2 * ℓ) ha
    rwa [pow_mul, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] at this
  have hgeo : HasSum (fun ℓ : ℕ => |t / 2| ^ q / q ! * (1 / 4 : ℝ) ^ ℓ) (|t / 2| ^ q / q ! * (4 / 3)) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (|t / 2| ^ q / q !)
    convert this using 2; norm_num
  refine ⟨hsum, ?_, ?_⟩
  · have := hasSum_le hterm hsum.hasSum hgeo
    linarith
  · have h1 := pow_div_factorial_le_stirling (|t / 2|) (abs_nonneg _) q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rw [show exp 1 * |t / 2| / q = exp 1 * |t| / (2 * q) by rw [abs_div, abs_two]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)] at h1
    have hsq : 0 < √q := Real.sqrt_pos.mpr hq'
    have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
    have h2 : (8 / 3 : ℝ) / (√2 * √π) ≤ 1.07 := by
      rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul (by norm_num)]; exact eight_thirds_le
    have hX : 0 ≤ (exp 1 * |t| / (2 * q)) ^ q := by positivity
    calc 8 / 3 * (|t / 2| ^ q / q !) ≤ 8 / 3 * ((exp 1 * |t| / (2 * q)) ^ q / (√2 * √π * √q)) :=
          by gcongr
      _ = (8 / 3) / (√2 * √π) / √q * (exp 1 * |t| / (2 * q)) ^ q := by field_simp
      _ ≤ 1.07 / √q * (exp 1 * |t| / (2 * q)) ^ q := by gcongr


/-- The summand of `lcTrunc`: the `k`-th term of LC (16) for `e^{−iτ sin θ}`. -/
noncomputable def lcTerm (τ θ : ℝ) (k : ℕ) : ℂ :=
  if k = 0 then ((J 0 τ : ℝ) : ℂ)
  else if Even k then ((2 * J k τ * cos (k * θ) : ℝ) : ℂ)
  else -Complex.I * ((2 * J k τ * sin (k * θ) : ℝ) : ℂ)

theorem lcTrunc_eq (τ : ℝ) (q : ℕ) (θ : ℝ) :
    lcTrunc τ q θ = ∑ k ∈ Finset.range q, lcTerm τ θ k := rfl

theorem norm_lcTerm_le (τ θ : ℝ) (k : ℕ) : ‖lcTerm τ θ k‖ ≤ 2 * |J k τ| := by
  unfold lcTerm
  split_ifs with h0 he
  · subst h0; rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_nonneg (J 0 τ)]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_two]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

/-- LC (16) as one series: `e^{−iτ sin θ} = ∑_k lcTerm τ θ k`. -/
theorem hasSum_lcTerm (τ θ : ℝ) :
    HasSum (lcTerm τ θ) (Complex.exp (-(Complex.I * ((τ * sin θ : ℝ) : ℂ)))) := by
  obtain ⟨hc, hs⟩ := lc16 τ θ
  have he : HasSum (fun j => lcTerm τ θ (2 * j)) ((cos (τ * sin θ) : ℝ) : ℂ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton]
    have h0 : lcTerm τ θ (2 * 0) = (J 0 τ : ℂ) := by simp [lcTerm]
    rw [h0, ← Complex.ofReal_sub]
    convert Complex.hasSum_ofReal.mpr hc using 1
    funext j
    simp only [lcTerm, show 2 * (j + 1) ≠ 0 by omega, ite_false,
      show Even (2 * (j + 1)) from even_two_mul _, ite_true]
  have ho : HasSum (fun j => lcTerm τ θ (2 * j + 1))
      (-Complex.I * ((sin (τ * sin θ) : ℝ) : ℂ)) := by
    convert (Complex.hasSum_ofReal.mpr hs).mul_left (-Complex.I) using 1
    funext j
    simp only [lcTerm, show 2 * j + 1 ≠ 0 by omega, ite_false,
      show ¬ Even (2 * j + 1) from Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j), ite_false]
  convert he.even_add_odd ho using 1
  rw [show -(Complex.I * ((τ * sin θ : ℝ) : ℂ)) = ((-(τ * sin θ) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg]
  push_cast; ring

theorem lc17 : LC17 := by
  refine ⟨fun q hq τ hτ hτq => ?_, ⟨4, fun q hq τ hτ hτq => ?_⟩⟩
  · have hinj : Function.Injective (fun k : ℕ => q + k) := fun i j h => by simp only at h; omega
    have hsum : Summable (fun k : ℕ => |J (q + k) τ|) := summable_abs_J_comp τ hinj
    refine ⟨hsum, fun θ => ?_, ?_⟩
    · have htail := (hasSum_nat_add_iff' q).mpr (hasSum_lcTerm τ θ)
      rw [lcTrunc_eq]
      refine htail.norm_le_of_bounded (hsum.mul_left 2).hasSum fun k => ?_
      rw [add_comm k q]
      exact norm_lcTerm_le τ θ (q + k)
    · have hterm : ∀ k : ℕ, 2 * |J (q + k) τ| ≤ 2 * ((τ / 2) ^ q / q ! * (1 / 2) ^ k) := by
        intro k
        have h : |J (q + k) τ| ≤ (τ / 2) ^ q / q ! * (1 / 2) ^ k := (eq55 (q + k) τ).trans (by
          rw [abs_of_nonneg (by positivity : 0 ≤ τ / 2)]
          exact pow_div_factorial_add_le' (τ / 2) (1 / 2) (by positivity) q k
            (by linarith))
        linarith
      have hgeo : HasSum (fun k : ℕ => 2 * ((τ / 2) ^ q / q ! * (1 / 2 : ℝ) ^ k))
          (4 * τ ^ q / (2 ^ q * q !)) := by
        have := ((hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
          ((τ / 2) ^ q / q !)).mul_left 2
        convert this using 1
        rw [div_pow]; field_simp; norm_num; try ring
      exact hasSum_le hterm (hsum.mul_left 2).hasSum hgeo
  · have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 := pow_div_factorial_le_stirling (τ / 2) (by positivity) q hq
    have hs1 : 1 ≤ √(2 * π * q) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [pi_gt_three]
    have hX : 0 ≤ (exp 1 * (τ / 2) / q) ^ q := by positivity
    have h2 : (exp 1 * (τ / 2) / q) ^ q / √(2 * π * q) ≤ (exp 1 * (τ / 2) / q) ^ q :=
      div_le_self hX hs1
    rw [show exp 1 * (τ / 2) / q = exp 1 * τ / (2 * q) by ring] at h1 h2
    calc 4 * τ ^ q / (2 ^ q * q !) = 4 * ((τ / 2) ^ q / q !) := by rw [div_pow]; ring
      _ ≤ 4 * (exp 1 * τ / (2 * q)) ^ q := by linarith

end QCertBench.JACOBIANGER
