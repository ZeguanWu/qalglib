import QCertBench.APPROXTAYLOR.Statement

/-!
# APPROXTAYLOR: power series with a weight bound

Bounds for `∑ a_ℓ x^ℓ` when `∑ |a_ℓ| ρ^ℓ` converges: the sum is at most the weight for `|x| ≤ ρ`, the tail
beyond degree `K` is small for `|x| ≤ s < 1` (the first display of Corollary 66's proof), and
`LocalTaylor` survives the rescaling `x ↦ s x` used for (62) on the whole printed interval (R6).
-/

namespace QCertBench.APPROXTAYLOR

open Polynomial

noncomputable section

theorem norm_term (a : ℕ → ℂ) (x : ℝ) (ℓ : ℕ) : ‖a ℓ * (x : ℂ) ^ ℓ‖ = ‖a ℓ‖ * |x| ^ ℓ := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

theorem summable_norm_mul_pow_of_le {a : ℕ → ℂ} {ρ s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ ρ)
    (h : Summable (fun ℓ => ‖a ℓ‖ * ρ ^ ℓ)) : Summable (fun ℓ => ‖a ℓ‖ * s ^ ℓ) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs0 _))
    (fun ℓ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs ℓ) (norm_nonneg _)) h

theorem tsum_norm_mul_pow_le {a : ℕ → ℂ} {ρ s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ ρ)
    (h : Summable (fun ℓ => ‖a ℓ‖ * ρ ^ ℓ)) :
    ∑' ℓ, ‖a ℓ‖ * s ^ ℓ ≤ ∑' ℓ, ‖a ℓ‖ * ρ ^ ℓ :=
  Summable.tsum_le_tsum (fun ℓ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs ℓ) (norm_nonneg _))
    (summable_norm_mul_pow_of_le hs0 hs h) h

/-- `|∑ a_ℓ x^ℓ| ≤ ∑ |a_ℓ| ρ^ℓ` for `|x| ≤ ρ`. -/
theorem norm_series_le {a : ℕ → ℂ} {ρ x : ℝ} (hx : |x| ≤ ρ) (h : Summable (fun ℓ => ‖a ℓ‖ * ρ ^ ℓ)) :
    ‖∑' ℓ, a ℓ * (x : ℂ) ^ ℓ‖ ≤ ∑' ℓ, ‖a ℓ‖ * ρ ^ ℓ := by
  have hs : Summable (fun ℓ => ‖a ℓ * (x : ℂ) ^ ℓ‖) := by
    simp_rw [norm_term]
    exact summable_norm_mul_pow_of_le (abs_nonneg x) hx h
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  simp_rw [norm_term]
  exact tsum_norm_mul_pow_le (abs_nonneg x) hx h

/-- Under `LocalTaylor`, `|f(x₀ + x)| ≤ B` for `|x| ≤ ρ`. -/
theorem LocalTaylor.norm_le {x₀ ρ B : ℝ} {f : ℝ → ℂ} {a : ℕ → ℂ} (h : LocalTaylor x₀ ρ B f a) {x : ℝ}
    (hx : |x| ≤ ρ) : ‖f (x₀ + x)‖ ≤ B := by
  rw [h.2.2 x (Set.mem_Icc.mpr (abs_le.mp hx))]
  exact (norm_series_le hx h.1).trans h.2.1

/-- Under `LocalTaylor`, `|f(y)| ≤ B` on `[x₀ − ρ, x₀ + ρ]`. -/
theorem LocalTaylor.norm_le' {x₀ ρ B : ℝ} {f : ℝ → ℂ} {a : ℕ → ℂ} (h : LocalTaylor x₀ ρ B f a) {y : ℝ}
    (hy : y ∈ Set.Icc (x₀ - ρ) (x₀ + ρ)) : ‖f y‖ ≤ B := by
  have h' := h.norm_le (x := y - x₀) (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  rwa [add_sub_cancel] at h'

/-- The tail beyond degree `K`: `|∑ b_ℓ y^ℓ − ∑_{ℓ ≤ K} b_ℓ y^ℓ| ≤ s^{K+1} ∑ |b_ℓ|` for `|y| ≤ s ≤ 1`. -/
theorem norm_tail_le {b : ℕ → ℂ} (hb : Summable (fun ℓ => ‖b ℓ‖)) {y s : ℝ} (hy : |y| ≤ s)
    (hs : s ≤ 1) (K : ℕ) :
    ‖∑' ℓ, b ℓ * (y : ℂ) ^ ℓ - ∑ ℓ ∈ Finset.range (K + 1), b ℓ * (y : ℂ) ^ ℓ‖ ≤
      s ^ (K + 1) * ∑' ℓ, ‖b ℓ‖ := by
  have hs0 : 0 ≤ s := (abs_nonneg y).trans hy
  have hy1 : |y| ≤ 1 := hy.trans hs
  have hsum : Summable (fun ℓ => b ℓ * (y : ℂ) ^ ℓ) :=
    Summable.of_norm_bounded hb (fun ℓ => by
      rw [norm_term]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hy1))
  rw [← hsum.sum_add_tsum_nat_add (K + 1), add_sub_cancel_left]
  have hsn : Summable (fun i => ‖b (i + (K + 1))‖) := (summable_nat_add_iff (K + 1)).mpr hb
  have hterm : ∀ i : ℕ, ‖b (i + (K + 1)) * (y : ℂ) ^ (i + (K + 1))‖ ≤ ‖b (i + (K + 1))‖ * s ^ (K + 1) := by
    intro i
    rw [norm_term]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [pow_add]
    calc |y| ^ i * |y| ^ (K + 1) ≤ 1 * s ^ (K + 1) :=
          mul_le_mul (pow_le_one₀ (abs_nonneg _) hy1) (pow_le_pow_left₀ (abs_nonneg _) hy _)
            (pow_nonneg (abs_nonneg _) _) zero_le_one
      _ = s ^ (K + 1) := one_mul _
  have hsn' : Summable (fun i => ‖b (i + (K + 1))‖ * s ^ (K + 1)) := hsn.mul_right _
  have htail : ∑' i, ‖b (i + (K + 1))‖ ≤ ∑' ℓ, ‖b ℓ‖ := by
    have h := hb.sum_add_tsum_nat_add (K + 1)
    have h0 : 0 ≤ ∑ i ∈ Finset.range (K + 1), ‖b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  calc ‖∑' i, b (i + (K + 1)) * (y : ℂ) ^ (i + (K + 1))‖
      ≤ ∑' i, ‖b (i + (K + 1)) * (y : ℂ) ^ (i + (K + 1))‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsn')
    _ ≤ ∑' i, ‖b (i + (K + 1))‖ * s ^ (K + 1) :=
        Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsn') hsn'
    _ = s ^ (K + 1) * ∑' i, ‖b (i + (K + 1))‖ := by rw [tsum_mul_right, mul_comm]
    _ ≤ s ^ (K + 1) * ∑' ℓ, ‖b ℓ‖ := mul_le_mul_of_nonneg_left htail (pow_nonneg hs0 _)

/-- `LocalTaylor` under `x ↦ s x`: `u ↦ f(s u)` has the series `a_ℓ s^ℓ` at `x₀/s`, radius `ρ/s`, and the
same weight. -/
theorem LocalTaylor.scale {x₀ ρ B s : ℝ} (hs : 0 < s) {f : ℝ → ℂ} {a : ℕ → ℂ}
    (h : LocalTaylor x₀ ρ B f a) :
    LocalTaylor (x₀ / s) (ρ / s) B (fun u => f (s * u)) (fun ℓ => a ℓ * (s : ℂ) ^ ℓ) := by
  have hw : (fun ℓ => ‖a ℓ * (s : ℂ) ^ ℓ‖ * (ρ / s) ^ ℓ) = fun ℓ => ‖a ℓ‖ * ρ ^ ℓ := by
    have hsρ : s * (ρ / s) = ρ := by field_simp
    funext ℓ
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_assoc, ← mul_pow, hsρ]
  refine ⟨by rw [hw]; exact h.1, by rw [hw]; exact h.2.1, ?_⟩
  intro u hu
  have hsu : s * u ∈ Set.Icc (-ρ) ρ := by
    have hsρ : s * (ρ / s) = ρ := by field_simp
    have h1 : s * (-(ρ / s)) ≤ s * u := mul_le_mul_of_nonneg_left hu.1 hs.le
    have h2 : s * u ≤ s * (ρ / s) := mul_le_mul_of_nonneg_left hu.2 hs.le
    rw [mul_neg, hsρ] at h1
    rw [hsρ] at h2
    exact ⟨h1, h2⟩
  have hx : s * (x₀ / s + u) = x₀ + s * u := by
    have hsx : s * (x₀ / s) = x₀ := by field_simp
    rw [mul_add, hsx]
  simp only
  rw [hx, h.2.2 (s * u) hsu]
  refine tsum_congr fun ℓ => ?_
  push_cast
  rw [mul_pow]
  ring

end

end QCertBench.APPROXTAYLOR
