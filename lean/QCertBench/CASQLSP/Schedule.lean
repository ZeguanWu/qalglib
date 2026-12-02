import Mathlib

/-!
# CASQLSP: the schedule of CAS22 (114) at `p = 3/2` and the rotation angle

With `a = √κ − 1 ≥ 0` (so `κ = (a + 1)²`) and `u(t) = 1 + at`, CAS22 (114) at `p = 3/2` is
`f(t) = κ/(κ − 1) · [1 − (1 + t(√κ − 1))⁻²]`, which equals
`sched a t = (a + 1)² t (2 + at) / ((a + 2)(1 + at)²)` (also at `κ = 1`, where it is `f(t) = t`).
It satisfies `1 − f(1 − 1/κ) = u⁻²` (CAS22 (112): the gap bound `Δ₀ = 1 − f + f/κ` is `u⁻²`).

The rotation `R(s)` of (127) has `cos φ = (1 − f)/r`, `sin φ = f/r`, `r = √((1 − f)² + f²)`, for
`φ = angle a t = π/4 + arctan(2f − 1)`.

Proved here: the values at `t = 0, 1`; the first and second differences of `f`
(`sched_diff`, `sched_diff2`); the arctan estimates `arctan_lip`, `arctan_d2`.
-/

namespace QCertBench.CASQLSP

open Real

noncomputable section

/-- CAS22 (114) at `p = 3/2`, written with `a = √κ − 1`. -/
def sched (a t : ℝ) : ℝ := (a + 1) ^ 2 * t * (2 + a * t) / ((a + 2) * (1 + a * t) ^ 2)

/-- `u(t) = 1 + at`, with `Δ₀(t) = u(t)⁻²`. -/
def uu (a t : ℝ) : ℝ := 1 + a * t

/-- The angle of the rotation `R(s)` (127): `π/4 + arctan(2f − 1)`. -/
def angle (a t : ℝ) : ℝ := π / 4 + arctan (2 * sched a t - 1)

/-- `ρ = κ/(√κ + 1) = (a + 1)²/(a + 2)`. -/
def rho (a : ℝ) : ℝ := (a + 1) ^ 2 / (a + 2)

section

variable {a : ℝ} (ha : 0 ≤ a)
include ha

lemma uu_pos {t : ℝ} (ht : 0 ≤ t) : 0 < uu a t := by unfold uu; nlinarith
lemma one_le_uu {t : ℝ} (ht : 0 ≤ t) : 1 ≤ uu a t := by unfold uu; nlinarith
lemma rho_pos : 0 < rho a := by unfold rho; positivity

lemma sched_zero : sched a 0 = 0 := by simp [sched]
lemma sched_one : sched a 1 = 1 := by
  unfold sched
  rw [div_eq_one_iff_eq (by positivity)]; ring

/-- `1 − f(1 − 1/κ) = u⁻²`, CAS22 (112) for the schedule. -/
lemma gap_identity (t : ℝ) (ht : 0 ≤ t) :
    1 - sched a t * (1 - 1 / (a + 1) ^ 2) = 1 / uu a t ^ 2 := by
  have h1 : 0 < a + 1 := by linarith
  have h2 : 0 < a + 2 := by linarith
  have hu := uu_pos ha ht
  unfold sched uu at *
  field_simp
  ring

lemma sched_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sched a t := by
  unfold sched; have := uu_pos ha ht; unfold uu at this; positivity

lemma sched_le_one {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : sched a t ≤ 1 := by
  have hu := uu_pos ha ht
  unfold sched uu at *
  rw [div_le_one (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) (by positivity : (0 : ℝ) ≤ a + 2 + a * t)]

/-- **The first difference of the schedule.** -/
lemma sched_diff (t t' : ℝ) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    sched a t' - sched a t =
      rho a * (t' - t) * (uu a t + uu a t') / (uu a t ^ 2 * uu a t' ^ 2) := by
  have hu := uu_pos ha ht
  have hu' := uu_pos ha ht'
  unfold sched rho uu at *
  field_simp
  ring

/-- **The second difference of the schedule.** -/
lemma sched_diff2 (t h : ℝ) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    sched a (t + 2 * h) - 2 * sched a (t + h) + sched a t =
      -(2 * rho a * a * h ^ 2 * (3 * uu a (t + h) ^ 2 - a ^ 2 * h ^ 2)) /
        (uu a t ^ 2 * uu a (t + h) ^ 2 * uu a (t + 2 * h) ^ 2) := by
  have h0 := uu_pos ha ht
  have h1 := uu_pos ha (by linarith : 0 ≤ t + h)
  have h2 := uu_pos ha (by linarith : 0 ≤ t + 2 * h)
  unfold sched rho uu at *
  field_simp
  ring

end

/-! ## The arctangent -/

lemma abs_inv_one_add_sq_sub_le (t x : ℝ) :
    |1 / (1 + t ^ 2) - 1 / (1 + x ^ 2)| ≤ |t - x| := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  have h2 : 0 < 1 + x ^ 2 := by positivity
  rw [div_sub_div _ _ h1.ne' h2.ne', abs_div, abs_of_pos (mul_pos h1 h2), div_le_iff₀ (mul_pos h1 h2)]
  have e : 1 * (1 + x ^ 2) - (1 + t ^ 2) * 1 = (x - t) * (x + t) := by ring
  rw [e, abs_mul, abs_sub_comm x t]
  have hxt : |x + t| ≤ (1 + t ^ 2) * (1 + x ^ 2) := by
    have := abs_add_le x t
    nlinarith [abs_le.1 (le_refl |x|), sq_abs x, sq_abs t, abs_nonneg x, abs_nonneg t,
      sq_nonneg (|x| - 1), sq_nonneg (|t| - 1), mul_nonneg (sq_nonneg x) (sq_nonneg t)]
  exact mul_le_mul_of_nonneg_left hxt (abs_nonneg _)

/-- `arctan` is `1`-Lipschitz. -/
lemma arctan_lip (x y : ℝ) : |arctan y - arctan x| ≤ |y - x| := by
  have := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := arctan) (f' := fun t => 1 / (1 + t ^ 2)) (C := 1)
    (fun t _ => (hasDerivAt_arctan t).hasDerivWithinAt) (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg t]) (by positivity))
    (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using this

/-- `|arctan y − arctan x − (y − x)/(1 + x²)| ≤ (y − x)²`. -/
lemma arctan_taylor (x y : ℝ) :
    |arctan y - arctan x - (y - x) * (1 / (1 + x ^ 2))| ≤ (y - x) ^ 2 := by
  have hs : Convex ℝ (Set.uIcc x y) := convex_uIcc x y
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => arctan t - t * (1 / (1 + x ^ 2)))
    (f' := fun t => 1 / (1 + t ^ 2) - 1 / (1 + x ^ 2)) (C := |y - x|)
    (fun t _ => ((hasDerivAt_arctan t).sub ((hasDerivAt_id t).mul_const _) |>.congr_deriv
      (by simp)).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      refine (abs_inv_one_add_sq_sub_le t x).trans ?_
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  have e : arctan y - y * (1 / (1 + x ^ 2)) - (arctan x - x * (1 / (1 + x ^ 2))) =
      arctan y - arctan x - (y - x) * (1 / (1 + x ^ 2)) := by ring
  rw [e] at this
  calc _ ≤ |y - x| * |y - x| := this
    _ = (y - x) ^ 2 := by rw [← sq, sq_abs]

/-- **The second difference of `arctan`.** -/
lemma arctan_d2 (x₀ x₁ x₂ : ℝ) :
    |arctan x₂ - 2 * arctan x₁ + arctan x₀| ≤
      |x₂ - 2 * x₁ + x₀| + (x₂ - x₁) ^ 2 + (x₀ - x₁) ^ 2 := by
  have h2 := arctan_taylor x₁ x₂
  have h0 := arctan_taylor x₁ x₀
  set d := 1 / (1 + x₁ ^ 2) with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg x₁]) (by positivity)
  have e : arctan x₂ - 2 * arctan x₁ + arctan x₀ =
      (arctan x₂ - arctan x₁ - (x₂ - x₁) * d) + (arctan x₀ - arctan x₁ - (x₀ - x₁) * d) +
        (x₂ - 2 * x₁ + x₀) * d := by ring
  rw [e]
  have h3 : |(x₂ - 2 * x₁ + x₀) * d| ≤ |x₂ - 2 * x₁ + x₀| := by
    rw [abs_mul, abs_of_pos hd0]; exact mul_le_of_le_one_right (abs_nonneg _) hd1
  calc _ ≤ |arctan x₂ - arctan x₁ - (x₂ - x₁) * d| + |arctan x₀ - arctan x₁ - (x₀ - x₁) * d| +
        |(x₂ - 2 * x₁ + x₀) * d| := abs_add_three _ _ _
    _ ≤ _ := by linarith

end

end QCertBench.CASQLSP
