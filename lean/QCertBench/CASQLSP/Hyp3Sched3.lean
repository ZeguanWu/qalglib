import QCertBench.CASQLSP.Hyp3Sched2

/-!
# CASQLSP: `Hyp3` for the walk along the schedule (second differences, gaps, `large`)
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.QSP (anc)
open scoped Matrix.Norms.L2Operator

noncomputable section

section Real

variable {a : ℝ} (ha : 0 ≤ a)
include ha

lemma c2s_step {T : ℕ} (hT : 0 < T) (j : ℕ) :
    2 * |angle a (tj T (j + 2)) - 2 * angle a (tj T (j + 1)) + angle a (tj T j)| +
      3 * ((angle a (tj T (j + 2)) - angle a (tj T (j + 1))) ^ 2 +
        (angle a (tj T (j + 1)) - angle a (tj T j)) ^ 2) ≤ c2s a T j / (T : ℝ) ^ 2 := by
  rw [tj_succ2 hT, tj_succ hT]
  set t := tj T j
  set h : ℝ := 1 / T
  have ht := tj_nonneg T j
  have hh : (0 : ℝ) ≤ h := by positivity
  have hr := rho_pos ha
  have hu := uu_pos ha ht
  have hu1 := one_le_uu ha ht
  have e2 : t + 2 * h = (t + h) + h := by ring
  have d2 := angle_d2_le a t (t + h) (t + 2 * h)
  have dd := sched_d2_le ha ht hh
  have s1 := sched_step_le ha (by linarith : 0 ≤ t + h) hh
  have s0 := sched_step_le ha ht hh
  have n1 := sched_step_nonneg ha (by linarith : 0 ≤ t + h) hh
  have n0 := sched_step_nonneg ha ht hh
  rw [← e2] at s1 n1
  have a1 := angle_diff_le a (t + h) (t + 2 * h)
  have a0 := angle_diff_le a t (t + h)
  rw [abs_of_nonneg n1] at a1
  rw [abs_of_nonneg n0] at a0
  have hmono : uu a t ≤ uu a (t + h) := uu_mono ha (by linarith)
  have s1' : sched a (t + 2 * h) - sched a (t + h) ≤ 2 * rho a * h / uu a t ^ 3 := by
    refine s1.trans ?_
    gcongr
  set B := 2 * rho a * h / uu a t ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  -- squares of the angle steps
  have q1 : (angle a (t + 2 * h) - angle a (t + h)) ^ 2 ≤ 4 * B ^ 2 := by
    have : |angle a (t + 2 * h) - angle a (t + h)| ≤ 2 * B := by linarith
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at this; nlinarith
  have q0 : (angle a (t + h) - angle a t) ^ 2 ≤ 4 * B ^ 2 := by
    have : |angle a (t + h) - angle a t| ≤ 2 * B := by linarith
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs] at this; nlinarith
  have f1 : (sched a (t + 2 * h) - sched a (t + h)) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ n1 s1' 2
  have f0 : (sched a (t + h) - sched a t) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ n0 s0 2
  have hB2 : B ^ 2 ≤ 4 * rho a ^ 2 * h ^ 2 / uu a t ^ 4 := by
    rw [hB, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hu6 : uu a t ^ 4 ≤ (uu a t ^ 3) ^ 2 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hu1 (by norm_num)
    calc (2 * rho a * h) ^ 2 * uu a t ^ 4 = 4 * rho a ^ 2 * h ^ 2 * uu a t ^ 4 := by ring
      _ ≤ 4 * rho a ^ 2 * h ^ 2 * (uu a t ^ 3) ^ 2 :=
        mul_le_mul_of_nonneg_left hu6 (by positivity)
  have e : c2s a T j / (T : ℝ) ^ 2 = (24 * rho a * a + 160 * rho a ^ 2) * h ^ 2 / uu a t ^ 4 := by
    unfold c2s; simp only [h]; ring
  rw [e]
  have hD : 6 * rho a * a * h ^ 2 / uu a t ^ 4 = 6 * rho a * a * h ^ 2 / uu a t ^ 4 := rfl
  have key : (24 * rho a * a + 160 * rho a ^ 2) * h ^ 2 / uu a t ^ 4 =
      4 * (6 * rho a * a * h ^ 2 / uu a t ^ 4) + 40 * (4 * rho a ^ 2 * h ^ 2 / uu a t ^ 4) := by ring
  rw [key]
  nlinarith [d2, dd, q1, q0, f1, f0, hB2]

/-- The gap per step: `1/(2u(t)²) ≤ |μ|` for every nonzero eigenvalue `μ` of `H(t)`. -/
lemma step_gap {n : ℕ} {A P : Op n} (hA : IsUnit A) (hAinv : ‖A⁻¹‖ ≤ (a + 1) ^ 2)
    (hP : P * P = P) (hPh : Pᴴ = P) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {μ : ℝ} (hμ : μ ≠ 0)
    {v : State (1 + (1 + n))} (hv : v ≠ 0) (h : act (Htil (angle a t) A P) v = (μ : ℂ) • v) :
    1 / (2 * uu a t ^ 2) ≤ |μ| := by
  have hκ0 : 0 < (a + 1) ^ 2 := by positivity
  have g1 := gap_Htil (angle a t) hA hκ0 hAinv hP hPh hμ hv h
  have g2 := angle_gap ha ht ht1
  have hsq : (1 / (2 * uu a t ^ 2)) ^ 2 ≤ |μ| ^ 2 := by
    rw [sq_abs]
    have : (1 / (2 * uu a t ^ 2)) ^ 2 = 1 / (4 * uu a t ^ 4) := by ring
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) (by norm_num)).1 hsq

end Real

end

end QCertBench.CASQLSP
