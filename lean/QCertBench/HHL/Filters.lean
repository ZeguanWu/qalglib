import QCertBench.HHL.Statement

/-!
# HHL: the filters (A3)

With `κ' = 2κ`, the middle argument of (A3) is `θ(λ) = π/2 · (λ − 1/2κ)/(1/κ − 1/2κ) = πκλ − π/2`
(`midArg_eq`), in `[0, π/2]` on `[1/2κ, 1/κ]`. On that closed interval `f = ½ sin θ`, `g = ½ cos θ`
(`filter_mid`, including the end `λ = 1/κ`, where both formulas give `f = 1/2`, `g = 0`).
-/

namespace QCertBench.HHL

open Matrix QCertBench.CIRCUIT

noncomputable section

/-- The middle argument of (A3) with `κ' = 2κ`. -/
abbrev midArg (κ x : ℝ) : ℝ := Real.pi / 2 * ((x - 1 / (2 * κ)) / (1 / κ - 1 / (2 * κ)))

lemma midArg_eq {κ : ℝ} (hκ : 0 < κ) (x : ℝ) : midArg κ x = Real.pi * κ * x - Real.pi / 2 := by
  have h : (1 / κ - 1 / (2 * κ)) = 1 / (2 * κ) := by field_simp; ring
  rw [midArg, h]
  field_simp

lemma midArg_nonneg {κ x : ℝ} (hκ : 0 < κ) (hx : 1 / (2 * κ) ≤ x) : 0 ≤ midArg κ x := by
  rw [midArg_eq hκ]
  have : 1 / 2 ≤ κ * x := by
    rw [div_le_iff₀ (by positivity)] at hx
    linarith
  nlinarith [Real.pi_pos]

lemma midArg_le {κ x : ℝ} (hκ : 0 < κ) (hx : x ≤ 1 / κ) : midArg κ x ≤ Real.pi / 2 := by
  rw [midArg_eq hκ]
  have : κ * x ≤ 1 := by
    rw [le_div_iff₀ hκ] at hx
    linarith
  nlinarith [Real.pi_pos]

lemma midArg_top {κ : ℝ} (hκ : 0 < κ) : midArg κ (1 / κ) = Real.pi / 2 := by
  rw [midArg_eq hκ]
  field_simp
  ring

lemma midArg_bot (κ : ℝ) : midArg κ (1 / (2 * κ)) = 0 := by
  simp [midArg]

lemma half_lt {κ : ℝ} (hκ : 0 < κ) : 1 / (2 * κ) < 1 / κ := by
  rw [div_lt_div_iff₀ (by positivity) hκ]
  linarith

lemma filter_high {κ x : ℝ} (hx : 1 / κ ≤ x) :
    filterF κ x = 1 / (2 * κ * x) ∧ filterG κ x = 0 := by
  constructor
  · rw [filterF, ite_eq_left hx]
  · rw [filterG, ite_eq_left hx]

lemma filter_low {κ x : ℝ} (hκ : 0 < κ) (hx : x < 1 / (2 * κ)) :
    filterF κ x = 0 ∧ filterG κ x = 1 / 2 := by
  have h1 : ¬ (1 / κ ≤ x) := fun h => by linarith [half_lt hκ]
  have h2 : ¬ (1 / (2 * κ) ≤ x) := not_le.2 hx
  constructor
  · rw [filterF, ite_eq_right h1, ite_eq_right h2]
  · rw [filterG, ite_eq_right h1, ite_eq_right h2]

/-- On the closed interval `[1/2κ, 1/κ]`: `f = ½ sin θ`, `g = ½ cos θ`. -/
lemma filter_mid {κ x : ℝ} (hκ : 0 < κ) (h1 : 1 / (2 * κ) ≤ x) (h2 : x ≤ 1 / κ) :
    filterF κ x = 1 / 2 * Real.sin (midArg κ x) ∧ filterG κ x = 1 / 2 * Real.cos (midArg κ x) := by
  rcases h2.lt_or_eq with h2 | h2
  · have h1' : ¬ (1 / κ ≤ x) := not_le.2 h2
    constructor
    · rw [filterF, ite_eq_right h1', ite_eq_left h1]
    · rw [filterG, ite_eq_right h1', ite_eq_left h1]
  · subst h2
    rw [(filter_high le_rfl).1, (filter_high le_rfl).2, midArg_top hκ, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    constructor
    · field_simp
    · ring

lemma filterF_cont {κ : ℝ} (hκ : 0 < κ) : Continuous (filterF κ) := by
  have hmid : Continuous fun x => if 1 / (2 * κ) ≤ x then 1 / 2 * Real.sin (midArg κ x) else (0 : ℝ) := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
    intro x hx
    rw [← hx, midArg_bot κ, Real.sin_zero, mul_zero]
  have heq : filterF κ = fun x => if 1 / κ ≤ x then 1 / (2 * κ * x) else
      (if 1 / (2 * κ) ≤ x then 1 / 2 * Real.sin (midArg κ x) else 0) := by
    funext x
    rfl
  rw [heq]
  refine continuous_if_le continuous_const continuous_id ?_ hmid.continuousOn ?_
  · refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => ?_
    have : 0 < x := lt_of_lt_of_le (by positivity) (show 1 / κ ≤ x from hx)
    positivity
  · intro x hx
    rw [← hx, ite_eq_left (half_lt hκ).le, midArg_top hκ, Real.sin_pi_div_two]
    field_simp

lemma filterG_cont {κ : ℝ} (hκ : 0 < κ) : Continuous (filterG κ) := by
  have hmid : Continuous fun x => if 1 / (2 * κ) ≤ x then 1 / 2 * Real.cos (midArg κ x) else (1 / 2 : ℝ) := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
    intro x hx
    rw [← hx, midArg_bot κ, Real.cos_zero, mul_one]
  have heq : filterG κ = fun x => if 1 / κ ≤ x then (0 : ℝ) else
      (if 1 / (2 * κ) ≤ x then 1 / 2 * Real.cos (midArg κ x) else 1 / 2) := by
    funext x
    rfl
  rw [heq]
  refine continuous_if_le continuous_const continuous_id continuousOn_const hmid.continuousOn ?_
  intro x hx
  rw [← hx, ite_eq_left (half_lt hκ).le, midArg_top hκ, Real.cos_pi_div_two, mul_zero]

/-- `0 ≤ f`, `0 ≤ g`, and `f ≤ 1/2`, `g ≤ 1/2`. -/
lemma filter_bounds {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    0 ≤ filterF κ x ∧ 0 ≤ filterG κ x ∧ filterF κ x ≤ 1 / 2 ∧ filterG κ x ≤ 1 / 2 := by
  rcases lt_or_ge x (1 / (2 * κ)) with h1 | h1
  · rw [(filter_low hκ h1).1, (filter_low hκ h1).2]
    norm_num
  rcases le_or_gt x (1 / κ) with h2 | h2
  · rw [(filter_mid hκ h1 h2).1, (filter_mid hκ h1 h2).2]
    have a0 := midArg_nonneg hκ h1
    have a1 := midArg_le hκ h2
    have s0 : 0 ≤ Real.sin (midArg κ x) := Real.sin_nonneg_of_nonneg_of_le_pi a0 (by linarith [Real.pi_pos])
    have c0 : 0 ≤ Real.cos (midArg κ x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], a1⟩
    refine ⟨by positivity, by positivity, ?_, ?_⟩
    · nlinarith [Real.sin_le_one (midArg κ x)]
    · nlinarith [Real.cos_le_one (midArg κ x)]
  · rw [(filter_high h2.le).1, (filter_high h2.le).2]
    have hx : 0 < x := lt_of_lt_of_le (by positivity) h2.le
    have : 1 ≤ κ * x := by
      rw [div_lt_iff₀ hκ] at h2
      linarith
    refine ⟨by positivity, le_rfl, ?_, by norm_num⟩
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

lemma filter_sq_quarter {κ x : ℝ} (hκ : 0 < κ) (hx : x < 1 / κ) :
    filterF κ x ^ 2 + filterG κ x ^ 2 = 1 / 4 := by
  rcases lt_or_ge x (1 / (2 * κ)) with h1 | h1
  · rw [(filter_low hκ h1).1, (filter_low hκ h1).2]
    norm_num
  · rw [(filter_mid hκ h1 hx.le).1, (filter_mid hκ h1 hx.le).2]
    nlinarith [Real.sin_sq_add_cos_sq (midArg κ x)]

lemma filter_sq_le_quarter {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    filterF κ x ^ 2 + filterG κ x ^ 2 ≤ 1 / 4 := by
  rcases lt_or_ge x (1 / κ) with h | h
  · exact (filter_sq_quarter hκ h).le
  · rw [(filter_high h).1, (filter_high h).2]
    have b := filter_bounds hκ x
    rw [(filter_high h).1] at b
    nlinarith [b.1, b.2.2.1]

/-- The components of `|h(λ)⟩`. -/
lemma flagState_apply (κ x : ℝ) :
    flagState κ x nothing = ((Real.sqrt (1 - filterF κ x ^ 2 - filterG κ x ^ 2) : ℝ) : ℂ) ∧
    flagState κ x well = ((filterF κ x : ℝ) : ℂ) ∧ flagState κ x ill = ((filterG κ x : ℝ) : ℂ) := by
  refine ⟨rfl, rfl, rfl⟩

/-- The `nothing` amplitude `√(1 − f² − g²)`. -/
abbrev nothingAmp (κ x : ℝ) : ℝ := Real.sqrt (1 - filterF κ x ^ 2 - filterG κ x ^ 2)

lemma nothingAmp_sq {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    nothingAmp κ x ^ 2 = 1 - filterF κ x ^ 2 - filterG κ x ^ 2 :=
  Real.sq_sqrt (by linarith [filter_sq_le_quarter hκ x])

lemma nothingAmp_ge {κ : ℝ} (hκ : 0 < κ) (x : ℝ) : Real.sqrt 3 / 2 ≤ nothingAmp κ x := by
  rw [show Real.sqrt 3 / 2 = Real.sqrt (3 / 4) by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
  exact Real.sqrt_le_sqrt (by linarith [filter_sq_le_quarter hκ x])

lemma flagState_norm_eq_one {κ : ℝ} (hκ : 0 < κ) (x : ℝ) : ‖flagState κ x‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [flagState, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  rw [nothingAmp_sq hκ]
  ring

/-- **The claim `Filters`.** -/
theorem filters : Filters := by
  intro κ hκ
  refine ⟨filterF_cont hκ, filterG_cont hκ, fun x hx => filter_high hx, fun x hx => ?_,
    fun x => ?_, fun x hx => filter_sq_quarter hκ hx, flagState_norm_eq_one hκ⟩
  · rcases hx.lt_or_eq with h | h
    · exact filter_low hκ h
    · subst h
      rw [(filter_mid hκ le_rfl (half_lt hκ).le).1, (filter_mid hκ le_rfl (half_lt hκ).le).2,
        midArg_bot κ, Real.sin_zero, Real.cos_zero]
      norm_num
  · have b := filter_bounds hκ x
    exact ⟨b.1, b.2.1, by linarith [filter_sq_le_quarter hκ x]⟩

end

end QCertBench.HHL
