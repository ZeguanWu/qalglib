import QCertBench.TAYLORSIM.Statement
import QCertBench.DYSONTRUNC.Tail
import QCertBench.DYSONSIM.Params

/-!
# TAYLORSIM: the parameters, BCCKS15 (4), (18), (19), (22)

* `numSeg_*`, `stepError_*`: `r = ⌈T/ln 2⌉` and `δ = ε/(28r)`;
* `order_facts`: `K = order T ε` has `K ≥ 1` and `∑_{k>K} x^k/k! ≤ δ` for `0 ≤ x ≤ ln 2` (DYSONTRUNC's tail bound);
* `eq19`: the claim `Eq19`;
* `orderBound`, `queryBound`, `qubitBound`: the printed `O(·)`, with explicit constants.
-/

namespace QCertBench.TAYLORSIM

open Real
open scoped Nat

noncomputable section

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this ⊢
  linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  have := Real.log_two_lt_d9
  norm_num at this ⊢
  linarith

/-! ## Segments and the error budget -/

lemma numSeg_pos {T : ℝ} (hT : 0 < T) : 1 ≤ numSeg T :=
  Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (div_pos hT log_two_pos')))

lemma le_numSeg (T : ℝ) : T / Real.log 2 ≤ numSeg T :=
  Nat.le_ceil _

lemma numSeg_lt {T : ℝ} (hT : 0 ≤ T) : (numSeg T : ℝ) < T / Real.log 2 + 1 :=
  Nat.ceil_lt_add_one (div_nonneg hT log_two_pos'.le)

/-- `r ≤ 4T` for `T ≥ ln 2`. -/
lemma numSeg_le_four {T : ℝ} (hT : Real.log 2 ≤ T) : (numSeg T : ℝ) ≤ 4 * T := by
  have h1 := numSeg_lt (log_two_pos'.le.trans hT)
  have h2 : 1 ≤ T / Real.log 2 := (one_le_div log_two_pos').2 hT
  have h3 : T / Real.log 2 ≤ 2 * T := by
    rw [div_le_iff₀ log_two_pos']
    nlinarith [half_lt_log_two]
  linarith

lemma le_numSeg_self {T : ℝ} (hT : 0 ≤ T) : T ≤ numSeg T := by
  refine le_trans ?_ (le_numSeg T)
  rw [le_div_iff₀ log_two_pos']
  nlinarith [log_two_lt_one]

lemma stepError_eq {T : ℝ} (hT : 0 < T) (ε : ℝ) : stepError T ε = ε / (28 * numSeg T) := by
  rw [stepError, max_eq_left (by exact_mod_cast numSeg_pos hT)]

lemma stepError_pos (T : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < stepError T ε := by
  rw [stepError]
  have : (0 : ℝ) < max (numSeg T : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  positivity

/-- `r · 28δ = ε` when `r ≥ 1`. -/
lemma numSeg_mul_stepError {T : ℝ} (hT : 0 < T) (ε : ℝ) :
    (numSeg T : ℝ) * (28 * stepError T ε) = ε := by
  rw [stepError_eq hT]
  have : (0 : ℝ) < numSeg T := by exact_mod_cast numSeg_pos hT
  field_simp

/-- The argument of `correctedK` in `order`. -/
def epsK (T ε : ℝ) : ℝ :=
  min (2 * stepError T ε) ((2 : ℝ) ^ (1 - Real.exp 1))

lemma epsK_pos (T : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < epsK T ε :=
  lt_min (by linarith [stepError_pos T hε]) (by positivity)

lemma epsK_le (T ε : ℝ) : epsK T ε ≤ (2 : ℝ) ^ (1 - Real.exp 1) :=
  min_le_right _ _

lemma order_eq (T ε : ℝ) : order T ε = DYSONTRUNC.correctedK (epsK T ε) :=
  rfl

/-- **The choice of `K`**: `K ≥ 1` and `∑_{k>K} x^k/k! ≤ δ` for `0 ≤ x ≤ ln 2`. -/
theorem order_facts (T : ℝ) {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (hx2 : x ≤ Real.log 2) :
    1 ≤ order T ε ∧ DYSONTRUNC.expTail (order T ε + 1) x ≤ stepError T ε := by
  obtain ⟨h1, h2⟩ := DYSONTRUNC.expTail_correctedK_le (epsK_pos T hε) (epsK_le T ε) hx hx2
  refine ⟨h1, h2.trans ?_⟩
  have := min_le_left (2 * stepError T ε) ((2 : ℝ) ^ (1 - Real.exp 1))
  rw [epsK]
  linarith

/-- **The claim `Eq19`.** -/
theorem eq19 : Eq19 := by
  intro T ε hT hε
  have hr : (0 : ℝ) < numSeg T := by exact_mod_cast numSeg_pos hT
  obtain ⟨-, h⟩ := order_facts T hε log_two_pos'.le le_rfl
  have hδ : stepError T ε ≤ ε / numSeg T := by
    rw [stepError_eq hT]
    exact div_le_div_of_nonneg_left hε.le hr (by linarith)
  have htail : DYSONTRUNC.expTail (order T ε + 1) (Real.log 2) ≤ ε / numSeg T := h.trans hδ
  refine ⟨?_, ?_⟩
  · rw [(DYSONTRUNC.hasSum_expTail (order T ε + 1) (Real.log 2)).tsum_eq]
    exact htail
  · have he : ∑ k ∈ Finset.range (order T ε + 1), Real.log 2 ^ k / (k ! : ℝ) =
        2 - DYSONTRUNC.expTail (order T ε + 1) (Real.log 2) := by
      rw [DYSONTRUNC.expTail, Real.exp_log (by norm_num)]
      ring
    rw [he, show (2 : ℝ) - DYSONTRUNC.expTail (order T ε + 1) (Real.log 2) - 2 =
        -DYSONTRUNC.expTail (order T ε + 1) (Real.log 2) by ring, abs_neg,
      abs_of_nonneg (DYSONTRUNC.expTail_nonneg _ log_two_pos'.le)]
    exact htail

/-! ## The `O(·)` -/

/-- `x / log x ≥ e` for `x > 1`. -/
lemma exp_one_le_div_log {x : ℝ} (hx : 1 < x) : Real.exp 1 ≤ x / Real.log x := by
  have hlx := Real.log_pos hx
  rw [le_div_iff₀ hlx]
  have h := Real.log_le_sub_one_of_pos (show 0 < x / Real.exp 1 by positivity)
  rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h
  have h2 : Real.log x ≤ x / Real.exp 1 := by linarith
  have h3 := (le_div_iff₀ (Real.exp_pos 1)).1 h2
  linarith [mul_comm (Real.log x) (Real.exp 1)]

/-- `correctedK ε' ≤ 2 log(2/ε') / log x` for `1 < x ≤ log(2/ε')/ln 2`. -/
lemma correctedK_le_div {ε' x : ℝ} (h0 : 0 < ε') (h1 : ε' ≤ (2 : ℝ) ^ (1 - Real.exp 1)) (hx : 1 < x)
    (hxL : x ≤ Real.log (2 / ε') / Real.log 2) :
    (DYSONTRUNC.correctedK ε' : ℝ) ≤ 2 * Real.log (2 / ε') / Real.log x := by
  have hlog2 := log_two_pos'
  set L := Real.log (2 / ε') with hLdef
  have hLge := DYSONTRUNC.log_two_div_ge h0 h1
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hLge
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hv : Real.log x ≤ Real.log (L / Real.log 2) := Real.log_le_log (by linarith) hxL
  have hv0 : 0 < Real.log (L / Real.log 2) := lt_of_lt_of_le hlx hv
  set w := 2 * L / Real.log (L / Real.log 2) with hw
  have hw0 : 0 ≤ w := by positivity
  have hK : (DYSONTRUNC.correctedK ε' : ℝ) ≤ w := by
    show (⌈-1 + w⌉₊ : ℝ) ≤ w
    by_cases h : 0 ≤ -1 + w
    · have := Nat.ceil_lt_add_one h
      linarith
    · rw [Nat.ceil_eq_zero.2 (by linarith)]
      simpa using hw0
  exact hK.trans (div_le_div_of_nonneg_left (by positivity) hlx hv)

/-- `correctedK(2^{1−e}) ≤ 2e`. -/
lemma correctedK_floor_le : (DYSONTRUNC.correctedK ((2 : ℝ) ^ (1 - Real.exp 1)) : ℝ) ≤ 2 * Real.exp 1 := by
  have hlog2 := log_two_pos'
  have h0 : (0 : ℝ) < (2 : ℝ) ^ (1 - Real.exp 1) := by positivity
  have hL : Real.log (2 / (2 : ℝ) ^ (1 - Real.exp 1)) = Real.exp 1 * Real.log 2 := by
    rw [Real.log_div (by norm_num) h0.ne', Real.log_rpow (by norm_num)]
    ring
  have hv : Real.log (Real.log (2 / (2 : ℝ) ^ (1 - Real.exp 1)) / Real.log 2) = 1 := by
    rw [hL, mul_div_assoc, div_self hlog2.ne', mul_one, Real.log_exp]
  show (⌈-1 + 2 * Real.log (2 / (2 : ℝ) ^ (1 - Real.exp 1)) /
      Real.log (Real.log (2 / (2 : ℝ) ^ (1 - Real.exp 1)) / Real.log 2)⌉₊ : ℝ) ≤ 2 * Real.exp 1
  rw [hv, div_one, hL]
  have he := Real.exp_pos 1
  have h2 : 0 ≤ -1 + 2 * (Real.exp 1 * Real.log 2) := by nlinarith [half_lt_log_two, Real.add_one_le_exp (1 : ℝ)]
  have := Nat.ceil_lt_add_one h2
  nlinarith [log_two_lt_one]

/-- The core of (18) and (4): with `1 < x ≤ log(28r/ε) ≤ c + x`, `K ≤ 2(1 + c)·x/log x`. -/
lemma order_le_of {T ε x c : ℝ} (hT : 0 < T) (hε : 0 < ε) (hx : 1 < x) (hc : 0 ≤ c)
    (hlo : x ≤ Real.log (28 * numSeg T / ε)) (hhi : Real.log (28 * numSeg T / ε) ≤ c + x) :
    (order T ε : ℝ) ≤ 2 * (1 + c) * (x / Real.log x) := by
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hxe := exp_one_le_div_log hx
  have hr : (0 : ℝ) < numSeg T := by exact_mod_cast numSeg_pos hT
  rw [order_eq, epsK]
  by_cases hcase : 2 * stepError T ε ≤ (2 : ℝ) ^ (1 - Real.exp 1)
  · rw [min_eq_left hcase]
    have hL : Real.log (2 / (2 * stepError T ε)) = Real.log (28 * numSeg T / ε) := by
      rw [stepError_eq hT]
      congr 1
      field_simp
    have h2 := correctedK_le_div (by linarith [stepError_pos T hε]) hcase hx (by
      rw [hL, le_div_iff₀ log_two_pos']
      nlinarith [log_two_lt_one, log_two_pos'])
    rw [hL] at h2
    refine h2.trans ?_
    have h3 : 2 * Real.log (28 * numSeg T / ε) / Real.log x ≤ 2 * (c + x) / Real.log x :=
      div_le_div_of_nonneg_right (by linarith) hlx.le
    have h4 : 2 * (c + x) / Real.log x ≤ 2 * (1 + c) * (x / Real.log x) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) hlx.le
    linarith
  · rw [min_eq_right (le_of_lt (not_le.1 hcase))]
    refine correctedK_floor_le.trans ?_
    have : 2 * Real.exp 1 ≤ 2 * (1 + c) * Real.exp 1 := by nlinarith [Real.exp_pos 1]
    refine this.trans ?_
    gcongr

/-- The constant of (18). -/
def cK : ℝ := 2 * (1 + Real.log 112)

lemma cK_pos : 0 < cK := by
  have : 0 < Real.log 112 := Real.log_pos (by norm_num)
  rw [cK]
  positivity

/-- (18) in the form used for the other bounds. -/
lemma order_le_T {T ε : ℝ} (hT : Real.log 2 ≤ T) (hε : 0 < ε) (hTε : Real.exp 1 * ε < T) :
    (order T ε : ℝ) ≤ cK * (Real.log (T / ε) / Real.log (Real.log (T / ε))) := by
  have hT0 : 0 < T := log_two_pos'.trans_le hT
  have hr : (0 : ℝ) < numSeg T := by exact_mod_cast numSeg_pos hT0
  have hx : 1 < Real.log (T / ε) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hε]
    exact hTε
  refine order_le_of hT0 hε hx (Real.log_nonneg (by norm_num)) ?_ ?_
  · refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff_of_pos_right hε]
    nlinarith [le_numSeg_self hT0.le]
  · rw [← Real.log_mul (by norm_num) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hε]
    nlinarith [numSeg_le_four hT]

/-- **BCCKS15 (18) and (4)**, the claim `OrderBound`. -/
theorem orderBound : OrderBound := by
  refine ⟨cK, cK_pos, fun T ε hε => ⟨fun hT hTε => order_le_T hT hε hTε, fun hT hrε => ?_⟩⟩
  have hr : (0 : ℝ) < numSeg T := by exact_mod_cast numSeg_pos hT
  have hx : 1 < Real.log (numSeg T / ε) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hε]
    exact hrε
  refine order_le_of hT hε hx (Real.log_nonneg (by norm_num)) ?_ ?_
  · refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff_of_pos_right hε]
    linarith
  · rw [← Real.log_mul (by norm_num) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hε]
    nlinarith

/-- **The block's `O(T log(T/ε)/log log(T/ε))` uses**, the claim `QueryBound`. -/
theorem queryBound : QueryBound := by
  refine ⟨12 * cK, by linarith [cK_pos], fun T ε hT hε hTε => ?_⟩
  have hT0 : 0 < T := log_two_pos'.trans_le hT
  have hx : 1 < Real.log (T / ε) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hε]
    exact hTε
  have hq : 0 < Real.log (T / ε) / Real.log (Real.log (T / ε)) :=
    div_pos (by linarith) (Real.log_pos hx)
  have hK := order_le_T hT hε hTε
  have hr := numSeg_le_four hT
  have hK0 : (0 : ℝ) ≤ order T ε := Nat.cast_nonneg _
  push_cast
  have hc := cK_pos
  have h1 : 3 * (order T ε : ℝ) * numSeg T ≤
      3 * (cK * (Real.log (T / ε) / Real.log (Real.log (T / ε)))) * (4 * T) :=
    mul_le_mul (by linarith) hr (Nat.cast_nonneg _) (by positivity)
  calc 3 * (order T ε : ℝ) * numSeg T
      ≤ 3 * (cK * (Real.log (T / ε) / Real.log (Real.log (T / ε)))) * (4 * T) := h1
    _ = 12 * cK * T * (Real.log (T / ε) / Real.log (Real.log (T / ε))) := by ring

/-- **BCCKS15 (22)**, read with `log₂ L + 1`, the claim `QubitBound`. -/
theorem qubitBound : QubitBound := by
  refine ⟨3 * cK, by linarith [cK_pos], fun L T ε hL hT hε hTε => ?_⟩
  have hx : 1 < Real.log (T / ε) := by
    rw [Real.lt_log_iff_exp_lt (div_pos (by linarith [log_two_pos']) hε), lt_div_iff₀ hε]
    exact hTε
  have hq : 0 < Real.log (T / ε) / Real.log (Real.log (T / ε)) :=
    div_pos (by linarith) (Real.log_pos hx)
  have hK := order_le_T hT hε hTε
  have hK1 : (1 : ℝ) ≤ order T ε := by
    exact_mod_cast (order_facts T hε le_rfl log_two_pos'.le).1
  have hclog : (Nat.clog 2 L : ℝ) ≤ Real.logb 2 L + 1 := by
    have := DYSONSIM.clog_sub_one_le hL
    linarith
  have hlogb : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by exact_mod_cast hL)
  have h1 : (ancillas L (order T ε) : ℝ) ≤ 3 * (order T ε : ℝ) * (Real.logb 2 L + 1) := by
    rw [ancillas]
    push_cast
    nlinarith
  calc (ancillas L (order T ε) : ℝ) ≤ 3 * (order T ε : ℝ) * (Real.logb 2 L + 1) := h1
    _ ≤ 3 * (cK * (Real.log (T / ε) / Real.log (Real.log (T / ε)))) * (Real.logb 2 L + 1) := by
      gcongr
    _ = 3 * cK * (Real.logb 2 L + 1) * (Real.log (T / ε) / Real.log (Real.log (T / ε))) := by ring

end

end QCertBench.TAYLORSIM
