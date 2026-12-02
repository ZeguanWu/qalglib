import QCertBench.AGGWSDP.Bullets

/-!
# AGGWSDP: angles and the region `G` in the plane

The geometry behind AGGW17 Lemma 16 (pp. 24–25, Figures 1–2), with points of the plane as complex numbers.

* `G` is the cone `g + C` at the corner `g = (α/r, c'/r)`, with `C = {w : L₂ × w ≥ 0, w × L₁ ≥ 0}` the angle from
  the edge `L₂` counterclockwise to the edge `L₁` (`inGTest_iff_mem`, cases (a), (b), (d) of Figure 1, `r > 0`).
* For `w ≠ 0`, `w × L₁` and `L₂ × w` are `‖·‖ sin` of counterclockwise angles (`cross_eq`), and angles add mod `2π`
  (`ccw_add`). With `φ = ∠(L₂, L₁) ∈ (0, π)` and `a = ∠(L₁, w)`: `w ∈ C` iff `a = 0` or `a ≥ 2π − φ`
  (`ccw_of_inCone`, `ccw_of_not_inCone`), and for `w ∉ C`, `∠(w, L₂) = 2π − φ − a` (`ccw_key2`).
* **The crossing criterion** for two points `w_j, w_k ∉ C`: some point of the segment `[w_j, w_k]` is in `C` iff
  `|a_j − a_k| ≥ π`. If `a_j + π ≤ a_k`, the point of the segment on the line of `L₁` is in `C` (`inCone_of_wide`);
  conversely, if `|a_j − a_k| < π`, a direction `μ` between the two angles separates the segment from `C`
  (`wide_of_inCone`). This is the reading of Figure 2's test recorded in `ITEM.md`, R6.
-/

namespace QCertBench.AGGWSDP

open Real

noncomputable section

/-- The dot product `a · b`. -/
def dot (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

/-- The cone `C = {w : u₂ × w ≥ 0, w × u₁ ≥ 0}` with apex `0`. -/
def InCone (u2 u1 w : ℂ) : Prop := 0 ≤ cross u2 w ∧ 0 ≤ cross w u1

lemma cross_swap (a b : ℂ) : cross a b = -cross b a := by
  simp only [cross]
  ring

lemma cross_combo (u v w : ℂ) (s t : ℝ) :
    cross u ((s : ℂ) * v + (t : ℂ) * w) = s * cross u v + t * cross u w := by
  simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

lemma dot_combo (u v w : ℂ) (s t : ℝ) :
    dot u ((s : ℂ) * v + (t : ℂ) * w) = s * dot u v + t * dot u w := by
  simp only [dot, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

lemma ne_zero_of_not_inCone {u2 u1 w : ℂ} (h : ¬ InCone u2 u1 w) : w ≠ 0 := by
  rintro rfl
  exact h ⟨by simp [cross], by simp [cross]⟩

lemma inCone_smul {u2 u1 w : ℂ} {s : ℝ} (hs : 0 < s) : InCone u2 u1 ((s : ℂ) * w) ↔ InCone u2 u1 w := by
  have e1 : cross u2 ((s : ℂ) * w) = s * cross u2 w := by
    simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have e2 : cross ((s : ℂ) * w) u1 = s * cross w u1 := by
    simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  unfold InCone
  rw [e1, e2, mul_nonneg_iff_of_pos_left hs, mul_nonneg_iff_of_pos_left hs]

/-! ## Counterclockwise angles -/

lemma ccw_mem (x y : ℂ) : 0 ≤ ccwAngle x y ∧ ccwAngle x y < 2 * π := by
  have := toIcoMod_mem_Ico' two_pi_pos (Complex.arg (y * (starRingEnd ℂ) x))
  exact ⟨this.1, this.2⟩

lemma ccw_coe (x y : ℂ) :
    (ccwAngle x y : Real.Angle) = (Complex.arg (y * (starRingEnd ℂ) x) : Real.Angle) :=
  Real.Angle.coe_toIcoMod _ _

lemma conj_mul_ne_zero {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : y * (starRingEnd ℂ) x ≠ 0 :=
  mul_ne_zero hy ((map_ne_zero _).2 hx)

lemma mul_conj_re (x y : ℂ) : (y * (starRingEnd ℂ) x).re = dot x y := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, dot]
  ring

lemma mul_conj_im (x y : ℂ) : (y * (starRingEnd ℂ) x).im = cross x y := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, cross]
  ring

/-- `x × y = ‖x‖‖y‖ sin ∠(x, y)`. -/
lemma cross_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    cross x y = ‖y * (starRingEnd ℂ) x‖ * sin (ccwAngle x y) := by
  have hz : ‖y * (starRingEnd ℂ) x‖ ≠ 0 := norm_ne_zero_iff.2 (conj_mul_ne_zero hx hy)
  rw [← Real.Angle.sin_coe, ccw_coe, Real.Angle.sin_coe, Complex.sin_arg, mul_conj_im]
  field_simp

/-- `x · y = ‖x‖‖y‖ cos ∠(x, y)`. -/
lemma dot_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    dot x y = ‖y * (starRingEnd ℂ) x‖ * cos (ccwAngle x y) := by
  have hz : ‖y * (starRingEnd ℂ) x‖ ≠ 0 := norm_ne_zero_iff.2 (conj_mul_ne_zero hx hy)
  rw [← Real.Angle.cos_coe, ccw_coe, Real.Angle.cos_coe, Complex.cos_arg (conj_mul_ne_zero hx hy),
    mul_conj_re]
  field_simp

/-- `∠(x, y) + ∠(y, z) ≡ ∠(x, z)` (mod `2π`). -/
lemma ccw_add {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ((ccwAngle x y + ccwAngle y z : ℝ) : Real.Angle) = (ccwAngle x z : Real.Angle) := by
  rw [Real.Angle.coe_add, ccw_coe, ccw_coe, ccw_coe,
    ← Complex.arg_mul_coe_angle (conj_mul_ne_zero hx hy) (conj_mul_ne_zero hy hz)]
  have h : y * (starRingEnd ℂ) x * (z * (starRingEnd ℂ) y) =
      z * (starRingEnd ℂ) x * ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  rw [h, Complex.arg_mul_real (pow_pos (norm_pos_iff.2 hy) 2)]

lemma ccw_self (x : ℂ) : ccwAngle x x = 0 := by
  rw [ccwAngle, Complex.mul_conj', ← Complex.ofReal_pow, Complex.arg_ofReal_of_nonneg (by positivity)]
  exact (toIcoMod_eq_self _).2 ⟨le_rfl, by linarith [pi_pos]⟩

/-- `∠(x, y) + ∠(y, z) + ∠(z, x) ∈ 2πℤ`. -/
lemma ccw_add3 {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ k : ℤ, ccwAngle x y + ccwAngle y z + ccwAngle z x = 2 * π * k := by
  have h1 := ccw_add hx hy hz
  have h2 := ccw_add hx hz hx
  rw [ccw_self] at h2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (show ((ccwAngle x y + ccwAngle y z + ccwAngle z x : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle) by
      rw [Real.Angle.coe_add, h1, ← Real.Angle.coe_add, h2])
  exact ⟨k, by linarith⟩

lemma sin_ccw_add {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    sin (ccwAngle x z) = sin (ccwAngle x y + ccwAngle y z) := by
  rw [← Real.Angle.sin_coe, ← Real.Angle.sin_coe (ccwAngle x y + ccwAngle y z), ccw_add hx hy hz]

lemma sin_nonpos_of_mem {x : ℝ} (h1 : π ≤ x) (h2 : x ≤ 2 * π) : sin x ≤ 0 := by
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)

lemma sin_neg_of_mem {x : ℝ} (h1 : π < x) (h2 : x < 2 * π) : sin x < 0 := by
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

lemma ccw_pos_lt_pi {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : 0 < cross x y) :
    0 < ccwAngle x y ∧ ccwAngle x y < π := by
  have hs : 0 < sin (ccwAngle x y) := by
    rw [cross_eq hx hy] at hc
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (y * (starRingEnd ℂ) x)]
  obtain ⟨h0, h2⟩ := ccw_mem x y
  constructor
  · rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.sin_zero] at hs
      exact absurd hs (lt_irrefl 0)
  · by_contra h
    push Not at h
    linarith [sin_nonpos_of_mem h h2.le]

/-- `‖u₁‖² (u₂ × w) = (u₁ · w)(u₂ × u₁) + (u₁ × w)(u₂ · u₁)`. -/
lemma cross_decomp (u1 u2 w : ℂ) :
    (u1.re * u1.re + u1.im * u1.im) * cross u2 w = dot u1 w * cross u2 u1 + cross u1 w * dot u2 u1 := by
  simp only [cross, dot]
  ring

/-! ## The cone `C` in angles -/

section Cone

variable {u1 u2 : ℂ} (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (h21 : 0 < cross u2 u1)
include hu1 hu2

lemma inCone_iff_sin {w : ℂ} (hw : w ≠ 0) :
    InCone u2 u1 w ↔ 0 ≤ sin (ccwAngle u2 u1 + ccwAngle u1 w) ∧ sin (ccwAngle u1 w) ≤ 0 := by
  have hρ1 : 0 < ‖w * (starRingEnd ℂ) u1‖ := norm_pos_iff.2 (conj_mul_ne_zero hu1 hw)
  have hρ2 : 0 < ‖w * (starRingEnd ℂ) u2‖ := norm_pos_iff.2 (conj_mul_ne_zero hu2 hw)
  unfold InCone
  rw [cross_eq hu2 hw, sin_ccw_add hu2 hu1 hw, cross_swap w u1, cross_eq hu1 hw,
    mul_nonneg_iff_of_pos_left hρ2, neg_nonneg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith⟩

include h21

/-- A non-zero `w ∈ C` has `∠(L₁, w) = 0` or `∠(L₁, w) ≥ 2π − φ`. -/
lemma ccw_of_inCone {w : ℂ} (hw : w ≠ 0) (hC : InCone u2 u1 w) :
    ccwAngle u1 w = 0 ∨ 2 * π - ccwAngle u2 u1 ≤ ccwAngle u1 w := by
  obtain ⟨s1, s2⟩ := (inCone_iff_sin hu1 hu2 hw).1 hC
  obtain ⟨hφ0, hφπ⟩ := ccw_pos_lt_pi hu2 hu1 h21
  obtain ⟨ha0, ha2⟩ := ccw_mem u1 w
  by_contra h
  push Not at h
  have hpos : 0 < ccwAngle u1 w := lt_of_le_of_ne ha0 (Ne.symm h.1)
  by_cases hπ : ccwAngle u1 w < π
  · linarith [Real.sin_pos_of_pos_of_lt_pi hpos hπ]
  · push Not at hπ
    linarith [sin_neg_of_mem (x := ccwAngle u2 u1 + ccwAngle u1 w) (by linarith) (by linarith)]

/-- A non-zero `w ∉ C` has `0 < ∠(L₁, w) < 2π − φ`. -/
lemma ccw_of_not_inCone {w : ℂ} (hw : w ≠ 0) (hC : ¬ InCone u2 u1 w) :
    0 < ccwAngle u1 w ∧ ccwAngle u1 w < 2 * π - ccwAngle u2 u1 := by
  obtain ⟨hφ0, hφπ⟩ := ccw_pos_lt_pi hu2 hu1 h21
  obtain ⟨ha0, ha2⟩ := ccw_mem u1 w
  rw [inCone_iff_sin hu1 hu2 hw] at hC
  by_contra h
  apply hC
  rcases not_and_or.1 h with h | h
  · have h0 : ccwAngle u1 w = 0 := by
      push Not at h
      linarith
    rw [h0, add_zero, Real.sin_zero]
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ).le, le_rfl⟩
  · push Not at h
    refine ⟨?_, (sin_neg_of_mem (by linarith) ha2).le⟩
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

/-- For `w ∉ C`, `∠(w, L₂) = 2π − φ − ∠(L₁, w)`. -/
lemma ccw_key2 {w : ℂ} (hw : w ≠ 0) (hC : ¬ InCone u2 u1 w) :
    ccwAngle w u2 = 2 * π - ccwAngle u2 u1 - ccwAngle u1 w := by
  obtain ⟨k, hk⟩ := ccw_add3 hu1 hw hu2
  obtain ⟨ha0, ha2⟩ := ccw_of_not_inCone hu1 hu2 h21 hw hC
  obtain ⟨hb0, hb2⟩ := ccw_mem w u2
  obtain ⟨hφ0, hφπ⟩ := ccw_pos_lt_pi hu2 hu1 h21
  have hk0 : (0 : ℝ) < k := by
    by_contra h
    push Not at h
    nlinarith [pi_pos]
  have hk2 : (k : ℝ) < 2 := by
    by_contra h
    push Not at h
    nlinarith [pi_pos]
  have hk1 : k = 1 := by
    have h0 : 0 < k := by exact_mod_cast hk0
    have h2 : k < 2 := by exact_mod_cast hk2
    omega
  subst hk1
  push_cast at hk
  linarith

omit hu2 in
/-- A point on the ray of `L₁` is in `C`. -/
lemma inCone_of_cross_zero {w : ℂ} (hc : cross u1 w = 0) (hd : 0 ≤ dot u1 w) : InCone u2 u1 w := by
  refine ⟨?_, by rw [cross_swap, hc, neg_zero]⟩
  have hn : 0 < u1.re * u1.re + u1.im * u1.im := by
    by_contra h
    push Not at h
    have h1 : u1.re = 0 := by nlinarith [mul_self_nonneg u1.re, mul_self_nonneg u1.im]
    have h2 : u1.im = 0 := by nlinarith [mul_self_nonneg u1.re, mul_self_nonneg u1.im]
    exact hu1 (Complex.ext (by simpa using h1) (by simpa using h2))
  have e := cross_decomp u1 u2 w
  rw [hc, zero_mul, add_zero] at e
  have h0 : 0 ≤ dot u1 w * cross u2 u1 := mul_nonneg hd h21.le
  rw [← e] at h0
  exact (mul_nonneg_iff_of_pos_left hn).1 h0

/-- The signs behind step 3: if `∠(L₁, w_j) + π ≤ ∠(L₁, w_k)` for `w_j, w_k ∉ C`, then `L₁ × w_j > 0`,
`L₁ × w_k < 0` and `(L₁ · w_k)(L₁ × w_j) − (L₁ · w_j)(L₁ × w_k) ≥ 0`. -/
lemma wide_signs {wj wk : ℂ} (hj : wj ≠ 0) (hk : wk ≠ 0) (hCj : ¬ InCone u2 u1 wj)
    (hCk : ¬ InCone u2 u1 wk) (hπ : ccwAngle u1 wj + π ≤ ccwAngle u1 wk) :
    0 < cross u1 wj ∧ cross u1 wk < 0 ∧ 0 ≤ dot u1 wk * cross u1 wj - dot u1 wj * cross u1 wk := by
  obtain ⟨hφ0, hφπ⟩ := ccw_pos_lt_pi hu2 hu1 h21
  obtain ⟨haj0, haj2⟩ := ccw_of_not_inCone hu1 hu2 h21 hj hCj
  obtain ⟨hak0, hak2⟩ := ccw_of_not_inCone hu1 hu2 h21 hk hCk
  have hRj : 0 < ‖wj * (starRingEnd ℂ) u1‖ := norm_pos_iff.2 (conj_mul_ne_zero hu1 hj)
  have hRk : 0 < ‖wk * (starRingEnd ℂ) u1‖ := norm_pos_iff.2 (conj_mul_ne_zero hu1 hk)
  have sj : 0 < sin (ccwAngle u1 wj) := Real.sin_pos_of_pos_of_lt_pi haj0 (by linarith)
  have sk : sin (ccwAngle u1 wk) < 0 := sin_neg_of_mem (by linarith) (by linarith)
  have sjk : 0 ≤ sin (ccwAngle u1 wj - ccwAngle u1 wk) := by
    rw [← Real.sin_add_two_pi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [cross_eq hu1 hj]
    exact mul_pos hRj sj
  · rw [cross_eq hu1 hk]
    exact mul_neg_of_pos_of_neg hRk sk
  · rw [cross_eq hu1 hj, cross_eq hu1 hk, dot_eq hu1 hj, dot_eq hu1 hk]
    have e : ‖wk * (starRingEnd ℂ) u1‖ * cos (ccwAngle u1 wk) *
          (‖wj * (starRingEnd ℂ) u1‖ * sin (ccwAngle u1 wj)) -
        ‖wj * (starRingEnd ℂ) u1‖ * cos (ccwAngle u1 wj) *
          (‖wk * (starRingEnd ℂ) u1‖ * sin (ccwAngle u1 wk)) =
        ‖wj * (starRingEnd ℂ) u1‖ * ‖wk * (starRingEnd ℂ) u1‖ *
          sin (ccwAngle u1 wj - ccwAngle u1 wk) := by
      rw [Real.sin_sub]
      ring
    rw [e]
    exact mul_nonneg (mul_nonneg hRj.le hRk.le) sjk

/-- **Step 3 finds a point of `C`**: if `∠(L₁, w_j) + π ≤ ∠(L₁, w_k)` for `w_j, w_k ∉ C`, the point
`(1 − t) w_j + t w_k` with `t (L₁ × w_j − L₁ × w_k) = L₁ × w_j` (on the line of `L₁`) is in `C`. -/
lemma inCone_of_wide {wj wk : ℂ} (hj : wj ≠ 0) (hk : wk ≠ 0) (hCj : ¬ InCone u2 u1 wj)
    (hCk : ¬ InCone u2 u1 wk) (hπ : ccwAngle u1 wj + π ≤ ccwAngle u1 wk) (t : ℝ)
    (ht : t * (cross u1 wj - cross u1 wk) = cross u1 wj) :
    InCone u2 u1 (((1 - t : ℝ) : ℂ) * wj + (t : ℂ) * wk) := by
  obtain ⟨hcj, hck, hdd⟩ := wide_signs hu1 hu2 h21 hj hk hCj hCk hπ
  have hD : 0 < cross u1 wj - cross u1 wk := by linarith
  apply inCone_of_cross_zero hu1 h21
  · rw [cross_combo]
    linear_combination -ht
  · rw [dot_combo]
    have e1 : ((1 - t) * dot u1 wj + t * dot u1 wk) * (cross u1 wj - cross u1 wk) =
        dot u1 wk * cross u1 wj - dot u1 wj * cross u1 wk := by
      linear_combination (dot u1 wk - dot u1 wj) * ht
    have h0 : 0 ≤ ((1 - t) * dot u1 wj + t * dot u1 wk) * (cross u1 wj - cross u1 wk) := by
      rw [e1]
      exact hdd
    nlinarith

/-- **Fail is correct (ordered form)**: if `a_j ≤ a_k` for `w_j, w_k ∉ C` and a point `s w_j + t w_k` of the
segment is in `C`, then `a_k − a_j ≥ π`. A direction `μ` with `a_k − π < μ < a_j` and `0 ≤ μ ≤ π − φ` gives a
functional `f(v) = (L₁ × v) cos μ − (L₁ · v) sin μ`, positive at `w_j` and `w_k` and non-positive on `C`. -/
lemma wide_of_inCone_le {wj wk : ℂ} (hj : wj ≠ 0) (hk : wk ≠ 0) (hCj : ¬ InCone u2 u1 wj)
    (hCk : ¬ InCone u2 u1 wk) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hC : InCone u2 u1 ((s : ℂ) * wj + (t : ℂ) * wk)) (hle : ccwAngle u1 wj ≤ ccwAngle u1 wk) :
    π ≤ ccwAngle u1 wk - ccwAngle u1 wj := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hφ0, hφπ⟩ := ccw_pos_lt_pi hu2 hu1 h21
  obtain ⟨haj0, haj2⟩ := ccw_of_not_inCone hu1 hu2 h21 hj hCj
  obtain ⟨hak0, hak2⟩ := ccw_of_not_inCone hu1 hu2 h21 hk hCk
  set aj := ccwAngle u1 wj with haj
  set ak := ccwAngle u1 wk with hak
  set φ := ccwAngle u2 u1 with hφ
  set μ := (max 0 (ak - π) + min aj (π - φ)) / 2 with hμ
  have hL : max 0 (ak - π) < min aj (π - φ) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨haj0, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hμ0 : 0 ≤ μ := by
    have := le_max_left 0 (ak - π)
    linarith
  have hμ1 : μ ≤ π - φ := by
    have := min_le_right aj (π - φ)
    linarith
  have hμj : μ < aj := by
    have := min_le_left aj (π - φ)
    linarith
  have hμk : ak - π < μ := by
    have := le_max_right 0 (ak - π)
    linarith
  have fpos : ∀ v : ℂ, v ≠ 0 → μ < ccwAngle u1 v → ccwAngle u1 v < μ + π →
      0 < cross u1 v * cos μ - dot u1 v * sin μ := by
    intro v hv h1 h2
    rw [cross_eq hu1 hv, dot_eq hu1 hv]
    have e : ‖v * (starRingEnd ℂ) u1‖ * sin (ccwAngle u1 v) * cos μ -
        ‖v * (starRingEnd ℂ) u1‖ * cos (ccwAngle u1 v) * sin μ =
        ‖v * (starRingEnd ℂ) u1‖ * sin (ccwAngle u1 v - μ) := by
      rw [Real.sin_sub]
      ring
    rw [e]
    exact mul_pos (norm_pos_iff.2 (conj_mul_ne_zero hu1 hv))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have fj := fpos wj hj hμj (by linarith)
  have fk := fpos wk hk (by linarith) (by linarith)
  set w := (s : ℂ) * wj + (t : ℂ) * wk with hw
  have fw : cross u1 w * cos μ - dot u1 w * sin μ =
      s * (cross u1 wj * cos μ - dot u1 wj * sin μ) + t * (cross u1 wk * cos μ - dot u1 wk * sin μ) := by
    rw [hw, cross_combo, dot_combo]
    ring
  have fwpos : 0 < cross u1 w * cos μ - dot u1 w * sin μ := by
    rw [fw]
    rcases hs.lt_or_eq with h | h
    · have := mul_pos h fj
      have := mul_nonneg ht fk.le
      linarith
    · have ht1 : t = 1 := by linarith
      rw [← h, ht1]
      linarith
  have fwnp : cross u1 w * cos μ - dot u1 w * sin μ ≤ 0 := by
    by_cases hw0 : w = 0
    · rw [hw0]
      simp [cross, dot]
    · rw [cross_eq hu1 hw0, dot_eq hu1 hw0]
      have e : ‖w * (starRingEnd ℂ) u1‖ * sin (ccwAngle u1 w) * cos μ -
          ‖w * (starRingEnd ℂ) u1‖ * cos (ccwAngle u1 w) * sin μ =
          ‖w * (starRingEnd ℂ) u1‖ * sin (ccwAngle u1 w - μ) := by
        rw [Real.sin_sub]
        ring
      rw [e]
      have hsin : sin (ccwAngle u1 w - μ) ≤ 0 := by
        rcases ccw_of_inCone hu1 hu2 h21 hw0 hC with h0 | h0
        · rw [h0, zero_sub]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
        · have := (ccw_mem u1 w).2
          exact sin_nonpos_of_mem (by linarith) (by linarith)
      nlinarith [norm_nonneg (w * (starRingEnd ℂ) u1)]
  linarith

/-- **Fail is correct**: if a point `s w_j + t w_k` of the segment between two points `w_j, w_k ∉ C` is in `C`,
then `|a_j − a_k| ≥ π`. -/
lemma wide_of_inCone {wj wk : ℂ} (hj : wj ≠ 0) (hk : wk ≠ 0) (hCj : ¬ InCone u2 u1 wj)
    (hCk : ¬ InCone u2 u1 wk) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hC : InCone u2 u1 ((s : ℂ) * wj + (t : ℂ) * wk)) :
    π ≤ |ccwAngle u1 wj - ccwAngle u1 wk| := by
  rcases le_total (ccwAngle u1 wj) (ccwAngle u1 wk) with h | h
  · have := wide_of_inCone_le hu1 hu2 h21 hj hk hCj hCk hs ht hst hC h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact this
  · have hC' : InCone u2 u1 ((t : ℂ) * wk + (s : ℂ) * wj) := by
      rw [add_comm]
      exact hC
    have := wide_of_inCone_le hu1 hu2 h21 hk hj hCk hCj ht hs (by linarith) hC' h
    rw [abs_of_nonneg (by linarith)]
    exact this

/-- **The test of step 3 decides the 2-sparse question**: if no `w_x` is in `C`, `j` minimizes `∠(L₁, w_x)`, `k`
minimizes `∠(w_x, L₂)` and `∠(L₁, w_j) + ∠(L₂, L₁) + ∠(w_k, L₂) > π`, then no point of a segment between two
`w_x` is in `C`. -/
lemma spread_contra {ι : Type*} (w : ι → ℂ) (hout : ∀ x, ¬ InCone u2 u1 (w x)) {j k : ι}
    (hlo : ∀ x, ccwAngle u1 (w j) ≤ ccwAngle u1 (w x))
    (hhi : ∀ x, ccwAngle (w k) u2 ≤ ccwAngle (w x) u2)
    (hcrit : ¬ (ccwAngle u1 (w j) + ccwAngle u2 u1 + ccwAngle (w k) u2 ≤ π))
    {j0 k0 : ι} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hC : InCone u2 u1 ((s : ℂ) * w j0 + (t : ℂ) * w k0)) : False := by
  have hw : ∀ x, w x ≠ 0 := fun x => ne_zero_of_not_inCone (hout x)
  have hk2 : ∀ x, ccwAngle (w x) u2 = 2 * π - ccwAngle u2 u1 - ccwAngle u1 (w x) :=
    fun x => ccw_key2 hu1 hu2 h21 (hw x) (hout x)
  have hhi' : ∀ x, ccwAngle u1 (w x) ≤ ccwAngle u1 (w k) := fun x => by
    have := hhi x
    rw [hk2 k, hk2 x] at this
    linarith
  rw [hk2 k] at hcrit
  push Not at hcrit
  have hwide := wide_of_inCone hu1 hu2 h21 (hw j0) (hw k0) (hout j0) (hout k0) hs ht hst hC
  have h1 := hlo j0
  have h2 := hlo k0
  have h3 := hhi' j0
  have h4 := hhi' k0
  rcases le_total (ccwAngle u1 (w j0)) (ccwAngle u1 (w k0)) with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hwide
    linarith
  · rw [abs_of_nonneg (by linarith)] at hwide
    linarith

end Cone

/-! ## The region `G` as a cone -/

lemma mem_regionG' {α c' r : ℝ} {p : ℝ × ℝ} :
    p ∈ regionG α c' r ↔ ∃ N, (0 < N ∧ N ≤ r) ∧ p.1 * N ≤ α ∧ c' ≤ p.2 * N := by
  rw [mem_regionG]
  constructor
  · rintro ⟨N, ⟨hN, hNr⟩, h1, h2⟩
    exact ⟨N, ⟨hN, hNr⟩, (le_div_iff₀ hN).1 h1, (div_le_iff₀ hN).1 h2⟩
  · rintro ⟨N, ⟨hN, hNr⟩, h1, h2⟩
    exact ⟨N, ⟨hN, hNr⟩, (le_div_iff₀ hN).2 h1, (div_le_iff₀ hN).2 h2⟩

/-- In cases (a), (b), (d) (`α < 0` or `c' > 0`), the edges `L₁`, `L₂` are non-zero and `L₂ × L₁ > 0`. -/
lemma edge_facts {α c' : ℝ} (h : α < 0 ∨ 0 < c') :
    edgeL1 α c' ≠ 0 ∧ edgeL2 α c' ≠ 0 ∧ 0 < cross (edgeL2 α c') (edgeL1 α c') := by
  rcases lt_or_ge α 0 with ha | ha
  · rw [show edgeL2 α c' = Complex.I from ite_eq_left ha]
    rcases lt_or_ge c' 0 with hc | hc
    · rw [show edgeL1 α c' = ⟨α, c'⟩ from ite_eq_left ⟨ha, hc⟩]
      refine ⟨fun h0 => ?_, Complex.I_ne_zero, ?_⟩
      · have := congrArg Complex.re h0
        simp only [Complex.zero_re] at this
        linarith
      · simp only [cross, Complex.I_re, Complex.I_im]
        linarith
    · rw [show edgeL1 α c' = -1 from ite_eq_right (fun h => absurd h.2 (not_lt.2 hc))]
      refine ⟨by norm_num, Complex.I_ne_zero, ?_⟩
      simp only [cross, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im]
      norm_num
  · have hc : 0 < c' := h.resolve_left (not_lt.2 ha)
    rw [show edgeL2 α c' = ⟨α, c'⟩ from ite_eq_right (not_lt.2 ha),
      show edgeL1 α c' = -1 from ite_eq_right (fun h => absurd h.1 (not_lt.2 ha))]
    refine ⟨by norm_num, fun h0 => ?_, ?_⟩
    · have := congrArg Complex.im h0
      simp only [Complex.zero_im] at this
      linarith
    · simp only [cross, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
      linarith

/-- **Step 2's test is membership in `G`** (cases (a), (b), (d) of Figure 1, `r > 0`). -/
lemma inGTest_iff_mem {α c' r : ℝ} (hr : 0 < r) (h : α < 0 ∨ 0 < c') (p : ℝ × ℝ) :
    inGTest α c' r (toC p) ↔ p ∈ regionG α c' r := by
  obtain ⟨x, y⟩ := p
  have hW : (r : ℂ) * (toC (x, y) - corner α c' r) = ⟨x * r - α, y * r - c'⟩ := by
    apply Complex.ext
    · simp only [toC, corner, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im]
      linear_combination -(div_mul_cancel₀ α hr.ne')
    · simp only [toC, corner, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im]
      linear_combination -(div_mul_cancel₀ c' hr.ne')
  show InCone (edgeL2 α c') (edgeL1 α c') (toC (x, y) - corner α c' r) ↔ _
  rw [← inCone_smul hr, hW, mem_regionG']
  rcases lt_or_ge α 0 with ha | ha
  · rw [show edgeL2 α c' = Complex.I from ite_eq_left ha]
    rcases lt_or_ge c' 0 with hc | hc
    · -- case (a): `α < 0`, `c' < 0`
      rw [show edgeL1 α c' = ⟨α, c'⟩ from ite_eq_left ⟨ha, hc⟩]
      simp only [InCone, cross, Complex.I_re, Complex.I_im]
      constructor
      · rintro ⟨h1, h2⟩
        have hx : x < 0 := by nlinarith
        obtain ⟨N, hN⟩ : ∃ N, N * x = α := ⟨α / x, div_mul_cancel₀ α hx.ne⟩
        subst hN
        refine ⟨N, ⟨by nlinarith, by nlinarith⟩, le_of_eq (mul_comm x N), ?_⟩
        nlinarith [mul_pos hr (neg_pos.2 hx)]
      · rintro ⟨N, ⟨hN, hNr⟩, h1, h2⟩
        have hx : x < 0 := by nlinarith
        refine ⟨by nlinarith, ?_⟩
        have e1 : c' * α ≤ c' * (x * N) := mul_le_mul_of_nonpos_left h1 hc.le
        have e2 : α * (y * N) ≤ α * c' := mul_le_mul_of_nonpos_left h2 ha.le
        have hE : 0 ≤ x * c' - y * α := by nlinarith
        nlinarith [mul_nonneg hr.le hE]
    · -- case (b): `α < 0`, `c' ≥ 0`
      rw [show edgeL1 α c' = -1 from ite_eq_right (fun h => absurd h.2 (not_lt.2 hc))]
      simp only [InCone, cross, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨r, ⟨hr, le_rfl⟩, by nlinarith, by nlinarith⟩
      · rintro ⟨N, ⟨hN, hNr⟩, h1, h2⟩
        have hx : x < 0 := by nlinarith
        have hy : 0 ≤ y := by nlinarith
        exact ⟨by nlinarith, by nlinarith⟩
  · -- case (d): `α ≥ 0`, `c' > 0`
    have hc : 0 < c' := h.resolve_left (not_lt.2 ha)
    rw [show edgeL2 α c' = ⟨α, c'⟩ from ite_eq_right (not_lt.2 ha),
      show edgeL1 α c' = -1 from ite_eq_right (fun h => absurd h.1 (not_lt.2 ha))]
    simp only [InCone, cross, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
    constructor
    · rintro ⟨h1, h2⟩
      have hy : 0 < y := by nlinarith
      obtain ⟨N, hN⟩ : ∃ N, N * y = c' := ⟨c' / y, div_mul_cancel₀ c' hy.ne'⟩
      subst hN
      refine ⟨N, ⟨by nlinarith, by nlinarith⟩, ?_, le_of_eq (mul_comm N y)⟩
      nlinarith [mul_pos hr hy]
    · rintro ⟨N, ⟨hN, hNr⟩, h1, h2⟩
      have hy : 0 < y := by nlinarith
      have e1 : α * c' ≤ α * (y * N) := mul_le_mul_of_nonneg_left h2 ha
      have e2 : c' * (x * N) ≤ c' * α := mul_le_mul_of_nonneg_left h1 hc.le
      have hE : 0 ≤ α * y - c' * x := by nlinarith
      exact ⟨by nlinarith [mul_nonneg hr.le hE], by nlinarith⟩

end

end QCertBench.AGGWSDP
