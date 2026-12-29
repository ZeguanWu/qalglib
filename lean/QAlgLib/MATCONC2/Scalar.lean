import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import QAlgLib.KPTOMO.Chernoff

/-!
# MATCONC2: the scalar inequalities in Tropp's proof of the matrix Bernstein inequality

`Tro12`: J. A. Tropp, arXiv:1004.4389v7.

* **Lemma 6.7** (p. 25) uses that `f(x) = (e^{θx} − θx − 1)/x²` is increasing ("an exercise in
  differential calculus") only through `f(x) ≤ f(1)` for `x ≤ 1`, that is
  `e^{θx} ≤ 1 + θx + (e^θ − θ − 1)x²` (`exp_mul_le_quad`). It is proved here by differentiating in `θ`
  instead of in `x` (a local step): at `θ = 0` both sides are `1`, and the derivative of the difference
  is `y(y(e^θ − 1) − (e^{θy} − 1)) ≥ 0`, by the convexity of `exp` for `0 ≤ y ≤ 1` and by `e^z ≥ 1 + z`
  for `y ≤ 0`. Scaling by `R` gives the form with `bernG θ R = (e^{θR} − θR − 1)/R²` used in the proof
  of Theorem 6.1 (`exp_le_quad`).
* **The proof of Theorem 6.1** (pp. 25–26) uses `h(u) = (1 + u) log(1 + u) − u ≥ (u²/2)/(1 + u/3)` for
  `u ≥ 0` (`le_bennettH`). Both sides vanish at `0`; the derivative of the difference is
  `log(1 + u) − 3u(u + 6)/(2(3 + u)²)`, which is `≥ 0` because `log(1 + u) ≥ 2u/(2 + u)` (item KPTOMO)
  and `2u/(2 + u) − 3u(u + 6)/(2(3 + u)²) = u³/(2(2 + u)(3 + u)²)`.
* **The choice `θ = log(1 + Rt/v)/R`** (p. 26) turns `−θt + bernG θ R · v` into `−(v/R²) h(Rt/v)`,
  which is at most `−t²/(2(v + Rt/3))` (`bennett_exponent_le`).
-/

namespace QAlgLib.MATCONC2

open Real Set

/-- A function that vanishes at `0` and has a nonnegative derivative on `(0, ∞)` is nonnegative on
`[0, ∞)`. -/
lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hd : ∀ x, 0 < x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun y hy => (hf y hy).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun y hy => (hf y (le_of_lt hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y hy
      rw [(hf y (le_of_lt hy)).deriv]
      exact hd y hy
  have := hmono (mem_Ici.2 le_rfl) hx hx
  rwa [h0] at this

/-- **`Tro12` Lemma 6.7, the scalar step**: for `φ ≥ 0` and `y ≤ 1`,
`e^{φy} ≤ 1 + φy + (e^φ − φ − 1)y²`. -/
lemma exp_mul_le_quad {φ y : ℝ} (hφ : 0 ≤ φ) (hy : y ≤ 1) :
    exp (φ * y) ≤ 1 + φ * y + (exp φ - φ - 1) * y ^ 2 := by
  set K : ℝ → ℝ := fun a => 1 + a * y + (exp a - a - 1) * y ^ 2 - exp (a * y) with hK
  set K' : ℝ → ℝ := fun a => y + (exp a - 1) * y ^ 2 - exp (a * y) * y with hK'
  have hder : ∀ a, 0 ≤ a → HasDerivAt K (K' a) a := by
    intro a _
    have h1 : HasDerivAt (fun a : ℝ => a * y) y a := by
      simpa using (hasDerivAt_id' a).mul_const y
    have h2 : HasDerivAt (fun a : ℝ => exp a - a - 1) (exp a - 1) a :=
      ((Real.hasDerivAt_exp a).sub (hasDerivAt_id' a)).sub_const 1
    have h3 : HasDerivAt (fun a : ℝ => exp (a * y)) (exp (a * y) * y) a := h1.exp
    have h := ((h1.const_add 1).add (h2.mul_const (y ^ 2))).sub h3
    exact h
  have hpos : ∀ a, 0 < a → 0 ≤ K' a := by
    intro a ha
    simp only [hK']
    rcases le_or_gt 0 y with hy0 | hy0
    · -- convexity of `exp` between `0` and `a`
      have hc := convexOn_exp.2 (mem_univ a) (mem_univ 0) hy0 (by linarith : 0 ≤ 1 - y)
        (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hc
      have hc' : exp (a * y) ≤ y * exp a + (1 - y) := by rwa [mul_comm a y]
      have : 0 ≤ y * (y * (exp a - 1) - (exp (a * y) - 1)) :=
        mul_nonneg hy0 (by linarith)
      nlinarith
    · have h1 := add_one_le_exp a
      have h2 := add_one_le_exp (a * y)
      have h3 : (exp a - 1 - a) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hy0.le
      have h4 : y * (exp a - 1) - (exp (a * y) - 1) ≤ 0 := by nlinarith
      have : 0 ≤ y * (y * (exp a - 1) - (exp (a * y) - 1)) :=
        mul_nonneg_of_nonpos_of_nonpos hy0.le h4
      nlinarith
  have h0 : K 0 = 0 := by simp [hK]
  have := nonneg_of_hasDerivAt hder h0 hpos hφ
  simp only [hK] at this
  linarith

/-- The coefficient `(e^{θR} − θR − 1)/R²` of `Tro12`, proof of Theorem 6.1 (`g(θ)` there after scaling
to `R = 1`). -/
noncomputable def bernG (θ R : ℝ) : ℝ := (exp (θ * R) - θ * R - 1) / R ^ 2

lemma bernG_nonneg (θ R : ℝ) : 0 ≤ bernG θ R := by
  unfold bernG
  have := add_one_le_exp (θ * R)
  exact div_nonneg (by linarith) (sq_nonneg R)

/-- **`Tro12` Lemma 6.7, scaled**: for `θ ≥ 0`, `R > 0` and `x ≤ R`,
`e^{θx} ≤ 1 + θx + bernG θ R · x²`. -/
lemma exp_le_quad {θ R x : ℝ} (hθ : 0 ≤ θ) (hR : 0 < R) (hx : x ≤ R) :
    exp (θ * x) ≤ 1 + θ * x + bernG θ R * x ^ 2 := by
  have hy : x / R ≤ 1 := (div_le_one hR).2 hx
  have h := exp_mul_le_quad (mul_nonneg hθ hR.le) hy
  have e1 : θ * R * (x / R) = θ * x := by field_simp
  have e2 : (exp (θ * R) - θ * R - 1) * (x / R) ^ 2 = bernG θ R * x ^ 2 := by
    unfold bernG
    field_simp
  rwa [e1, e2] at h

/-- `Tro12`, proof of Theorem 6.1: `h(u) = (1 + u) log(1 + u) − u ≥ (u²/2)/(1 + u/3)` for `u ≥ 0`. -/
lemma le_bennettH {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 2 / (1 + u / 3) ≤ (1 + u) * log (1 + u) - u := by
  set F : ℝ → ℝ := fun x => (1 + x) * log (1 + x) - x - 3 * x ^ 2 / (2 * (3 + x)) with hF
  set F' : ℝ → ℝ := fun x => log (1 + x) - 3 * x * (x + 6) / (2 * (3 + x) ^ 2) with hF'
  have hder : ∀ x, 0 ≤ x → HasDerivAt F (F' x) x := by
    intro x hx
    have hx1 : (1 + x) ≠ 0 := by linarith
    have hx3 : (2 * (3 + x)) ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by simpa using (hasDerivAt_id' x).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => log (1 + x)) (1 / (1 + x)) x := by
      simpa [one_div] using h1.log hx1
    have h3 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul 3)
    have h4 : HasDerivAt (fun x : ℝ => 2 * (3 + x)) 2 x := by
      simpa using ((hasDerivAt_id' x).const_add 3).const_mul 2
    have h := ((h1.mul h2).sub (hasDerivAt_id' x)).sub (h3.div h4 hx3)
    convert h using 1
    simp only [hF']
    field_simp
    ring
  have hpos : ∀ x, 0 < x → 0 ≤ F' x := by
    intro x hx
    simp only [hF']
    have hl := KPTOMO.two_mul_div_le_log_one_add hx.le
    have hq : 3 * x * (x + 6) / (2 * (3 + x) ^ 2) ≤ 2 * x / (2 + x) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hx 3]
    linarith
  have h0 : F 0 = 0 := by simp [hF]
  have h := nonneg_of_hasDerivAt hder h0 hpos hu
  simp only [hF] at h
  have e : u ^ 2 / 2 / (1 + u / 3) = 3 * u ^ 2 / (2 * (3 + u)) := by
    field_simp
  rw [e]
  linarith

/-- **`Tro12`, proof of Theorem 6.1**: with `θ = log(1 + Rt/v)/R`,
`−θt + bernG θ R · v ≤ −t²/(2(v + Rt/3))`. -/
lemma bennett_exponent_le {R v t : ℝ} (hR : 0 < R) (hv : 0 < v) (ht : 0 ≤ t) :
    -(log (1 + R * t / v) / R * t) + bernG (log (1 + R * t / v) / R) R * v ≤
      -(t ^ 2 / (2 * (v + R * t / 3))) := by
  set u := R * t / v with hu_def
  have hu : 0 ≤ u := by positivity
  have h1 := le_bennettH hu
  have e1 : log (1 + u) / R * R = log (1 + u) := by field_simp
  have e2 : bernG (log (1 + u) / R) R = (u - log (1 + u)) / R ^ 2 := by
    unfold bernG
    rw [e1, exp_log (by linarith)]
    ring
  have ht' : t = u * v / R := by
    rw [hu_def]
    field_simp
  have lhs : -(log (1 + u) / R * t) + (u - log (1 + u)) / R ^ 2 * v =
      -(v / R ^ 2) * ((1 + u) * log (1 + u) - u) := by
    rw [ht']
    field_simp
    ring
  have rhs : t ^ 2 / (2 * (v + R * t / 3)) = v / R ^ 2 * (u ^ 2 / 2 / (1 + u / 3)) := by
    rw [ht']
    field_simp
  rw [e2, lhs, rhs]
  have hc : 0 ≤ v / R ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hc]

end QAlgLib.MATCONC2
