import QCertBench.CARLEMAN.Statement

/-!
# CARLEMAN: the scalar Riccati solution (5.2)

LKK20 (5.2): the solution of `x' = −x + Rx²`, `x(0) = a`, is `x(t) = 1/(R − eᵗ(R − 1/a))`. For `a ≠ 0` this
is `ric R a t = a/den R a t` with `den R a t = aR + eᵗ(1 − aR)`, which also covers `a = 0`.
* `hasDerivAt_ric`: it solves the equation wherever `den ≠ 0`;
* `den_pos_iff`: `den > 0` exactly when `eᵗ(aR − 1) < aR`, i.e. before the blow-up time (5.3)
  `t* = log(aR/(aR − 1)) = log(R/(R − 1/a))` when `aR > 1`, and always when `aR ≤ 1`;
* `den_pos_of_le`: a smaller positive initial value blows up later.
-/

namespace QCertBench.CARLEMAN

noncomputable section

/-- The denominator of (5.2), `aR + eᵗ(1 − aR)`. -/
def den (R a t : ℝ) : ℝ :=
  a * R + Real.exp t * (1 - a * R)

/-- **(5.2)**: `a/(aR + eᵗ(1 − aR))`, equal to `1/(R − eᵗ(R − 1/a))` for `a ≠ 0`. -/
def ric (R a t : ℝ) : ℝ :=
  a / den R a t

lemma den_zero (R a : ℝ) : den R a 0 = 1 := by
  simp [den]

lemma ric_zero (R a : ℝ) : ric R a 0 = a := by
  simp [ric, den_zero]

lemma hasDerivAt_den (R a t : ℝ) : HasDerivAt (den R a) (Real.exp t * (1 - a * R)) t := by
  have h := ((Real.hasDerivAt_exp t).mul_const (1 - a * R)).const_add (a * R)
  exact h

/-- **(5.2) solves (5.1)**: `x' = −x + Rx²` wherever the denominator does not vanish. -/
lemma hasDerivAt_ric {R a t : ℝ} (h : den R a t ≠ 0) :
    HasDerivAt (ric R a) (-ric R a t + R * ric R a t ^ 2) t := by
  have h1 := ((hasDerivAt_den R a t).inv h).const_mul a
  have hfun : (fun y => a * (den R a)⁻¹ y) = ric R a := by
    funext y
    simp [ric, div_eq_mul_inv]
  rw [hfun] at h1
  convert h1 using 1
  rw [ric]
  field_simp
  unfold den
  ring

lemma den_pos_iff {R a t : ℝ} : 0 < den R a t ↔ Real.exp t * (a * R - 1) < a * R := by
  unfold den
  constructor <;> intro h <;> nlinarith

/-- A smaller positive initial value keeps a positive denominator longer. -/
lemma den_pos_of_le {R a b t : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hab : a ≤ b)
    (hb : 0 < den R b t) : 0 < den R a t := by
  rw [den_pos_iff] at hb ⊢
  have he : 1 ≤ Real.exp t := Real.one_le_exp ht
  nlinarith

lemma den_pos_mono {R a t s : ℝ} (hs : s ≤ t) (ha : 0 ≤ a * R - 1) (h : 0 < den R a t) :
    0 < den R a s := by
  rw [den_pos_iff] at h ⊢
  have := Real.exp_le_exp.2 hs
  nlinarith

lemma ric_pos {R a t : ℝ} (ha : 0 < a) (h : 0 < den R a t) : 0 < ric R a t :=
  div_pos ha h

end

end QCertBench.CARLEMAN
