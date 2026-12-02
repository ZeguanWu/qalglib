import QCertBench.ADIABATIC.Band
import QCertBench.ADIABATIC.Kato

/-!
# ADIABATIC: JRS07's Lemma 8, and the sum `4 + 1 + 2 = 7`

JRS07 (arXiv:quant-ph/0603175v3), p. 11, Lemma 8; its proof is one sentence, "straightforward with
Lemma 6 and Eq. (7)" (ADIA-3). This module proves the four displayed lines at one `s`, for the four
quantities in `integrandP`. (20) is not needed and not proved.

JRS07's route is Eq. (17) and (18), which come from Lemma 5's (13), by partial fractions in a contour
integral. Here the same off-diagonal blocks come from differentiating Lemma 2's identity
`[H, X̃] = [P, X]` and from `norm_block_le`:
* `[H, Ṗ] = [P, Ḣ]`, from differentiating `[H, P] = 0`;
* `[H, P̈] = [P, Ḧ] + 2[Ṗ, Ḣ]`, from differentiating that;
* `[H, Ẏ] = [P, P̈] - [Ḣ, Y]`, with `Y = (Ṗ)~`, from differentiating `[H, Y] = [P, Ṗ]`.

`QP̈P = QḦ~P + 2Q[Ḣ, Ṗ]~P` and `QẎP = QP̈~P + Q[Ḣ, Y]~P` then follow. They agree with (17)–(18), and
each commutator costs a factor `2`, so the constants are the same as JRS07's: `4m` and `2m`.
`integrand_le` is the sum: `√m ‖QP̈P‖/g` contributes `4`, `√m ‖Ṗ‖²/g` contributes `1`, and
`2m‖Ḣ‖‖Ṗ‖/g²` contributes `2`.
-/

namespace QCertBench.ADIABATIC

open Set Matrix QCertBench.CAUCHY QCertBench.RIESZ
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Off-diagonal blocks of a commutator with `P`. -/
theorem block_comm {P W : Matrix ι ι ℂ} (hi : P * P = P) :
    (1 - P) * (P * W - W * P) * P = -((1 - P) * W * P) ∧
      P * (P * W - W * P) * (1 - P) = P * W * (1 - P) := by
  have hq1 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hi, sub_self]
  have hq2 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hi, sub_self]
  constructor
  · calc (1 - P) * (P * W - W * P) * P
        = (1 - P) * P * W * P - (1 - P) * W * (P * P) := by noncomm_ring
      _ = -((1 - P) * W * P) := by rw [hq1, hi]; noncomm_ring
  · calc P * (P * W - W * P) * (1 - P)
        = (P * P) * W * (1 - P) - P * W * (P * (1 - P)) := by noncomm_ring
      _ = P * W * (1 - P) := by rw [hi, hq2]; noncomm_ring

section Point

variable {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (S : Set ℝ) {g : ℝ} (hg0 : 0 ≤ g)
  (hgap : GapFor hA S g)

include hg0 hgap in
/-- JRS07's Lemma 7 for an off-diagonal solution of `[A, Z] = [P, W]`: `‖Z‖ ≤ √m ‖W‖/g`. -/
theorem norm_le_of_comm {Z W : Matrix ι ι ℂ}
    (h1 : hermFun hA (ind S) * Z * hermFun hA (ind S) = 0)
    (h2 : (1 - hermFun hA (ind S)) * Z * (1 - hermFun hA (ind S)) = 0)
    (hc : A * Z - Z * A = hermFun hA (ind S) * W - W * hermFun hA (ind S)) :
    ‖Z‖ ≤ √((bandSet hA S).card : ℝ) * ‖W‖ / g := by
  have hi := hermFun_ind_idempotent hA S
  have hs := hermFun_ind_isHermitian hA S
  have hq := one_sub_proj hs hi
  have hb := block_comm (W := W) hi
  refine norm_le_of_blocks hs hi h1 h2 (by positivity) ?_ ?_
  · refine (norm_block_le hA S hg0 hgap Z).trans ?_
    rw [hc, hb.1, norm_neg]
    gcongr
    exact norm_sandwich (norm_le_one_of_proj hq.1 hq.2) (norm_le_one_of_proj hs hi)
  · refine (norm_block_le' hA S hg0 hgap Z).trans ?_
    rw [hc, hb.2]
    gcongr
    exact norm_sandwich (norm_le_one_of_proj hs hi) (norm_le_one_of_proj hq.1 hq.2)

include hg0 hgap in
/-- **The four lines of JRS07's Lemma 8**, at one `s`. Here `Ad`, `Add` are `Ḣ`, `Ḧ`; `Pd`, `Pdd` are
`Ṗ`, `P̈`; `Y` is `(Ṗ)~` and `Yd` its derivative. -/
theorem lemma8 {Ad Add Pd Pdd Y Yd : Matrix ι ι ℂ}
    (hPd1 : hermFun hA (ind S) * Pd * hermFun hA (ind S) = 0)
    (hPd2 : (1 - hermFun hA (ind S)) * Pd * (1 - hermFun hA (ind S)) = 0)
    (hcPd : A * Pd - Pd * A = hermFun hA (ind S) * Ad - Ad * hermFun hA (ind S))
    (hcPdd : A * Pdd - Pdd * A =
      hermFun hA (ind S) * Add - Add * hermFun hA (ind S) + (2 : ℂ) • (Pd * Ad - Ad * Pd))
    (hY1 : hermFun hA (ind S) * Y * hermFun hA (ind S) = 0)
    (hY2 : (1 - hermFun hA (ind S)) * Y * (1 - hermFun hA (ind S)) = 0)
    (hcY : A * Y - Y * A = hermFun hA (ind S) * Pd - Pd * hermFun hA (ind S))
    (hcYd : A * Yd - Yd * A =
      hermFun hA (ind S) * Pdd - Pdd * hermFun hA (ind S) - (Ad * Y - Y * Ad)) :
    ‖Pd‖ ≤ √((bandSet hA S).card : ℝ) * ‖Ad‖ / g ∧
      ‖Y‖ ≤ √((bandSet hA S).card : ℝ) * ‖Pd‖ / g ∧
      ‖(1 - hermFun hA (ind S)) * Pdd * hermFun hA (ind S)‖ ≤
        √((bandSet hA S).card : ℝ) * ‖Add‖ / g +
          4 * ((bandSet hA S).card : ℝ) * ‖Ad‖ ^ 2 / g ^ 2 ∧
      ‖(1 - hermFun hA (ind S)) * Yd * hermFun hA (ind S)‖ ≤
        √((bandSet hA S).card : ℝ) * ‖(1 - hermFun hA (ind S)) * Pdd * hermFun hA (ind S)‖ / g +
          2 * ((bandSet hA S).card : ℝ) * (‖Ad‖ * ‖Pd‖) / g ^ 2 := by
  have hi := hermFun_ind_idempotent hA S
  have hs := hermFun_ind_isHermitian hA S
  have hq := one_sub_proj hs hi
  have hPn := norm_le_one_of_proj hs hi
  have hQn := norm_le_one_of_proj hq.1 hq.2
  have hm : √((bandSet hA S).card : ℝ) * √((bandSet hA S).card : ℝ) = ((bandSet hA S).card : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hL1 := norm_le_of_comm hA S hg0 hgap hPd1 hPd2 hcPd
  have hL2 := norm_le_of_comm hA S hg0 hgap hY1 hY2 hcY
  have hb3 := norm_block_le hA S hg0 hgap Pdd
  have hb4 := norm_block_le hA S hg0 hgap Yd
  rw [hcPdd] at hb3
  rw [hcYd] at hb4
  set P := hermFun hA (ind S)
  set t := √((bandSet hA S).card : ℝ) with ht
  set c := ((bandSet hA S).card : ℝ) with hc
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hcom : ∀ X Z : Matrix ι ι ℂ, ‖(1 - P) * (X * Z - Z * X) * P‖ ≤ 2 * (‖X‖ * ‖Z‖) := by
    intro X Z
    refine (norm_sandwich hQn hPn).trans ((norm_sub_le _ _).trans ?_)
    have h1 := norm_mul_le X Z
    have h2 := norm_mul_le Z X
    linarith [mul_comm ‖X‖ ‖Z‖]
  refine ⟨hL1, hL2, ?_, ?_⟩
  · have e : (1 - P) * (P * Add - Add * P + (2 : ℂ) • (Pd * Ad - Ad * Pd)) * P =
        (1 - P) * (P * Add - Add * P) * P + (2 : ℂ) • ((1 - P) * (Pd * Ad - Ad * Pd) * P) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    have hn : ‖(1 - P) * (P * Add - Add * P + (2 : ℂ) • (Pd * Ad - Ad * Pd)) * P‖ ≤
        ‖Add‖ + 2 * (2 * (‖Pd‖ * ‖Ad‖)) := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [(block_comm hi).1, norm_neg]
        exact norm_sandwich hQn hPn
      · rw [norm_smul]
        have : ‖(2 : ℂ)‖ = 2 := by simp
        rw [this]
        exact mul_le_mul_of_nonneg_left (hcom _ _) (by norm_num)
    calc _ ≤ t * ‖(1 - P) * (P * Add - Add * P + (2 : ℂ) • (Pd * Ad - Ad * Pd)) * P‖ / g := hb3
      _ ≤ t * (‖Add‖ + 2 * (2 * ((t * ‖Ad‖ / g) * ‖Ad‖))) / g := by
          gcongr
          refine hn.trans ?_
          gcongr
      _ = t * ‖Add‖ / g + 4 * c * ‖Ad‖ ^ 2 / g ^ 2 := by
          rw [← hm]
          ring
  · have e : (1 - P) * (P * Pdd - Pdd * P - (Ad * Y - Y * Ad)) * P =
        (1 - P) * (P * Pdd - Pdd * P) * P - (1 - P) * (Ad * Y - Y * Ad) * P := by
      simp only [mul_sub, sub_mul]
    have hn : ‖(1 - P) * (P * Pdd - Pdd * P - (Ad * Y - Y * Ad)) * P‖ ≤
        ‖(1 - P) * Pdd * P‖ + 2 * (‖Ad‖ * ‖Y‖) := by
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hcom _ _))
      rw [(block_comm hi).1, norm_neg]
    calc _ ≤ t * ‖(1 - P) * (P * Pdd - Pdd * P - (Ad * Y - Y * Ad)) * P‖ / g := hb4
      _ ≤ t * (‖(1 - P) * Pdd * P‖ + 2 * (‖Ad‖ * (t * ‖Pd‖ / g))) / g := by
          gcongr
          refine hn.trans ?_
          gcongr
      _ = t * ‖(1 - P) * Pdd * P‖ / g + 2 * c * (‖Ad‖ * ‖Pd‖) / g ^ 2 := by
          rw [← hm]
          ring

end Point

/-- **The sum `4 + 1 + 2 = 7`**, with `t = √m`, `i = 1/g`: from `‖Ṗ‖ ≤ √m‖Ḣ‖/g` and
`‖QP̈P‖ ≤ √m‖Ḧ‖/g + 4m‖Ḣ‖²/g²`, the integrand of the first form is at most that of the second. -/
theorem integrand_le {a d dd x t g m : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g) (hm : t * t = m) (hd : 0 ≤ d)
    (ha0 : 0 ≤ a) (ha : a ≤ t * d / g) (hx : x ≤ t * dd / g + 4 * m * d ^ 2 / g ^ 2) :
    t * (x + a ^ 2) / g + 2 * m * (d * a) / g ^ 2 ≤ m * dd / g ^ 2 + 7 * m * t * d ^ 2 / g ^ 3 := by
  subst hm
  have hi : 0 ≤ g⁻¹ := inv_nonneg.2 hg
  have h2 : a ^ 2 ≤ (t * d / g) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have e1 : t * (x + a ^ 2) / g + 2 * (t * t) * (d * a) / g ^ 2 =
      t * g⁻¹ * x + t * g⁻¹ * a ^ 2 + 2 * (t * t) * d * g⁻¹ ^ 2 * a := by
    simp only [div_eq_mul_inv, inv_pow]
    ring
  have e2 : (t * t) * dd / g ^ 2 + 7 * (t * t) * t * d ^ 2 / g ^ 3 =
      t * g⁻¹ * (t * dd / g + 4 * (t * t) * d ^ 2 / g ^ 2) + t * g⁻¹ * (t * d / g) ^ 2 +
        2 * (t * t) * d * g⁻¹ ^ 2 * (t * d / g) := by
    simp only [div_eq_mul_inv, inv_pow]
    ring
  rw [e1, e2]
  have h3 := mul_le_mul_of_nonneg_left hx (mul_nonneg ht hi)
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg ht hi)
  have h5 := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 2 * (t * t) * d * g⁻¹ ^ 2 by positivity)
  linarith

/-- The boundary term: `√m‖Ṗ‖/g ≤ m‖Ḣ‖/g²`. -/
theorem boundary_le {a d t g m : ℝ} (ht : 0 ≤ t) (hg : 0 ≤ g) (hm : t * t = m)
    (ha : a ≤ t * d / g) : t * a / g ≤ m * d / g ^ 2 := by
  subst hm
  have hi : 0 ≤ g⁻¹ := inv_nonneg.2 hg
  have h := mul_le_mul_of_nonneg_left ha (mul_nonneg ht hi)
  calc t * a / g = t * g⁻¹ * a := by rw [div_eq_mul_inv]; ring
    _ ≤ t * g⁻¹ * (t * d / g) := h
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

end QCertBench.ADIABATIC
