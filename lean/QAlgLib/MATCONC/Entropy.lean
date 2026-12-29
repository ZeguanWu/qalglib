import QAlgLib.MATCONC.Integral
import QAlgLib.MMW.Spectral

/-!
# MATCONC: quantum relative entropy in exponential coordinates, and Klein's inequality

`Tro11`: J. A. Tropp, *From joint convexity of quantum relative entropy to a concavity theorem of
Lieb*, arXiv:1101.1070v1: for positive definite `X` and `Y`,
`D(X; Y) = tr(X log X − X log Y − (X − Y))` (Definition 2), and `D(X; Y) ≥ 0` (Fact 3, Klein).

Every positive definite matrix is `e^P` for one Hermitian `P`, its logarithm. So `relEnt P Q` is
`D(e^P; e^Q) = tr(e^P(P − Q)) − tr e^P + tr e^Q`, for Hermitian `P` and `Q`, and no matrix logarithm is
needed. With `P = U diag(p) U*`, `Q = V diag(q) V*` and the weights `w_{ji} = |(V*U)_{ji}|²`,
`D(e^P; e^Q) = ∑_{i,j} w_{ji} (e^{p_i}(p_i − q_j) − e^{p_i} + e^{q_j})` (`relEnt_eq_sum`). This is
`Rus07`'s diagonalization of the commuting operators `L_Q` and `R_P` ((10)–(11), p. 4), written out.
Each term is nonnegative, which is Klein's inequality, and each term is the integral of
`(y_j − x_i)²/(y_j + tx_i) · 1/(1 + t)²`, which is `Rus07` (7) (`relEnt_eq_integral`).
-/

namespace QAlgLib.MATCONC

open Matrix MeasureTheory Set QAlgLib.MMW
open scoped ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The trace exponential -/

/-- `tr e^A` (its real part; for Hermitian `A` it is real). -/
def trExp (A : Matrix n n ℂ) : ℝ := (NormedSpace.exp A).trace.re

variable {P Q : Matrix n n ℂ}

lemma exp_eq_specFun (hP : P.IsHermitian) : NormedSpace.exp P = specFun hP Real.exp := by
  simpa using exp_smul_eq_specFun hP 1

/-- Two spectral functions with the same values on the eigenvalues are equal. -/
lemma specFun_congr (hP : P.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ i, f (hP.eigenvalues i) = g (hP.eigenvalues i)) : specFun hP f = specFun hP g := by
  simp only [specFun, h]

/-! ## Two eigenbases -/

/-- The overlap matrix `W = V*U` of the eigenbases of `P = U diag(p) U*` and `Q = V diag(q) V*`. -/
def ovl (hP : P.IsHermitian) (hQ : Q.IsHermitian) : Matrix n n ℂ := star (eU hQ) * eU hP

/-- The weights `w_{ji} = |(V*U)_{ji}|²`. -/
def wt (hP : P.IsHermitian) (hQ : Q.IsHermitian) (j i : n) : ℝ := Complex.normSq (ovl hP hQ j i)

lemma wt_nonneg (hP : P.IsHermitian) (hQ : Q.IsHermitian) (j i : n) : 0 ≤ wt hP hQ j i :=
  Complex.normSq_nonneg _

/-- `Re tr(f(P) g(Q)) = ∑_{i,j} f(p_i) g(q_j) w_{ji}`. -/
lemma ip_specFun_specFun (hP : P.IsHermitian) (hQ : Q.IsHermitian) (f g : ℝ → ℝ) :
    ip (specFun hP f) (specFun hQ g) =
      ∑ i, ∑ j, f (hP.eigenvalues i) * g (hQ.eigenvalues j) * wt hP hQ j i := by
  rw [ip_specFun]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : star (eU hP) * specFun hQ g * eU hP =
      (ovl hP hQ)ᴴ * (diagonal (fun j => ((g (hQ.eigenvalues j) : ℝ) : ℂ)) * ovl hP hQ) := by
    simp only [specFun, ovl, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have h2 : eWeight hP (specFun hQ g) i = ∑ j, g (hQ.eigenvalues j) * wt hP hQ j i := by
    rw [eWeight, h, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diagonal_mul, conjTranspose_apply, wt, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im]
    ring
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `Re tr f(P) = ∑_{i,j} f(p_i) w_{ji}`. -/
lemma re_trace_left (hP : P.IsHermitian) (hQ : Q.IsHermitian) (f : ℝ → ℝ) :
    (specFun hP f).trace.re = ∑ i, ∑ j, f (hP.eigenvalues i) * wt hP hQ j i := by
  have h := ip_specFun_specFun hP hQ f (fun _ => 1)
  rw [specFun_const, Complex.ofReal_one, one_smul, ip_comm, ip_one] at h
  simpa using h

/-- `Re tr g(Q) = ∑_{i,j} g(q_j) w_{ji}`. -/
lemma re_trace_right (hP : P.IsHermitian) (hQ : Q.IsHermitian) (g : ℝ → ℝ) :
    (specFun hQ g).trace.re = ∑ i, ∑ j, g (hQ.eigenvalues j) * wt hP hQ j i := by
  have h := ip_specFun_specFun hP hQ (fun _ => 1) g
  rw [specFun_const, Complex.ofReal_one, one_smul, ip_one] at h
  simpa using h

/-! ## The relative entropy -/

/-- **The quantum relative entropy** `D(X; Y) = tr(X log X − X log Y − (X − Y))` of `Tro11`,
Definition 2, at `X = e^P`, `Y = e^Q`. -/
def relEnt (P Q : Matrix n n ℂ) : ℝ := ip (NormedSpace.exp P) (P - Q) - trExp P + trExp Q

lemma relEnt_eq_sum (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    relEnt P Q = ∑ i, ∑ j, wt hP hQ j i *
      (Real.exp (hP.eigenvalues i) * (hP.eigenvalues i - hQ.eigenvalues j) -
        Real.exp (hP.eigenvalues i) + Real.exp (hQ.eigenvalues j)) := by
  have h1 : ip (NormedSpace.exp P) P =
      ∑ i, ∑ j, Real.exp (hP.eigenvalues i) * hP.eigenvalues i * wt hP hQ j i := by
    have e : NormedSpace.exp P * P = specFun hP (fun x => Real.exp x * x) := by
      rw [specFun_mul, specFun_id, ← exp_eq_specFun]
    rw [ip, e, re_trace_left hP hQ]
  have h2 : ip (NormedSpace.exp P) Q =
      ∑ i, ∑ j, Real.exp (hP.eigenvalues i) * hQ.eigenvalues j * wt hP hQ j i := by
    have e := ip_specFun_specFun hP hQ Real.exp (fun x => x)
    rwa [specFun_id, ← exp_eq_specFun] at e
  have h3 : ip (NormedSpace.exp P) (P - Q) = ip (NormedSpace.exp P) P - ip (NormedSpace.exp P) Q := by
    rw [ip_comm, ip_sub, ip_comm P, ip_comm Q]
  rw [relEnt, h3, h1, h2, trExp, trExp, exp_eq_specFun hP, exp_eq_specFun hQ, re_trace_left hP hQ,
    re_trace_right hP hQ]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Klein's inequality** (`Tro11`, Fact 3): `D(X; Y) ≥ 0`. -/
theorem relEnt_nonneg (hP : P.IsHermitian) (hQ : Q.IsHermitian) : 0 ≤ relEnt P Q := by
  rw [relEnt_eq_sum hP hQ]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (wt_nonneg _ _ _ _) ?_
  set p := hP.eigenvalues i
  set q := hQ.eigenvalues j
  have h1 := Real.add_one_le_exp (q - p)
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos p).le
  rw [← Real.exp_add, add_sub_cancel] at h2
  linarith

/-- The integrand of `Rus07` (7): `Tr (Y − X) (L_Y + tR_X)⁻¹ (Y − X) · 1/(1 + t)²`, written out in the
two eigenbases. -/
def integrand (hP : P.IsHermitian) (hQ : Q.IsHermitian) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, wt hP hQ j i * kern (Real.exp (hP.eigenvalues i)) (Real.exp (hQ.eigenvalues j)) t

lemma integrableOn_integrand (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    IntegrableOn (integrand hP hQ) (Ioi 0) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (integrableOn_kern (Real.exp_pos _) (Real.exp_pos _)).const_mul _

/-- **The integral representation, `Rus07` (7)** (with the term `tr(Y − X)`, which vanishes in `Rus07`
because the traces are equal there, inside `D(X; Y)`). -/
theorem relEnt_eq_integral (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    relEnt P Q = ∫ t in Ioi (0 : ℝ), integrand hP hQ t := by
  have hint : ∀ i j, Integrable (fun t => wt hP hQ j i *
      kern (Real.exp (hP.eigenvalues i)) (Real.exp (hQ.eigenvalues j)) t)
      (volume.restrict (Ioi (0 : ℝ))) := fun i j =>
    (integrableOn_kern (Real.exp_pos _) (Real.exp_pos _)).const_mul _
  simp only [integrand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, relEnt_eq_sum hP hQ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_kern]

end

end QAlgLib.MATCONC
