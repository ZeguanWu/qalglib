import QAlgLib.MATCONC.Entropy

/-!
# MATCONC: joint convexity of quantum relative entropy (Ruskai's proof)

`Rus07` (arXiv:quant-ph/0604206v1) §2.4, p. 5. For `A_j = Y_j − X_j`, every matrix `Λ` and `t ≥ 0`,
(16) reads `0 ≤ ∑_j Tr A_j†(L_{Y_j} + tR_{X_j})⁻¹(A_j) − 2 Re Tr Λ†(∑_j A_j) + Tr Λ† ∑_j (L_{Y_j} + tR_{X_j})(Λ)`,
where the last two terms depend on the sums only; the choice `Λ = (L_{∑Y_j} + tR_{∑X_j})⁻¹(∑_j A_j)`
gives (17), the joint convexity of `Tr A†(L_Y + tR_X)⁻¹(A)`. The integral (7) carries it over to the
relative entropy.

Here `phi t X Y Λ = 2 Re Tr Λ†(Y − X) − Re Tr Λ†YΛ − t Re Tr Λ†ΛX` is the part of (16) with `Λ`. It is
linear in `(X, Y)` (`phi_linear`), at most `quad` = `Tr A†(L_Y + tR_X)⁻¹(A)` (`phi_le`: the nonnegative
square `Tr M†M` of (16), written out in the two eigenbases), and equal to it for Ruskai's `Λ`
(`exists_phi_eq`).
-/

namespace QAlgLib.MATCONC

open Matrix MeasureTheory Set QAlgLib.MMW
open scoped ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The part of `Rus07` (16) with `Λ`, for `A = Y − X`. -/
def phi (t : ℝ) (X Y L : Matrix n n ℂ) : ℝ :=
  2 * (Lᴴ * (Y - X)).trace.re - (Lᴴ * (Y * L)).trace.re - t * (Lᴴ * (L * X)).trace.re

omit [DecidableEq n] in
lemma phi_linear (t a b : ℝ) (X₁ X₂ Y₁ Y₂ L : Matrix n n ℂ) :
    phi t ((a : ℂ) • X₁ + (b : ℂ) • X₂) ((a : ℂ) • Y₁ + (b : ℂ) • Y₂) L =
      a * phi t X₁ Y₁ L + b * phi t X₂ Y₂ L := by
  simp only [phi, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_sub, trace_add, trace_smul, smul_eq_mul, Complex.sub_re, Complex.add_re,
    Complex.re_ofReal_mul]
  ring

omit [DecidableEq n] in
/-- `Re Tr K†N = ∑_{i,j} Re(conj K_{ji} N_{ji})`. -/
lemma re_trace_conjTranspose_mul (K N : Matrix n n ℂ) :
    (Kᴴ * N).trace.re = ∑ i, ∑ j, ((K j i).re * (N j i).re + (K j i).im * (N j i).im) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {P Q : Matrix n n ℂ}

lemma trace_conj_eU (hP : P.IsHermitian) (N : Matrix n n ℂ) :
    (eU hP * N * star (eU hP)).trace = N.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, star_mul_eU, Matrix.one_mul]

/-- `phi` at `Λ = V K U*`, in the two eigenbases. -/
lemma phi_eq_sum (hP : P.IsHermitian) (hQ : Q.IsHermitian) (t : ℝ) (K : Matrix n n ℂ) :
    phi t (NormedSpace.exp P) (NormedSpace.exp Q) (eU hQ * K * star (eU hP)) =
      ∑ i, ∑ j, (2 * (Real.exp (hQ.eigenvalues j) - Real.exp (hP.eigenvalues i)) *
          ((K j i).re * (ovl hP hQ j i).re + (K j i).im * (ovl hP hQ j i).im) -
        (Real.exp (hQ.eigenvalues j) + t * Real.exp (hP.eigenvalues i)) *
          ((K j i).re * (K j i).re + (K j i).im * (K j i).im)) := by
  set U := eU hP with hU
  set V := eU hQ with hV
  set Dx : Matrix n n ℂ := diagonal (fun i => ((Real.exp (hP.eigenvalues i) : ℝ) : ℂ)) with hDx
  set Dy : Matrix n n ℂ := diagonal (fun i => ((Real.exp (hQ.eigenvalues i) : ℝ) : ℂ)) with hDy
  have hX : NormedSpace.exp P = U * (Dx * star U) := by
    rw [exp_eq_specFun hP, specFun, Matrix.mul_assoc]
  have hY : NormedSpace.exp Q = V * (Dy * star V) := by
    rw [exp_eq_specFun hQ, specFun, Matrix.mul_assoc]
  have uU : star U * U = 1 := star_mul_eU hP
  have Uu : U * star U = 1 := eU_mul_star hP
  have vV : star V * V = 1 := star_mul_eU hQ
  have hL : (V * K * star U)ᴴ = U * (Kᴴ * star V) := by
    simp only [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose]
  have cancV : ∀ M : Matrix n n ℂ, star V * (V * M) = M := fun M => by
    rw [← Matrix.mul_assoc, vV, Matrix.one_mul]
  have cancU : ∀ M : Matrix n n ℂ, star U * (U * M) = M := fun M => by
    rw [← Matrix.mul_assoc, uU, Matrix.one_mul]
  have e1 : (V * K * star U)ᴴ * NormedSpace.exp Q = U * (Kᴴ * (Dy * ovl hP hQ)) * star U := by
    rw [hL, hY, ovl]
    simp only [Matrix.mul_assoc, cancV, ← hU, ← hV, Uu, Matrix.mul_one]
  have e2 : (V * K * star U)ᴴ * NormedSpace.exp P = U * (Kᴴ * (ovl hP hQ * Dx)) * star U := by
    rw [hL, hX, ovl]
    simp only [Matrix.mul_assoc, ← hU, ← hV]
  have e3 : (V * K * star U)ᴴ * (NormedSpace.exp Q * (V * K * star U)) =
      U * (Kᴴ * (Dy * K)) * star U := by
    rw [hL, hY]
    simp only [Matrix.mul_assoc, cancV]
  have e4 : (V * K * star U)ᴴ * (V * K * star U * NormedSpace.exp P) =
      U * (Kᴴ * (K * Dx)) * star U := by
    rw [hL, hX]
    simp only [Matrix.mul_assoc, cancV, cancU]
  rw [phi, Matrix.mul_sub, trace_sub, Complex.sub_re, e1, e2, e3, e4, trace_conj_eU, trace_conj_eU,
    trace_conj_eU, trace_conj_eU]
  simp only [re_trace_conjTranspose_mul, hDx, hDy, diagonal_mul, mul_diagonal, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.re_mul_ofReal, Complex.im_mul_ofReal, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `Tr A†(L_Y + tR_X)⁻¹(A)` for `A = Y − X`, `X = e^P`, `Y = e^Q`, in the two eigenbases:
`∑_{i,j} w_{ji} (y_j − x_i)²/(y_j + tx_i)`. -/
def quad (hP : P.IsHermitian) (hQ : Q.IsHermitian) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, wt hP hQ j i * ((Real.exp (hQ.eigenvalues j) - Real.exp (hP.eigenvalues i)) ^ 2 /
    (Real.exp (hQ.eigenvalues j) + t * Real.exp (hP.eigenvalues i)))

lemma integrand_eq (hP : P.IsHermitian) (hQ : Q.IsHermitian) (t : ℝ) :
    integrand hP hQ t = quad hP hQ t * (1 / (1 + t) ^ 2) := by
  simp only [integrand, quad, kern, Finset.sum_mul, mul_assoc]

/-- Completing the square for one pair `(j, i)`. -/
lemma square_le {c d k₁ k₂ w₁ w₂ : ℝ} (hc : 0 < c) :
    2 * d * (k₁ * w₁ + k₂ * w₂) - c * (k₁ * k₁ + k₂ * k₂) ≤ (w₁ * w₁ + w₂ * w₂) * (d ^ 2 / c) := by
  have h : (w₁ * w₁ + w₂ * w₂) * (d ^ 2 / c) -
      (2 * d * (k₁ * w₁ + k₂ * w₂) - c * (k₁ * k₁ + k₂ * k₂)) =
      ((c * k₁ - d * w₁) ^ 2 + (c * k₂ - d * w₂) ^ 2) / c := by
    field_simp
    ring
  have h2 : 0 ≤ ((c * k₁ - d * w₁) ^ 2 + (c * k₂ - d * w₂) ^ 2) / c := by positivity
  linarith

/-- **`Rus07` (16)** for one pair `(X, Y)`: `phi ≤ Tr A†(L_Y + tR_X)⁻¹(A)` for every `Λ`. -/
lemma phi_le (hP : P.IsHermitian) (hQ : Q.IsHermitian) {t : ℝ} (ht : 0 ≤ t) (L : Matrix n n ℂ) :
    phi t (NormedSpace.exp P) (NormedSpace.exp Q) L ≤ quad hP hQ t := by
  have hL : L = eU hQ * (star (eU hQ) * L * eU hP) * star (eU hP) := by
    simp only [Matrix.mul_assoc]
    rw [eU_mul_star hP, Matrix.mul_one, ← Matrix.mul_assoc, eU_mul_star hQ, Matrix.one_mul]
  rw [hL, phi_eq_sum hP hQ, quad]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [wt, Complex.normSq_apply]
  have := Real.exp_pos (hQ.eigenvalues j)
  have := Real.exp_pos (hP.eigenvalues i)
  exact square_le (by positivity)

/-- Ruskai's choice `Λ = (L_Y + tR_X)⁻¹(A)` gives equality. -/
lemma exists_phi_eq (hP : P.IsHermitian) (hQ : Q.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    ∃ L, phi t (NormedSpace.exp P) (NormedSpace.exp Q) L = quad hP hQ t := by
  let r : n → n → ℝ := fun j i => (Real.exp (hQ.eigenvalues j) - Real.exp (hP.eigenvalues i)) /
    (Real.exp (hQ.eigenvalues j) + t * Real.exp (hP.eigenvalues i))
  let K : Matrix n n ℂ := Matrix.of fun j i => ((r j i : ℝ) : ℂ) * ovl hP hQ j i
  refine ⟨eU hQ * K * star (eU hP), ?_⟩
  rw [phi_eq_sum hP hQ, quad]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 := Real.exp_pos (hQ.eigenvalues j)
  have h2 := Real.exp_pos (hP.eigenvalues i)
  have h3 : Real.exp (hQ.eigenvalues j) + t * Real.exp (hP.eigenvalues i) ≠ 0 := by positivity
  rw [wt, Complex.normSq_apply]
  simp only [K, r, Matrix.of_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  field_simp
  ring

/-- **Joint convexity of quantum relative entropy** (`Rus07`, Theorem 1, Eq. (4), p. 2; `Tro11`,
Fact 4, after Lindblad): if `X = aX₁ + bX₂` and `Y = aY₁ + bY₂` with `a, b ≥ 0`, then
`D(X; Y) ≤ a D(X₁; Y₁) + b D(X₂; Y₂)`. As in (17), `a + b = 1` is not needed. -/
theorem relEnt_jointly_convex {P₁ P₂ Q₁ Q₂ : Matrix n n ℂ} (hP : P.IsHermitian)
    (hP₁ : P₁.IsHermitian) (hP₂ : P₂.IsHermitian) (hQ : Q.IsHermitian) (hQ₁ : Q₁.IsHermitian)
    (hQ₂ : Q₂.IsHermitian) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : NormedSpace.exp P = (a : ℂ) • NormedSpace.exp P₁ + (b : ℂ) • NormedSpace.exp P₂)
    (hY : NormedSpace.exp Q = (a : ℂ) • NormedSpace.exp Q₁ + (b : ℂ) • NormedSpace.exp Q₂) :
    relEnt P Q ≤ a * relEnt P₁ Q₁ + b * relEnt P₂ Q₂ := by
  have i₁ : Integrable (fun t => a * integrand hP₁ hQ₁ t) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_integrand hP₁ hQ₁).const_mul a
  have i₂ : Integrable (fun t => b * integrand hP₂ hQ₂ t) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_integrand hP₂ hQ₂).const_mul b
  rw [relEnt_eq_integral hP hQ, relEnt_eq_integral hP₁ hQ₁, relEnt_eq_integral hP₂ hQ₂,
    ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  refine setIntegral_mono_on (integrableOn_integrand hP hQ) (i₁.add i₂) measurableSet_Ioi
    fun t ht => ?_
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  obtain ⟨L, hL⟩ := exists_phi_eq hP hQ ht0
  rw [hX, hY, phi_linear] at hL
  have h₁ := mul_le_mul_of_nonneg_left (phi_le hP₁ hQ₁ ht0 L) ha
  have h₂ := mul_le_mul_of_nonneg_left (phi_le hP₂ hQ₂ ht0 L) hb
  have h : quad hP hQ t ≤ a * quad hP₁ hQ₁ t + b * quad hP₂ hQ₂ t := by linarith
  have hw : (0 : ℝ) ≤ 1 / (1 + t) ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right h hw
  simp only [integrand_eq]
  linarith

end

end QAlgLib.MATCONC
