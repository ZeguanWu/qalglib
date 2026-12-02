import QCertBench.GQSP.Statement
import QCertBench.QSP.Block
import QCertBench.CIRCUIT.Gates

/-!
# GQSP: sanity checks

Checks of the definitions in `QCertBench.GQSP.Statement` and of the non-vacuity of its claims. Not
used by the proof.

* Eq. (6) is unitary, with determinant `−e^{i(λ+φ)}`; so `R(0, 0, 0)` is not in `SU(2)`
  (`rotR_det`, `rotR_zero_det`).
* `d = 0`: (7) is `R(θ_0, φ_0, λ)`, with first block column
  `(e^{i(λ+φ_0)} cos θ_0, e^{iλ} sin θ_0)` (`gqspOp_zero`, `zero_column`).
* `P = x`, `Q = 0` meet Theorem 3's conditions for `d = 1`, and `P = x` meets (29); every `Q` with
  `|x|² + |Q|² = 1` on `𝕋` vanishes there, so the printed `deg(P) = deg(Q)` of Theorem 4 fails for
  `P = x` (`x_pair`, `x_bounded`, `x_complement_vanishes`).
* `P = 1/2` meets the hypotheses of `Theorem4Exact` and `Corollary5` at once (`half_hyps`).
* The black box can be unitary (`unitary_one`); the program for `d = 2` makes two queries
  (`queries_two`).
-/

namespace QCertBench.GQSP.Sanity

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.Query QCertBench.GQSP

noncomputable section

lemma exp_mul_I_add (a b : ℝ) :
    Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma cos_sq_add_sin_sq_C (θ : ℝ) : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
    Complex.ofReal_one]

/-- `det R(θ, φ, λ) = −e^{i(λ+φ)}`. -/
theorem rotR_det (θ φ lam : ℝ) :
    (rotR θ φ lam).det = -Complex.exp (((lam + φ : ℝ) : ℂ) * Complex.I) := by
  rw [rotR, Matrix.det_fin_two_of, exp_mul_I_add lam φ]
  linear_combination
    (-(Complex.exp ((lam : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I))) *
      cos_sq_add_sin_sq_C θ

/-- `R(0, 0, 0) = diag(1, −1)` has determinant `−1`, so it is not in `SU(2)`. -/
theorem rotR_zero_det : (rotR 0 0 0).det = -1 := by
  rw [rotR_det]
  simp

/-- A `2 × 2` matrix of the shape of Eq. (6) is unitary. -/
lemma unitary_of {a b e c s : ℂ} (ha : a * star a = 1) (hb : b * star b = 1)
    (he : e * star e = 1) (hc : star c = c) (hs : star s = s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hab : a * star e = b) : !![a * c, b * s; e * s, -c] ∈ unitaryGroup (Fin 2) ℂ := by
  have hab' : e * star a = star b := by rw [← hab, star_mul', star_star, mul_comm]
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_mul'] <;>
    simp only [Complex.star_def] at ha hb he hc hs hab hab' ⊢ <;>
    (try simp only [hc, hs])
  · linear_combination c ^ 2 * ha + s ^ 2 * hb + hcs
  · linear_combination c * s * hab
  · linear_combination s * c * hab'
  · linear_combination s ^ 2 * he + hcs

lemma exp_mul_star (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) * star (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- Eq. (6) is unitary. -/
theorem rotR_mem_unitaryGroup (θ φ lam : ℝ) : rotR θ φ lam ∈ unitaryGroup (Fin 2) ℂ := by
  have hE : Complex.exp (((lam + φ : ℝ) : ℂ) * Complex.I) * star (Complex.exp ((lam : ℂ) * Complex.I)) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [exp_mul_I_add lam φ]
    linear_combination Complex.exp ((φ : ℂ) * Complex.I) * exp_mul_star lam
  exact unitary_of (exp_mul_star _) (exp_mul_star _) (exp_mul_star _) (Complex.conj_ofReal _)
    (Complex.conj_ofReal _) (cos_sq_add_sin_sq_C θ) hE

/-- At `d = 0`, (7) is `R(θ_0, φ_0, λ)`. -/
theorem gqspOp_zero {k : ℕ} (U : Op k) (θ φ : Fin 1 → ℝ) (lam : ℝ) :
    gqspOp U θ φ lam = QSP.anc (rotR (θ 0) (φ 0) lam) 1 := by
  simp [gqspOp]

/-- At `d = 0`, the first block column of (7) is the constant pair
`(e^{i(λ+φ_0)} cos θ_0, e^{iλ} sin θ_0)` (MW23 (8)). -/
theorem zero_column {k : ℕ} (U : Op k) (θ φ : Fin 1 → ℝ) (lam : ℝ) :
    FirstColumn (gqspOp U θ φ lam)
      (aeval U (C (Complex.exp (((lam + φ 0 : ℝ) : ℂ) * Complex.I) * (Real.cos (θ 0) : ℂ))))
      (aeval U (C (Complex.exp ((lam : ℂ) * Complex.I) * (Real.sin (θ 0) : ℂ)))) := by
  intro ψ
  rw [gqspOp_zero, QSP.act_anc_tensor, act_op1_ket, act_one, tensor_add_left, tensor_smul_left,
    tensor_smul_left, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, act_smul, act_smul, act_one, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, tensor_smul_right,
    tensor_smul_right]
  simp [rotR]

/-- `P = x`, `Q = 0` meet Theorem 3's conditions for `d = 1`. -/
theorem x_pair : (X : ℂ[X]).natDegree ≤ 1 ∧ (0 : ℂ[X]).natDegree ≤ 1 ∧ OnCircle X 0 := by
  refine ⟨natDegree_X_le, by simp, ?_⟩
  intro z hz
  simp [hz]

/-- `P = x` meets (29). -/
theorem x_bounded : BoundedOnCircle X := by
  intro z hz
  simp [hz]

/-- For `P = x`, every `Q` with `|P|² + |Q|² = 1` on `𝕋` vanishes on `𝕋` (so `Q = 0`, and the printed
`deg(P) = deg(Q)` fails). -/
theorem x_complement_vanishes (Q : ℂ[X]) (h : OnCircle X Q) (z : ℂ) (hz : ‖z‖ = 1) :
    Q.eval z = 0 := by
  have := h z hz
  simp only [eval_X, hz, one_pow] at this
  have h0 : ‖Q.eval z‖ ^ 2 = 0 := by linarith
  simpa using h0

/-- `P = 1/2` meets the hypotheses of `Theorem4Exact` and `Corollary5` (with `d = 0`). -/
theorem half_hyps :
    (C (1 / 2 : ℂ)).natDegree = 0 ∧ BoundedOnCircle (C (1 / 2 : ℂ)) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(C (1 / 2 : ℂ)).eval z‖ ^ 2 < 1 := by
  have h : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  refine ⟨natDegree_C _, fun z _ => ?_, 1, by simp, ?_⟩ <;> rw [eval_C, h] <;> norm_num

/-- The black box can be a unitary on any number of qubits. -/
theorem unitary_one (k : ℕ) : (1 : Op k) ∈ unitaryGroup (Qubits k) ℂ :=
  one_mem _

/-- The program of Fig. 2 for `d = 2` makes two queries. -/
theorem queries_two (θ φ : Fin 3 → ℝ) (lam : ℝ) : (gqspProgram 0 θ φ lam).queries = 2 := by
  rfl

end

end QCertBench.GQSP.Sanity
