import QCertBench.CTDTWALK.Statement

/-!
# CTDTWALK: sanity checks (the hypotheses can hold together)

* The one-edge graph `H = [[0, 1], [1, 0]]` (`abs(H) = H`, `‖abs(H)‖ = 1`, `|d⟩ = (1, 1)`, roots
  `r = H`) is an input. So `Construction`'s and `Theorem2`'s hypotheses hold (any `τ`, in particular
  `τ = 0`); with `ε = 1/2` those of `LazyWalk` hold, including its Theorem 1 part with the unit
  eigenvector `(1, 1)/√2` of `εH/‖abs(H)‖` and `λ = 1/2`; and with `t = δ = 1`, `τ = 2` those of
  `Eq26`.
* `exH = [[1, −1], [−1, 1]]` (`‖abs(H)‖ = 2`, roots `exR`) is an input with the unit eigenvector
  `(1, 1)/√2` of `H/2` and `λ = 0`, so `Theorem1`'s hypotheses hold with `|λ| < 1`.
* `H = (1)` is an input (the instance of `PrintedEq17`).
-/

namespace QCertBench.CTDTWALK

open Matrix
open QCertBench.QUBITIZATION (mv)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

/-- The one-edge graph. -/
def edgeH : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

lemma edgeH_conj_mul : edgeHᴴ * edgeH = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [edgeH, Matrix.mul_apply, Fin.sum_univ_two]

lemma norm_edgeH : ‖edgeH‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self edgeH
  rw [edgeH_conj_mul, norm_one] at h
  nlinarith [norm_nonneg edgeH]

lemma absMat_edgeH : absMat edgeH = edgeH := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [absMat, edgeH]

lemma edge_isInput : IsInput edgeH (fun _ => 1) edgeH := by
  refine ⟨?_, ?_, fun _ => one_pos, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [edgeH]
  · rw [absMat_edgeH, norm_edgeH]; exact one_pos
  · rw [absMat_edgeH, norm_edgeH]
    ext i
    fin_cases i <;> simp [edgeH, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [edgeH]

/-- `(1, 1)/√2`. -/
def unifX : EuclideanSpace ℂ (Fin 2) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

lemma unifX_eq : unifX = exX := rfl

lemma norm_unifX : ‖unifX‖ = 1 := by
  rw [unifX, norm_smul, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, EuclideanSpace.single]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  norm_num
  field_simp
  exact (abs_of_pos (by positivity)).symm

lemma edge_eigen : mv (((1 / 2 : ℝ) : ℂ) • hNorm edgeH) unifX = ((1 / 2 : ℝ) : ℂ) • unifX := by
  rw [hNorm, absMat_edgeH, norm_edgeH]
  ext i
  fin_cases i <;>
    simp [mv, unifX, edgeH, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.single, Pi.single_apply]

/-- All hypotheses of `Construction`, `Theorem2` (for every `τ`), `LazyWalk` (with its Theorem 1
part, `ε = λ = 1/2`) and `Eq26` (`t = δ = 1`, `τ = 2`) hold for the one-edge graph. -/
theorem edge_hyps :
    IsInput edgeH (fun _ => 1) edgeH ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      |(1 / 2 : ℝ)| < 1 ∧ ‖unifX‖ = 1 ∧
      mv (((1 / 2 : ℝ) : ℂ) • hNorm edgeH) unifX = ((1 / 2 : ℝ) : ℂ) • unifX ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      ‖edgeH‖ * 1 * Real.sqrt ((1 + (Real.pi / 2 - 1) * ‖edgeH‖ * 1) / 1) ≤ ((2 : ℕ) : ℝ) ∧
      ‖absMat edgeH‖ * 1 ≤ ((2 : ℕ) : ℝ) := by
  refine ⟨edge_isInput, by norm_num, by norm_num, by rw [abs_of_pos (by norm_num)]; norm_num,
    norm_unifX, edge_eigen, one_pos, one_pos, ?_, ?_⟩
  · rw [norm_edgeH]
    have hpi := Real.pi_lt_four
    have h1 : (1 + (Real.pi / 2 - 1) * 1 * 1) / 1 ≤ 4 := by linarith
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have h2 : Real.sqrt ((1 + (Real.pi / 2 - 1) * 1 * 1) / 1) ≤ 2 :=
      (Real.sqrt_le_sqrt h1).trans h4.le
    push_cast
    linarith
  · rw [absMat_edgeH, norm_edgeH]; norm_num

/-! ## `exH` -/

lemma absMat_exH : absMat exH = !![1, 1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [absMat, exH]

lemma norm_absMat_exH : ‖absMat exH‖ = 2 := by
  rw [absMat_exH]
  set J : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 1] with hJ
  have hsq : Jᴴ * J = (2 : ℂ) • J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hJ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h := Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [hsq, norm_smul] at h
  have hne : ‖J‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp [hJ] at this
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2] at h
  have := mul_right_cancel₀ hne h.symm
  linarith

lemma ex_isInput : IsInput exH exD exR := by
  refine ⟨?_, ?_, fun _ => one_pos, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [exH]
  · rw [norm_absMat_exH]; norm_num
  · rw [norm_absMat_exH, absMat_exH]
    ext i
    fin_cases i <;> simp [exD, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [exR, exH]

lemma ex_eigen : mv (hNorm exH) exX = ((0 : ℝ) : ℂ) • exX := by
  rw [hNorm, norm_absMat_exH]
  ext i
  fin_cases i <;>
    simp [mv, exX, exH, dotProduct, Fin.sum_univ_two, EuclideanSpace.single, Pi.single_apply]

/-- All hypotheses of `Theorem1` hold for `exH` with `λ = 0`. -/
theorem ex_hyps :
    IsInput exH exD exR ∧ |(0 : ℝ)| < 1 ∧ ‖exX‖ = 1 ∧ mv (hNorm exH) exX = ((0 : ℝ) : ℂ) • exX :=
  ⟨ex_isInput, by simp, by rw [← unifX_eq]; exact norm_unifX, ex_eigen⟩

/-- `H = (1)` is an input (the instance of `PrintedEq17`). -/
theorem one_isInput : IsInput (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => 1) (fun _ _ => 1) := by
  have habs : absMat (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
    ext i j
    fin_cases i; fin_cases j; simp [absMat]
  refine ⟨isHermitian_one, ?_, fun _ => one_pos, ?_, ?_⟩
  · rw [habs, norm_one]; exact one_pos
  · rw [habs, norm_one]
    ext i
    fin_cases i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  · intro j k
    obtain rfl := Subsingleton.elim j k
    simp

end

end QCertBench.CTDTWALK
