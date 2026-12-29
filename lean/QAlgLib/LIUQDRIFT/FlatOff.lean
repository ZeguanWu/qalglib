import QAlgLib.LIUQDRIFT.FlatDiag

/-!
# LIUQDRIFT, part 2: the off-diagonal part of Eq. (12), by Facts 3 and 2

`Liu26` (arXiv:2610.18589v1), App. B1, p. 15. For a fixed sign vector `σ = s`, `A = K − diag(K)` is a
fixed matrix with zero diagonal, `‖A‖ ≤ 2‖H‖` and rows of squared length at most `‖H‖²`. The block
`X = R_I S_τ A S_τ C_J` is `∑_{z≠z'} f_{zz'}(τ_z, τ_{z'})` (item LIUQDRIFT's `FlatSplit`), so Fact 3
(`cDec_spec`) bounds `Pr(‖X‖ > t)` by `C Pr(C ‖Y‖ > t)` with `Y = R_I S_τ A S_{τ'} C_J`, where the copy
`τ'` is the other half `σ` of the Rademacher family (independent of `τ` and with the same law,
`SignPatterns`). Then, as in the paper:

* **The rows `v_z` of `V = A S_{τ'} C_J`** (`prob_rows_bad_le`): row `z` is the Rademacher series
  `∑_{z'} τ'_{z'} A_{zz'} c_{z'}` of `1 × b` matrices, with variance parameter at most
  `(b/N) ∑_{z'} |A_{zz'}|² ≤ (b/N)‖H‖²` (`varianceParam_row_le`); Fact 2 and a union bound over `z` give
  `max_z ‖v_z‖² ≤ μ₁ = 2(b/N)‖H‖²Λ` except with probability `N(1 + b)e^{−Λ}`.
* **`Y = ∑_z τ_z r_z v_zᵀ`** (`prob_Y_ge`): `∑ B B† ⪯ max_z ‖v_z‖² I_b` and `∑ B† B = (b/N) V†V` with
  `‖V‖ ≤ 2‖H‖` (`varianceParam_Y_le`), and Fact 2 in `τ`, for each such `τ'` (conditioning,
  `prob_le_of_forall`), gives `‖Y‖ < √(2 v₂ Λ)` except with probability `2b e^{−Λ}`.

Together (`prob_off_block_le`): `‖X‖ ≤ C √(2 v₂ Λ)` except with probability
`C (2b + N(1 + b)) e^{−Λ}`.
-/

namespace QAlgLib.LIUQDRIFT

open MeasureTheory ProbabilityTheory Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator ComplexOrder
open QAlgLib.MATCONC (IsRademacherFamily pm)

noncomputable section

/-! ## The constant of Fact 3 -/

/-- The constant `C` of Fact 3 (item MATCONC3 proves it with `C = 978`), fixed once. -/
def cDec : ℝ := Classical.choose MATCONC3.decoupling.{0, 0, 0, 0}

lemma cDec_pos : 0 < cDec := (Classical.choose_spec MATCONC3.decoupling.{0, 0, 0, 0}).1

lemma cDec_spec (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ι : Type) [Fintype ι] [DecidableEq ι] (S : Type) [MeasurableSpace S]
    (τ τ' : ι → Ω → S) (hτ : ∀ y, Measurable (τ y)) (hτ' : ∀ y, Measurable (τ' y))
    (hind : iIndepFun τ P) (hid : IdentDistrib (fun ω y => τ' y ω) (fun ω y => τ y ω) P P)
    (hindep : IndepFun (fun ω y => τ y ω) (fun ω y => τ' y ω) P)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (f : ι → ι → S × S → E) (hf : ∀ y z, Measurable (f y z)) (t : ℝ) (ht : 0 < t) :
    P.real {ω | t < ‖∑ q ∈ Finset.univ.offDiag, f q.1 q.2 (τ q.1 ω, τ q.2 ω)‖} ≤
      cDec * P.real {ω | t < cDec * ‖∑ q ∈ Finset.univ.offDiag, f q.1 q.2 (τ q.1 ω, τ' q.2 ω)‖} :=
  (Classical.choose_spec MATCONC3.decoupling.{0, 0, 0, 0}).2 Ω P ι S τ τ' hτ hτ' hind hid hindep E
    f hf t ht

/-! ## `1 × k` matrices -/

section Rows

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The vector `x` as a `1 × k` matrix. -/
def rowMat (x : k → ℂ) : Matrix Unit k ℂ := Matrix.of fun _ j => x j

lemma norm_unit_matrix (M : Matrix Unit Unit ℂ) : ‖M‖ = ‖M () ()‖ := by
  have e : M = diagonal fun _ => M () () := by
    ext u u'
    cases u
    cases u'
    simp
  conv_lhs => rw [e]
  rw [l2_opNorm_diagonal, pi_norm_const]

omit [DecidableEq k] in
lemma norm_rowMat_mul_conjTranspose (x : k → ℂ) :
    ‖rowMat x * (rowMat x)ᴴ‖ = ∑ j, ‖x j‖ ^ 2 := by
  have h2 : (rowMat x * (rowMat x)ᴴ) () () = ((∑ j, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [rowMat, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Complex.mul_conj' (x j)
  rw [norm_unit_matrix, h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma norm_rowMat_sq (x : k → ℂ) : ‖rowMat x‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 := by
  have h := l2_opNorm_conjTranspose_mul_self (rowMat x)ᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, norm_rowMat_mul_conjTranspose] at h
  rw [sq, ← h]

/-- `‖x̄ xᵀ‖ = ‖x‖²`. -/
lemma norm_vecMulVec_star (x : k → ℂ) : ‖vecMulVec (star x) x‖ = ∑ j, ‖x j‖ ^ 2 := by
  have e : vecMulVec (star x) x = (rowMat x)ᴴ * rowMat x := by
    ext i j
    simp [vecMulVec_apply, rowMat, Matrix.mul_apply, conjTranspose_apply]
  rw [e, l2_opNorm_conjTranspose_mul_self, ← sq, norm_rowMat_sq]

end Rows

variable {r m : ℕ}

/-! ## The variance parameters -/

/-- Row `z` of `A S_s C_J` is `∑_{z'} s_{z'} A_{zz'} c_{z'}ᵀ`. -/
lemma rowMat_eq_sum (A : Op (r + m)) (s : Qubits (r + m) → ℝ) (J : Qubits r)
    (z : Qubits (r + m)) :
    rowMat ((A * signLayer s * colsF (m := m) J) z) =
      ∑ z', s z' • BLOCKFLAT.rankOne (rowMat (A z)) (colsF (m := m) J) z' := by
  rw [← BLOCKFLAT.mul_diagonal_mul_eq_sum]
  ext u j
  simp only [rowMat, Matrix.of_apply, Matrix.mul_apply, signLayer, BOOLORCL.signOracle,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The variance parameter of the series for a row `v_z`: at most `(b/N) ∑_{z'} |A_{zz'}|²`. -/
lemma varianceParam_row_le (A : Op (r + m)) (J : Qubits r) (z : Qubits (r + m)) :
    MATCONC.varianceParam (BLOCKFLAT.rankOne (rowMat (A z)) (colsF (m := m) J)) ≤
      2 ^ m / 2 ^ (r + m) * ∑ z', ‖A z z'‖ ^ 2 := by
  have hβ : (0 : ℝ) ≤ 2 ^ m / 2 ^ (r + m) := by positivity
  unfold MATCONC.varianceParam
  refine max_le ?_ ?_
  · have h : ∑ z', BLOCKFLAT.rankOne (rowMat (A z)) (colsF (m := m) J) z' *
        (BLOCKFLAT.rankOne (rowMat (A z)) (colsF (m := m) J) z')ᴴ =
        ((2 : ℝ) ^ m / 2 ^ (r + m)) • (rowMat (A z) * (rowMat (A z))ᴴ) := by
      rw [← BLOCKFLAT.sum_vecMulVec_col, Finset.smul_sum]
      exact Finset.sum_congr rfl fun z' _ => by
        rw [BLOCKFLAT.rankOne_mul_conjTranspose, sum_norm_sq_colsF]
    rw [h, norm_smul, Real.norm_of_nonneg hβ, norm_rowMat_mul_conjTranspose]
  · have h : ∑ z', (BLOCKFLAT.rankOne (rowMat (A z)) (colsF (m := m) J) z')ᴴ *
        BLOCKFLAT.rankOne (rowMat (A z)) (colsF (m := m) J) z' =
        ∑ z', ‖A z z'‖ ^ 2 • vecMulVec (star ((colsF (m := m) J).row z'))
          ((colsF (m := m) J).row z') := by
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [BLOCKFLAT.conjTranspose_mul_rankOne]
      congr 1
      simp [rowMat]
    rw [h, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z' _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_vecMulVec_star]
    have e : ∑ j, ‖(colsF (m := m) J).row z' j‖ ^ 2 = 2 ^ m / 2 ^ (r + m) :=
      sum_norm_sq_colsF J z'
    rw [e, mul_comm]

/-- The variance parameter of `Y = ∑_z τ_z r_z v_zᵀ`: at most `max(max_z ‖v_z‖², (b/N)‖V‖²)`. -/
lemma varianceParam_Y_le (I : Qubits r) (V : Matrix (Qubits (r + m)) (Qubits m) ℂ) {μ₁ : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hz : ∀ z, ∑ j, ‖V z j‖ ^ 2 ≤ μ₁) :
    MATCONC.varianceParam (BLOCKFLAT.rankOne (rowsF (m := m) I) V) ≤
      max μ₁ (2 ^ m / 2 ^ (r + m) * ‖V‖ ^ 2) := by
  unfold MATCONC.varianceParam
  refine max_le_max ?_ ?_
  · exact BLOCKFLAT.norm_le_of_posSemidef hμ₁
      (posSemidef_sum _ fun ℓ _ => posSemidef_self_mul_conjTranspose _)
      (BLOCKFLAT.posSemidef_sub_sum (rowsF_mul_conjTranspose I) hz)
  · have h : ∑ z, (BLOCKFLAT.rankOne (rowsF (m := m) I) V z)ᴴ *
        BLOCKFLAT.rankOne (rowsF (m := m) I) V z = ((2 : ℝ) ^ m / 2 ^ (r + m)) • (Vᴴ * V) := by
      rw [← BLOCKFLAT.sum_vecMulVec_row, Finset.smul_sum]
      exact Finset.sum_congr rfl fun z _ => by
        rw [BLOCKFLAT.conjTranspose_mul_rankOne, sum_norm_sq_rowsF]
    rw [h, norm_smul, Real.norm_of_nonneg (by positivity), l2_opNorm_conjTranspose_mul_self, sq]

/-! ## Fact 2 for the rows and for `Y` -/

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **One row** (Fact 2): `‖v_z‖² ≤ 2(b/N)h²Λ` except with probability `(1 + b)e^{−Λ}`. -/
lemma prob_row_ge {σ : Qubits (r + m) → Ω → ℝ} (hσ : IsRademacherFamily μ σ) (A : Op (r + m))
    {h : ℝ} (h0 : 0 < h) (hrow : ∀ z, ∑ z', ‖A z z'‖ ^ 2 ≤ h ^ 2) (J : Qubits r)
    (z : Qubits (r + m)) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    μ.real {ω | 2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ <
        ∑ j, ‖(A * signLayer (fun x => σ x ω) * colsF (m := m) J) z j‖ ^ 2} ≤
      (1 + 2 ^ m) * Real.exp (-Λ) := by
  have hv0 : (0 : ℝ) < 2 ^ m / 2 ^ (r + m) * h ^ 2 := by positivity
  have hsub : {ω | 2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ <
        ∑ j, ‖(A * signLayer (fun x => σ x ω) * colsF (m := m) J) z j‖ ^ 2} ⊆
      {ω | √(2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ) ≤
        ‖∑ z', σ z' ω • BLOCKFLAT.rankOne (rowMat (A z)) (colsF (m := m) J) z'‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← rowMat_eq_sum A (fun x => σ x ω) J z]
    rw [← norm_rowMat_sq] at hω
    exact (Real.sqrt_le_left (norm_nonneg _)).2 hω.le
  refine (measureReal_mono hsub).trans ?_
  have hvar : MATCONC.varianceParam (BLOCKFLAT.rankOne (rowMat (A z)) (colsF (m := m) J)) ≤
      2 ^ m / 2 ^ (r + m) * h ^ 2 :=
    (varianceParam_row_le A J z).trans (by gcongr; exact hrow z)
  refine (MATCONC.prob_norm_ge_le _ hσ hvar hv0 (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [Real.sq_sqrt (by positivity), DENSITY.card_qubits, Fintype.card_unit,
    mul_div_cancel_left₀ Λ (mul_pos two_pos hv0).ne']
  norm_num

/-- **All rows**: `max_z ‖v_z‖² ≤ μ₁` except with probability `N(1 + b)e^{−Λ}`. -/
lemma prob_rows_bad_le {σ : Qubits (r + m) → Ω → ℝ} (hσ : IsRademacherFamily μ σ)
    (A : Op (r + m)) {h : ℝ} (h0 : 0 < h) (hrow : ∀ z, ∑ z', ‖A z z'‖ ^ 2 ≤ h ^ 2)
    (J : Qubits r) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    μ.real {ω | ¬∀ z, ∑ j, ‖(A * signLayer (fun x => σ x ω) * colsF (m := m) J) z j‖ ^ 2 ≤
        2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ} ≤
      2 ^ (r + m) * ((1 + 2 ^ m) * Real.exp (-Λ)) := by
  have e : {ω | ¬∀ z, ∑ j, ‖(A * signLayer (fun x => σ x ω) * colsF (m := m) J) z j‖ ^ 2 ≤
        2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ} =
      ⋃ z, {ω | 2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ <
        ∑ j, ‖(A * signLayer (fun x => σ x ω) * colsF (m := m) J) z j‖ ^ 2} := by
    ext ω
    simp [not_le]
  rw [e]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc ∑ z, μ.real {ω | 2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ <
        ∑ j, ‖(A * signLayer (fun x => σ x ω) * colsF (m := m) J) z j‖ ^ 2}
      ≤ ∑ _z : Qubits (r + m), (1 + 2 ^ m) * Real.exp (-Λ) :=
        Finset.sum_le_sum fun z _ => prob_row_ge hσ A h0 hrow J z hΛ
    _ = 2 ^ (r + m) * ((1 + 2 ^ m) * Real.exp (-Λ)) := by
        rw [Finset.sum_const, Finset.card_univ, DENSITY.card_qubits, nsmul_eq_mul]
        push_cast
        ring

/-- **`Y` for fixed rows** (Fact 2 in `τ`): if `max_z ‖v_z‖² ≤ μ₁` and `(b/N)‖V‖² ≤ w`, then
`‖R_I S_τ V‖ < √(2 max(μ₁, w) Λ)` except with probability `2b e^{−Λ}`. -/
lemma prob_Y_ge {τ : Qubits (r + m) → Ω → ℝ} (hτ : IsRademacherFamily μ τ) (I : Qubits r)
    (V : Matrix (Qubits (r + m)) (Qubits m) ℂ) {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁)
    (hz : ∀ z, ∑ j, ‖V z j‖ ^ 2 ≤ μ₁) {w : ℝ} (hw : 2 ^ m / 2 ^ (r + m) * ‖V‖ ^ 2 ≤ w)
    (hw0 : 0 < w) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    μ.real {ω | √(2 * max μ₁ w * Λ) ≤ ‖rowsF (m := m) I * signLayer (fun x => τ x ω) * V‖} ≤
      (2 ^ m + 2 ^ m) * Real.exp (-Λ) := by
  have hvp : MATCONC.varianceParam (BLOCKFLAT.rankOne (rowsF (m := m) I) V) ≤ max μ₁ w :=
    (varianceParam_Y_le I V hμ₁ hz).trans (max_le_max le_rfl hw)
  have hv0 : 0 < max μ₁ w := lt_max_of_lt_right hw0
  have e : ∀ ω, rowsF (m := m) I * signLayer (fun x => τ x ω) * V =
      ∑ z, τ z ω • BLOCKFLAT.rankOne (rowsF (m := m) I) V z := fun ω =>
    BLOCKFLAT.mul_diagonal_mul_eq_sum _ _ fun x => τ x ω
  simp only [e]
  refine (MATCONC.prob_norm_ge_le _ hτ hvp hv0 (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [Real.sq_sqrt (by positivity), DENSITY.card_qubits,
    mul_div_cancel_left₀ Λ (mul_pos two_pos hv0).ne']
  norm_num

/-! ## The off-diagonal block for a fixed sign vector `s` -/

/-- **(B3) for one block pair** (Facts 3 and 2): for a fixed matrix `A` with zero diagonal,
`‖A‖ ≤ 2h` and rows of squared length at most `h²`,
`‖R_I S_τ A S_τ C_J‖ ≤ C √(2 v₂ Λ)`, `v₂ = max(2(b/N)h²Λ, (b/N)(2h)²)`, except with probability
`C (2b e^{−Λ} + N(1 + b)e^{−Λ})`. -/
lemma prob_off_block_le {σ τ : Qubits (r + m) → Ω → ℝ}
    (hστ : IsRademacherFamily μ (Sum.elim σ τ)) (A : Op (r + m)) (hA0 : ∀ z, A z z = 0) {h : ℝ}
    (h0 : 0 < h) (hA : ‖A‖ ≤ 2 * h) (hrow : ∀ z, ∑ z', ‖A z z'‖ ^ 2 ≤ h ^ 2) {Λ : ℝ}
    (hΛ : 0 < Λ) (I J : Qubits r) :
    μ.real {ω | cDec * √(2 * max (2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ)
          (2 ^ m / 2 ^ (r + m) * (2 * h) ^ 2) * Λ) <
        ‖rowsF (m := m) I * signLayer (fun x => τ x ω) * A * signLayer (fun x => τ x ω) *
          colsF (m := m) J‖} ≤
      cDec * ((2 ^ m + 2 ^ m) * Real.exp (-Λ) + 2 ^ (r + m) * ((1 + 2 ^ m) * Real.exp (-Λ))) := by
  have hσ := rademacher_inl hστ
  have hτ := rademacher_inr hστ
  have hβ : (0 : ℝ) < 2 ^ m / 2 ^ (r + m) := by positivity
  set μ₁ := 2 * (2 ^ m / 2 ^ (r + m) * h ^ 2) * Λ with hμ₁
  set w := 2 ^ m / 2 ^ (r + m) * (2 * h) ^ 2 with hw
  set s₂ := √(2 * max μ₁ w * Λ) with hs₂
  have hμ₁0 : 0 ≤ μ₁ := by positivity
  have hw0 : 0 < w := by positivity
  have hs₂0 : 0 < s₂ := Real.sqrt_pos.2 (by positivity)
  set f : Qubits (r + m) → Qubits (r + m) → ℝ × ℝ → Op m := fun z z' p =>
    (p.1 * p.2) • (A z z' • vecMulVec ((rowsF (m := m) I).col z) ((colsF (m := m) J).row z'))
    with hf
  have hfm : ∀ z z', Measurable (f z z') := by
    intro z z'
    simp only [hf]
    fun_prop
  have hX : ∀ ω, rowsF (m := m) I * signLayer (fun x => τ x ω) * A * signLayer (fun x => τ x ω) *
      colsF (m := m) J = ∑ q ∈ Finset.univ.offDiag, f q.1 q.2 (τ q.1 ω, τ q.2 ω) := fun ω =>
    mul_diag_mul_diag_mul_eq_offDiag _ A _ hA0 (fun x => τ x ω) (fun x => τ x ω)
  have hY : ∀ ω, ∑ q ∈ Finset.univ.offDiag, f q.1 q.2 (τ q.1 ω, σ q.2 ω) =
      rowsF (m := m) I * signLayer (fun x => τ x ω) *
        (A * signLayer (fun x => σ x ω) * colsF (m := m) J) := fun ω => by
    have := mul_diag_mul_diag_mul_eq_offDiag (rowsF (m := m) I) A (colsF (m := m) J) hA0
      (fun x => τ x ω) (fun x => σ x ω)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact this.symm
  have ht : 0 < cDec * s₂ := mul_pos cDec_pos hs₂0
  have hdec := cDec_spec Ω μ (Qubits (r + m)) ℝ τ σ hτ.measurable hσ.measurable hτ.indep
    (identDistrib_vec hστ) (indepFun_vec hστ) (Op m) f hfm (cDec * s₂) ht
  have e1 : {ω | cDec * s₂ < ‖rowsF (m := m) I * signLayer (fun x => τ x ω) * A *
        signLayer (fun x => τ x ω) * colsF (m := m) J‖} =
      {ω | cDec * s₂ < ‖∑ q ∈ Finset.univ.offDiag, f q.1 q.2 (τ q.1 ω, τ q.2 ω)‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hX ω]
  have e2 : {ω | cDec * s₂ < cDec * ‖∑ q ∈ Finset.univ.offDiag, f q.1 q.2 (τ q.1 ω, σ q.2 ω)‖} =
      {ω | s₂ < ‖rowsF (m := m) I * signLayer (fun x => τ x ω) *
        (A * signLayer (fun x => σ x ω) * colsF (m := m) J)‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hY ω]
    exact ⟨fun hω => lt_of_mul_lt_mul_left hω cDec_pos.le,
      fun hω => mul_lt_mul_of_pos_left hω cDec_pos⟩
  rw [e1]
  refine hdec.trans ?_
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ cDec_pos.le
  have hcond := prob_le_of_forall hστ
    (fun s' t' => s₂ < ‖rowsF (m := m) I * signLayer t' * (A * signLayer s' * colsF (m := m) J)‖)
    (fun s' => ∀ z, ∑ j, ‖(A * signLayer s' * colsF (m := m) J) z j‖ ^ 2 ≤ μ₁)
    (ε := (2 ^ m + 2 ^ m) * Real.exp (-Λ)) (by positivity) (by
      intro p hp
      have hS : ‖signLayer fun y => pm (p y)‖ ≤ 1 := norm_signLayer_le fun y => by
        cases p y <;> simp [pm]
      have hV : ‖A * signLayer (fun y => pm (p y)) * colsF (m := m) J‖ ≤ 2 * h := by
        calc ‖A * signLayer (fun y => pm (p y)) * colsF (m := m) J‖
            ≤ ‖A * signLayer (fun y => pm (p y))‖ * ‖colsF (m := m) J‖ := l2_opNorm_mul _ _
          _ ≤ (‖A‖ * ‖signLayer fun y => pm (p y)‖) * 1 :=
              mul_le_mul (norm_mul_le _ _) (norm_colsF_le J) (norm_nonneg _) (by positivity)
          _ ≤ (2 * h * 1) * 1 := by gcongr
          _ = 2 * h := by ring
      have hwV : 2 ^ m / 2 ^ (r + m) * ‖A * signLayer (fun y => pm (p y)) * colsF (m := m) J‖ ^ 2 ≤
          w := by
        rw [hw]
        gcongr
      refine le_trans (measureReal_mono ?_ (measure_ne_top μ _))
        (prob_Y_ge hτ I (A * signLayer (fun y => pm (p y)) * colsF (m := m) J) hμ₁0 hp hwV hw0
          hΛ.le)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact hω.le)
  refine hcond.trans (add_le_add le_rfl ?_)
  exact prob_rows_bad_le hσ A h0 hrow J hΛ.le

end

end QAlgLib.LIUQDRIFT
