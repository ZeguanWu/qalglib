import QCertBench.CASQLSP.Statement
import QCertBench.QLSP.Sanity
import QCertBench.BLOCKENC.Main
import QCertBench.QUBSIM.Program

/-!
# CASQLSP: the hypotheses of Theorem 19 can hold together (sanity)

Written before the freeze (AGENTS.md §3 step 2.3). Theorem 19 quantifies over `κ ≥ 1`, `ε ∈ (0, 1/2]`,
the matrix `A`, the vector `b` and the oracles `U_b`, `U_A`; `SolvesGen` and `RepeatCost` are vacuous
unless their hypotheses can hold together. They can:

* **`κ = 1`, `A` unitary** (`hypotheses_unitary`): for every `n`, every unitary `A` (Hermitian or
  not) satisfies `IsCondMatrix 1 A`, with `‖A‖ = ‖A⁻¹‖ = 1` (the printed equalities), and is its
  own exact `(1, 0, 0)`-block-encoding (`s = 0`); every unit `b` has a preparation `U_b`.
* **A `2 × 2` matrix, every `κ ≥ 1`** (`hypotheses_diag`): `A = diag(1, 1/κ)` on one qubit
  satisfies `IsCondMatrix κ A` with the printed equalities `‖A‖ = 1`, `‖A⁻¹‖ = κ`, and the controlled
  rotation `diagEnc κ` (control on the system qubit, `R_y(2 arccos(1/κ))` on the ancilla) is an
  exact `(1, 1, 0)`-block-encoding of it.

The success criterion is not trivial: item `QLSP`'s `not_isApproxOutput_of_orthogonal` shows that
`IsApproxOutput ε` rejects an output orthogonal to `|x⟩ ⊗ |γ⟩` for every `γ` when `ε < √2`, and here
`ε ≤ 1/2`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.StatePrep QCertBench.QLSP
  QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## `κ = 1`: unitary matrices -/

/-- The inverse of a unitary matrix is its conjugate transpose. -/
lemma inv_eq_conjTranspose_of_unitary {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    U⁻¹ = Uᴴ :=
  Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.1 hU)

/-- A unitary matrix has `L²` operator norm `1`. -/
lemma norm_unitary {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) : ‖U‖ = 1 :=
  CStarRing.norm_of_mem_unitary hU

/-- **`κ = 1`**: every unitary `A` satisfies `IsCondMatrix 1 A`, with the printed equalities
`‖A‖ = 1 = ‖A⁻¹‖`. -/
theorem isCondMatrix_unitary {n : ℕ} {A : Op n} (hA : A ∈ unitaryGroup (Qubits n) ℂ) :
    IsCondMatrix 1 A ∧ ‖A‖ = 1 ∧ ‖A⁻¹‖ = 1 := by
  have h1 : ‖A‖ = 1 := norm_unitary hA
  have h2 : ‖A⁻¹‖ = 1 := by
    rw [inv_eq_conjTranspose_of_unitary hA]
    exact norm_unitary (Unitary.star_mem hA)
  exact ⟨⟨le_rfl, (Matrix.isUnit_iff_isUnit_det A).2 (Matrix.UnitaryGroup.det_isUnit ⟨A, hA⟩),
    h1.le, h2.le⟩, h1, h2⟩

/-- **All hypotheses of `SolvesGen` and `RepeatCost` hold together at `κ = 1`**, for every `n`, every
unitary `A` and every unit `b`, with `s = 0` and `U_A = A`. -/
theorem hypotheses_unitary {n : ℕ} {A : Op n} (hA : A ∈ unitaryGroup (Qubits n) ℂ) {b : State n}
    (hb : ‖b‖ = 1) :
    ∃ B : Op (n + 0), IsCondMatrix 1 A ∧ IsStatePrep b B ∧
      HasBlockEnc 0 A (fun _ => trivialEnc A) ∧
      (∀ i : Unit, (fun _ : Unit => trivialEnc A) i ∈ unitaryGroup (Qubits (0 + n)) ℂ) := by
  obtain ⟨B, hB, -⟩ := exists_isStatePrep (g := 0) (γ := ket 0) hb (norm_ket 0)
  have hBE : IsBlockEncoding 1 0 0 A (trivialEnc A) := BLOCKENC.trivial n A hA
  exact ⟨B, (isCondMatrix_unitary hA).1, hB, hBE, fun _ => hBE.1⟩

/-! ## A `2 × 2` matrix: `diag(1, 1/κ)` -/

/-- The diagonal of `diag(1, 1/κ)` on one qubit. -/
def diagVec (κ : ℝ) : Qubits 1 → ℂ :=
  fun y => if y 0 = 0 then 1 else ((κ⁻¹ : ℝ) : ℂ)

/-- `A = diag(1, 1/κ)`. -/
def diagA (κ : ℝ) : Op 1 :=
  diagonal (diagVec κ)

/-- The wires of `diagEnc`: the control of the controlled rotation on wire `1` (the system qubit),
its target on wire `0` (the ancilla). -/
def swapW : Fin (1 + 1) ↪ Fin (1 + 1) :=
  (Equiv.swap (0 : Fin (1 + 1)) 1).toEmbedding

/-- `U_A` for `diag(1, 1/κ)`: controlled `R_y(2 arccos(1/κ))` with the system qubit as control and
the ancilla as target. -/
def diagEnc (κ : ℝ) : Op (1 + 1) :=
  embed swapW (controlled (Gate.Ry (2 * Real.arccos κ⁻¹)).mat)

lemma qubits1_ext {y y' : Qubits 1} (h : y 0 = y' 0) : y = y' := by
  funext i
  rw [Fin.fin_one_eq_zero i, h]

lemma agree_swapW (x y : Qubits (1 + 1)) : Agree swapW x y := by
  intro j hj
  exact (hj (Equiv.swap (0 : Fin (1 + 1)) 1 j) (by simp [swapW])).elim

lemma norm_diagVec {κ : ℝ} (hκ : 1 ≤ κ) : ‖diagVec κ‖ = 1 := by
  have hk0 : 0 < κ⁻¹ := inv_pos.2 (by linarith)
  have hk1 : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκ
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y => ?_
    unfold diagVec
    split_ifs
    · simp
    · rw [Complex.norm_real, Real.norm_of_nonneg hk0.le]; exact hk1
  · have h := norm_le_pi_norm (diagVec κ) 0
    simpa [diagVec] using h

lemma diagVec_isUnit {κ : ℝ} (hκ : 1 ≤ κ) : IsUnit (diagVec κ) := by
  refine Pi.isUnit_iff.2 fun y => ?_
  unfold diagVec
  split_ifs
  · exact isUnit_one
  · refine Ne.isUnit ?_
    exact_mod_cast (inv_pos.2 (by linarith : (0 : ℝ) < κ)).ne'

lemma norm_diagVec_inv {κ : ℝ} (hκ : 1 ≤ κ) : ‖(diagVec κ)⁻¹‖ = κ := by
  have hk0 : 0 < κ := by linarith
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg hk0.le).2 fun y => ?_
    rw [Pi.inv_apply]
    unfold diagVec
    split_ifs
    · simp; linarith
    · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hk0).le, inv_inv]
  · have h := norm_le_pi_norm (diagVec κ)⁻¹ (fun _ => 1)
    have e : (diagVec κ)⁻¹ (fun _ => 1) = ((κ : ℝ) : ℂ) := by
      rw [Pi.inv_apply]; simp [diagVec]
    rw [e, Complex.norm_real, Real.norm_of_nonneg hk0.le] at h
    exact h

/-- **`diag(1, 1/κ)`** satisfies `IsCondMatrix κ`, with the printed equalities `‖A‖ = 1` and
`‖A⁻¹‖ = κ`. -/
theorem isCondMatrix_diag {κ : ℝ} (hκ : 1 ≤ κ) :
    IsCondMatrix κ (diagA κ) ∧ ‖diagA κ‖ = 1 ∧ ‖(diagA κ)⁻¹‖ = κ := by
  have hu := diagVec_isUnit hκ
  have hinv : (diagA κ)⁻¹ = diagonal (diagVec κ)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagA, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext y
    exact inv_mul_cancel₀ (hu.map (Pi.evalMonoidHom (fun _ => ℂ) y)).ne_zero
  have h1 : ‖diagA κ‖ = 1 := by rw [diagA, l2_opNorm_diagonal, norm_diagVec hκ]
  have h2 : ‖(diagA κ)⁻¹‖ = κ := by rw [hinv, l2_opNorm_diagonal, norm_diagVec_inv hκ]
  refine ⟨⟨hκ, ?_, h1.le, h2.le⟩, h1, h2⟩
  exact (Matrix.isUnit_diagonal).2 hu

lemma diagEnc_mem {κ : ℝ} : diagEnc κ ∈ unitaryGroup (Qubits (1 + 1)) ℂ :=
  embed_mem_unitaryGroup _ (controlled_mem_unitaryGroup (gates_unitary 1 (Gate.Ry _)).1)

/-- The block of `diagEnc κ` over its ancilla (wire `0`) is `diag(1, cos(arccos(1/κ)))`. -/
lemma block_diagEnc (κ : ℝ) :
    block (diagEnc κ) =
      diagonal fun y : Qubits 1 => if y 0 = 0 then 1 else ((Real.cos (Real.arccos κ⁻¹) : ℝ) : ℂ) := by
  ext y y'
  rw [block_apply, diagEnc, embed_apply, if_pos (agree_swapW _ _), QUBSIM.controlled_apply]
  have hw0 : swapW (Fin.castAdd 1 0) = 1 := rfl
  have hw1 : swapW (Fin.natAdd 1 0) = 0 := rfl
  have hc : ∀ z : Qubits 1, ((Fin.append (0 : Qubits 1) z) ∘ swapW) (Fin.castAdd 1 0) = z 0 := by
    intro z
    simp only [Function.comp_apply, hw0]
    exact Fin.append_right _ _ 0
  have ht : ∀ z : Qubits 1, (fun j : Fin 1 => ((Fin.append (0 : Qubits 1) z) ∘ swapW) (Fin.natAdd 1 j)) =
      (0 : Qubits 1) := by
    intro z
    funext j
    rw [Fin.fin_one_eq_zero j]
    simp only [Function.comp_apply, hw1]
    exact Fin.append_left _ _ 0
  rw [hc, hc, ht, ht]
  simp only [Gate.mat, op1, ryMat, Matrix.of_apply, Matrix.one_apply_eq, mul_one, diagonal_apply]
  have h00 : (0 : Qubits 1) 0 = 0 := rfl
  rcases Fin.exists_fin_two.1 ⟨y 0, rfl⟩ with hy | hy <;>
    rcases Fin.exists_fin_two.1 ⟨y' 0, rfl⟩ with hy' | hy'
  · have : y = y' := qubits1_ext (hy.trans hy'.symm)
    subst this; simp [hy]
  · have : y ≠ y' := fun h => by rw [h, hy'] at hy; exact absurd hy (by decide)
    simp [hy, hy', this]
  · have : y ≠ y' := fun h => by rw [h, hy'] at hy; exact absurd hy (by decide)
    simp [hy, hy', this]
  · have : y = y' := qubits1_ext (hy.trans hy'.symm)
    subst this
    simp [hy]

/-- **`diagEnc κ` is an exact `(1, 1, 0)`-block-encoding of `diag(1, 1/κ)`.** -/
theorem diagEnc_isBlockEncoding {κ : ℝ} (hκ : 1 ≤ κ) :
    IsBlockEncoding 1 1 0 (diagA κ) (diagEnc κ) := by
  have hk0 : 0 < κ⁻¹ := inv_pos.2 (by linarith)
  have hk1 : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκ
  refine ⟨diagEnc_mem, one_pos, le_rfl, ?_⟩
  rw [block_diagEnc, Real.cos_arccos (by linarith) hk1, Complex.ofReal_one, one_smul]
  have : diagA κ = diagonal fun y : Qubits 1 => if y 0 = 0 then 1 else ((κ⁻¹ : ℝ) : ℂ) := rfl
  rw [this, sub_self, norm_zero]

/-- **All hypotheses of `SolvesGen` and `RepeatCost` hold together for a `2 × 2` matrix and every
`κ ≥ 1`**, for every unit `b`, with `A = diag(1, 1/κ)`, `s = 1` and `U_A = diagEnc κ`, and with the
printed equalities `‖A‖ = 1`, `‖A⁻¹‖ = κ`. -/
theorem hypotheses_diag {κ : ℝ} (hκ : 1 ≤ κ) {b : State 1} (hb : ‖b‖ = 1) :
    ∃ B : Op (1 + 0), IsCondMatrix κ (diagA κ) ∧ ‖diagA κ‖ = 1 ∧ ‖(diagA κ)⁻¹‖ = κ ∧
      IsStatePrep b B ∧ HasBlockEnc 1 (diagA κ) (fun _ => diagEnc κ) ∧
      (∀ i : Unit, (fun _ : Unit => diagEnc κ) i ∈ unitaryGroup (Qubits (1 + 1)) ℂ) := by
  obtain ⟨B, hB, -⟩ := exists_isStatePrep (g := 0) (γ := ket 0) hb (norm_ket 0)
  obtain ⟨h1, h2, h3⟩ := isCondMatrix_diag hκ
  exact ⟨B, h1, h2, h3, hB, diagEnc_isBlockEncoding hκ, fun _ => diagEnc_mem⟩

/-- The parameter range of Theorem 19 is not empty: every `κ ≥ 1` with every `ε ∈ (0, 1/2]`. -/
theorem parameters_nonempty : ∃ κ ε : ℝ, 1 ≤ κ ∧ 0 < ε ∧ ε ≤ 1 / 2 :=
  ⟨1, 1 / 2, le_rfl, by norm_num, le_rfl⟩

end

end QCertBench.CASQLSP
