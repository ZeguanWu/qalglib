import QCertBench.PAULIYZ.ZRule
import QCertBench.LOCALCOMP.Main
import QCertBench.OPENGRAPH.Planes

/-!
# PAULIYZ: local operators on `|φ⟩^a ⊗ χ`, and one-qubit identities

* `siteProd_withVertex`: a tensor product of one-site operators acts on `|φ⟩^a ⊗ χ` factor by factor.
* `conj_onSite`: conjugating `P^a` by a tensor product of unitaries gives `(F_a P F_a†)^a`.
* The one-qubit identities of HDERVB06 Eqs. (103)–(105): `e^{−iπ/4σ_x}` maps `P_{z,∓}` to `P_{y,±}`
  and `|z,∓⟩` to `|y,±⟩` up to a phase; `e^{iπ/4σ_z}σ_z = i e^{−iπ/4σ_z}`; `e^{iπ/4σ_z}` maps `P_{y,±}`
  to `P_{x,±}` and `|y,±⟩` to `|x,±⟩` up to a phase.
-/

namespace QCertBench.PAULIYZ

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP QCertBench.OPENGRAPH

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## `|φ⟩^a ⊗ χ` -/

lemma withVertex_apply (a : V) (φ : State 1) (χ : VState {b // b ≠ a}) (x : VQubits V) :
    withVertex a φ χ x = χ (fun b => x b.1) * φ (fun _ => x a) := by
  rw [withVertex, relabel_apply, vtensor_apply]
  rfl

lemma withVertex_smul_left (a : V) (c : ℂ) (φ : State 1) (χ : VState {b // b ≠ a}) :
    withVertex a (c • φ) χ = c • withVertex a φ χ := by
  ext x
  rw [PiLp.smul_apply, withVertex_apply, withVertex_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

lemma withVertex_smul_right (a : V) (c : ℂ) (φ : State 1) (χ : VState {b // b ≠ a}) :
    withVertex a φ (c • χ) = c • withVertex a φ χ := by
  ext x
  rw [PiLp.smul_apply, withVertex_apply, withVertex_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

omit [Fintype V] in
lemma vertexSplit_symm_elim (a : V) {M : Type*} (f : {b // b ≠ a} → M) (m : M) (c : V) :
    Sum.elim f (fun _ : Fin 1 => m) ((vertexSplit a).symm c) = if h : c = a then m else f ⟨c, h⟩ := by
  by_cases h : c = a
  · subst h
    have : (vertexSplit c).symm c = Sum.inr 0 := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [this, dite_eq_left rfl]
    rfl
  · have : (vertexSplit a).symm c = Sum.inl ⟨c, h⟩ := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [this, dite_eq_right h]
    rfl

/-- **A tensor product of one-site operators acts on `|φ⟩^a ⊗ χ` factor by factor.** -/
theorem siteProd_withVertex (F : V → Matrix (Fin 2) (Fin 2) ℂ) (a : V) (φ : State 1)
    (χ : VState {b // b ≠ a}) :
    vact (siteProd F) (withVertex a φ χ) =
      withVertex a (act (op1 (F a)) φ) (vact (siteProd fun b : {b // b ≠ a} => F b.1) χ) := by
  have hF : siteProd F = relabelOp (vertexSplit a)
      (opTensor (siteProd fun b : {b // b ≠ a} => F b.1) (siteProd fun _ : Fin 1 => F a)) := by
    rw [relabelOp_opTensor_siteProd]
    refine siteProd_congr fun c => ?_
    rw [vertexSplit_symm_elim]
    split_ifs with h
    · rw [h]
    · rfl
  rw [hF, withVertex, withVertex, ← relabel_vact, vact_opTensor_vtensor, siteProd_fin_one]
  rfl

/-- **Conjugating `P^a` by a tensor product of unitaries.** -/
theorem conj_onSite (F : V → Matrix (Fin 2) (Fin 2) ℂ) (hF : ∀ v, F v * (F v)ᴴ = 1) (a : V)
    (P : Matrix (Fin 2) (Fin 2) ℂ) :
    siteProd F * onSite a P * (siteProd F)ᴴ = onSite a (F a * P * (F a)ᴴ) := by
  rw [onSite_eq_siteProd, onSite_eq_siteProd, siteProd_conjTranspose, siteProd_mul, siteProd_mul]
  refine siteProd_congr fun v => ?_
  by_cases hv : v = a
  · subst hv
    simp
  · simp [Function.update_of_ne hv, hF v]

/-! ## One-qubit identities -/

lemma sqrt2_inv_eq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  rw [← Complex.ofReal_inv]
  congr 1
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma expPauli_quarter_entries (j : Fin 4) (hj : j ≠ 0) :
    expPauli (Real.pi / 4) j = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 + Complex.I • pauliMat j) ∧
      expPauli (-(Real.pi / 4)) j = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (1 - Complex.I • pauliMat j) := by
  rw [expPauli_eq _ hj, expPauli_eq _ hj, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  constructor
  · rw [smul_add, smul_smul, mul_comm]
  · rw [smul_sub, smul_smul, Complex.ofReal_neg, mul_neg, neg_smul, sub_eq_add_neg, mul_comm]

/-- `σ_x σ_z = −i σ_y`. -/
lemma pauliX_mul_pauliZ : pauliMat 1 * pauliMat 3 = (-Complex.I) • pauliMat 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliXMat, pauliZMat, pauliYMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `σ_z σ_y = −i σ_x`. -/
lemma pauliZ_mul_pauliY : pauliMat 3 * pauliMat 2 = (-Complex.I) • pauliMat 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliXMat, pauliZMat, pauliYMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation of a projector `(1 + t σ_k)/2` by a unitary. -/
lemma conj_pauliProj (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U * Uᴴ = 1) (k : Fin 4) (s : Fin 2) :
    U * pauliProj k s * Uᴴ = (1 / 2 : ℂ) • (1 + sgn s • (U * pauliMat k * Uᴴ)) := by
  rw [pauliProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    hU, Matrix.mul_smul, Matrix.smul_mul]

lemma sgn_flip (s : Fin 2) : sgn (1 - s) = -sgn s := by
  fin_cases s <;> simp [sgn]

/-- **HDERVB06 Eq. (104), at the vertex:** `e^{−iπ/4σ_x} P_{z,∓} e^{iπ/4σ_x} = P_{y,±}`. -/
theorem conj_x_pauliProj_z (s : Fin 2) :
    expPauli (-(Real.pi / 4)) 1 * pauliProj 3 (1 - s) * (expPauli (-(Real.pi / 4)) 1)ᴴ =
      pauliProj 2 s := by
  rw [conj_pauliProj _ (expPauli_mul_conjTranspose _ _),
    conj_expPauli_of_anticomm (by decide) (by decide), show 2 * -(Real.pi / 4) = -(Real.pi / 2) by ring,
    expPauli_neg_pi_div_two (by decide), Matrix.smul_mul, pauliX_mul_pauliZ, smul_smul, sgn_flip,
    pauliProj]
  congr 2
  rw [smul_smul]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **HDERVB06 Eq. (103), at the vertex `a ∈ N_{b_0}`:** `e^{iπ/4σ_z} P_{y,±} e^{−iπ/4σ_z} = P_{x,±}`. -/
theorem conj_z_pauliProj_y (s : Fin 2) :
    expPauli (Real.pi / 4) 3 * pauliProj 2 s * (expPauli (Real.pi / 4) 3)ᴴ = pauliProj 1 s := by
  rw [conj_pauliProj _ (expPauli_mul_conjTranspose _ _),
    conj_expPauli_of_anticomm (by decide) (by decide), show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    expPauli_pi_div_two (by decide), Matrix.smul_mul, pauliZ_mul_pauliY, pauliProj]
  congr 2
  simp only [smul_smul]
  conv_rhs => rw [<- one_mul (sgn s), <- one_smul ℂ (pauliMat 1)]
  rw [smul_smul]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

set_option linter.unusedTactic false in
/-- `e^{iπ/4σ_z} σ_z = i e^{−iπ/4σ_z}` (HDERVB06 Eq. (105), last step). -/
theorem expPauli_z_mul_Z :
    expPauli (Real.pi / 4) 3 * pauliMat 3 = Complex.I • expPauli (-(Real.pi / 4)) 3 := by
  obtain ⟨h1, h2⟩ := expPauli_quarter_entries 3 (by decide)
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

@[simp] lemma vec1_eq_const (c d : Fin 2) : ((![c] : Fin 1 → Fin 2) = fun _ => d) ↔ c = d :=
  ⟨fun h => congrFun h 0, by rintro rfl; funext i; fin_cases i; rfl⟩

lemma op1_apply_state (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : State 1) (c : Fin 2) :
    act (op1 M) φ ![c] = M c 0 * φ ![0] + M c 1 * φ ![1] := by
  rw [act, Matrix.toEuclideanCLM_toLp]
  show (op1 M *ᵥ φ.ofLp) ![c] = _
  simp only [Matrix.mulVec, dotProduct, op1, Matrix.of_apply]
  rw [sum_qubits_one, Fin.sum_univ_two]
  rfl

/-- **The ket at the vertex, `σ_y`:** `e^{−iπ/4σ_x}|z,∓⟩ = c |y,±⟩` with `|c| = 1`. -/
theorem expPauli_x_zKet (s : Fin 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ act (op1 (expPauli (-(Real.pi / 4)) 1)) (zKet (1 - s)) = c • yKet s := by
  obtain ⟨_, h2⟩ := expPauli_quarter_entries 1 (by decide)
  fin_cases s
  · refine ⟨-Complex.I, by simp, state1_ext ?_ ?_⟩ <;>
      simp [op1_apply_state, h2, zKet, ket_apply, yKet, sgn, sqrt2_inv_eq, pauliMat, pauliXMat] <;>
      first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)
  · refine ⟨1, by simp, state1_ext ?_ ?_⟩ <;>
      simp [op1_apply_state, h2, zKet, ket_apply, yKet, sgn, sqrt2_inv_eq, pauliMat, pauliXMat]

/-- **The ket at the vertex, `σ_x`:** `e^{iπ/4σ_z}|y,±⟩ = c |x,±⟩` with `|c| = 1`. -/
theorem expPauli_z_yKet (s : Fin 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ act (op1 (expPauli (Real.pi / 4) 3)) (yKet s) = c • xKet s := by
  obtain ⟨h1, _⟩ := expPauli_quarter_entries 3 (by decide)
  refine ⟨((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I), ?_, state1_ext ?_ ?_⟩
  · rw [norm_mul, Complex.norm_real, show (1 + Complex.I) = ⟨1, 1⟩ from Complex.ext (by simp) (by simp),
      Complex.norm_eq_sqrt_sq_add_sq, Real.norm_eq_abs, abs_of_pos (by positivity)]
    norm_num
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num), div_self (by norm_num)]
  all_goals
    fin_cases s <;>
      simp [op1_apply_state, h1, yKet, xKet, sgn, sqrt2_inv_eq, pauliMat, pauliZMat] <;>
      first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

end

end QCertBench.PAULIYZ
