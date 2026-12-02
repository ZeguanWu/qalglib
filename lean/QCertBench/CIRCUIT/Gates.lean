import QCertBench.CIRCUIT.Basic

/-!
# CIRCUIT: elementary gates and controlled operations

Proves the claims `GatesUnitary`, `GateActions` and `Controlled` of
`QCertBench.CIRCUIT.Statement`, with lemmas later items can reuse: one-qubit operators `op1`,
the projections `proj`, and the algebra of `controlled`.
-/

namespace QCertBench.CIRCUIT

open Matrix
open scoped Kronecker

noncomputable section

variable {k m n : ℕ}

/-! ## One-qubit labels and operators -/

/-- The labels of one qubit are the bits: `b ↦ ![b]`. -/
def qubit1Equiv : Fin 2 ≃ Qubits 1 :=
  (Equiv.funUnique (Fin 1) (Fin 2)).symm

lemma qubit1Equiv_apply (b : Fin 2) : qubit1Equiv b = ![b] := by
  funext i
  fin_cases i
  rfl

lemma qubits1_eq (x : Qubits 1) : x = ![x 0] := by
  funext i
  fin_cases i
  rfl

lemma vec1_inj (a b : Fin 2) : (![a] : Qubits 1) = ![b] ↔ a = b :=
  ⟨fun h => by simpa using congrFun h 0, fun h => h ▸ rfl⟩

lemma op1_eq (A : Matrix (Fin 2) (Fin 2) ℂ) : op1 A = reindex qubit1Equiv qubit1Equiv A := by
  ext x y
  rfl

lemma op1_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : op1 (A * B) = op1 A * op1 B := by
  rw [op1_eq, op1_eq, op1_eq, reindex_mul_reindex]

lemma op1_one : op1 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [op1_eq, reindex_apply, submatrix_one_equiv]

lemma op1_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) : op1 Aᴴ = (op1 A)ᴴ := by
  rw [op1_eq, op1_eq, conjTranspose_reindex]

lemma op1_mem_unitaryGroup {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * Aᴴ = 1) :
    op1 A ∈ unitaryGroup (Qubits 1) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← op1_conjTranspose, ← op1_mul, hA, op1_one]

lemma op1_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2) : op1 A ![a] ![b] = A a b :=
  rfl

lemma act_op1_ket (A : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2) :
    act (op1 A) (ket ![b]) = A 0 b • ket ![0] + A 1 b • ket ![1] := by
  ext x
  rw [act_ket, qubits1_eq x]
  generalize x 0 = a
  fin_cases a <;> simp [op1_apply, ket_apply]

/-! ## The elementary one-qubit matrices -/

lemma inv_sqrt_two_mul_self : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma hadamardMat_conjTranspose : hadamardMatᴴ = hadamardMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardMat, conjTranspose_apply]

lemma hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  have h := inv_sqrt_two_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination 2 * h

lemma pauliXMat_conjTranspose : pauliXMatᴴ = pauliXMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, conjTranspose_apply]

lemma pauliXMat_mul_self : pauliXMat * pauliXMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma phaseMat_conjTranspose (φ : ℝ) : (phaseMat φ)ᴴ = phaseMat (-φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseMat, conjTranspose_apply, ← Complex.exp_conj, Complex.conj_ofReal]

lemma phaseMat_mul_neg (φ : ℝ) : phaseMat φ * phaseMat (-φ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseMat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]

lemma ryMat_conjTranspose (θ : ℝ) : (ryMat θ)ᴴ = ryMat (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryMat, conjTranspose_apply, neg_div, Real.cos_neg, Real.sin_neg, ← Complex.cos_conj,
      ← Complex.sin_conj, map_div₀, Complex.conj_ofReal, map_ofNat]

lemma ryMat_mul_neg (θ : ℝ) : ryMat θ * ryMat (-θ) = 1 := by
  have h := Complex.cos_sq_add_sin_sq ((θ : ℂ) / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryMat, Matrix.mul_apply, Fin.sum_univ_two, neg_div, Real.cos_neg, Real.sin_neg] <;>
    first | ring1 | linear_combination h

/-! ## SWAP -/

/-- The label with its two bits exchanged. -/
def swapLabel (y : Qubits 2) : Qubits 2 := ![y 1, y 0]

lemma swapLabel_swapLabel (y : Qubits 2) : swapLabel (swapLabel y) = y := by
  funext i
  fin_cases i <;> rfl

lemma swapMat_apply (x y : Qubits 2) : swapMat x y = if x = swapLabel y then 1 else 0 :=
  rfl

lemma swapMat_conjTranspose : swapMatᴴ = swapMat := by
  ext x y
  rw [conjTranspose_apply, swapMat_apply, swapMat_apply]
  have : (y = swapLabel x) ↔ (x = swapLabel y) := by
    constructor <;> rintro rfl <;> rw [swapLabel_swapLabel]
  by_cases h : x = swapLabel y
  · rw [ite_eq_left (this.2 h), ite_eq_left h, star_one]
  · rw [ite_eq_right (fun h' => h (this.1 h')), ite_eq_right h, star_zero]

lemma swapMat_mul_self : swapMat * swapMat = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapLabel y)]
  · rw [swapMat_apply, swapMat_apply, swapLabel_swapLabel, ite_eq_left rfl, mul_one,
      Matrix.one_apply]
  · intro z _ hz
    rw [swapMat_apply z y, ite_eq_right fun h => hz (by rw [h]), mul_zero]
  · simp

/-! ## Projections and controlled operators -/

lemma proj_conjTranspose (a : Qubits m) : (proj a)ᴴ = proj a := by
  rw [proj, conjTranspose_single, star_one]

lemma proj_mul_self (a : Qubits m) : proj a * proj a = proj a := by
  rw [proj, single_mul_single_same, mul_one]

lemma proj_mul_proj_of_ne {a b : Qubits m} (h : a ≠ b) : proj a * proj b = 0 := by
  rw [proj, proj, single_mul_single_of_ne _ _ _ _ h]

lemma sum_proj : ∑ a : Qubits m, proj a = 1 := by
  ext x y
  simp only [proj, Matrix.sum_apply, single_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h' => h (h'.1.symm.trans h'.2)

lemma proj_zero_add_proj_one : proj (![0] : Qubits 1) + proj ![1] = 1 := by
  rw [← sum_proj, ← (qubit1Equiv).sum_comp, Fin.sum_univ_two, qubit1Equiv_apply,
    qubit1Equiv_apply]

lemma act_proj_ket (a b : Qubits m) : act (proj a) (ket b) = if b = a then ket b else 0 := by
  ext x
  rw [act_ket]
  by_cases h : b = a
  · subst h
    simp [proj, single_apply, ket_apply, eq_comm]
  · simp [proj, h, Ne.symm h]

lemma vec1_zero_ne_one : (![0] : Qubits 1) ≠ ![1] := by
  rw [Ne, vec1_inj]
  decide

lemma controlled_eq (U : Op k) : controlled U =
    reindex (Fin.appendEquiv 1 k) (Fin.appendEquiv 1 k)
      (proj ![0] ⊗ₖ (1 : Op k) + proj ![1] ⊗ₖ U) :=
  rfl

lemma controlled_conjTranspose (U : Op k) : (controlled U)ᴴ = controlled Uᴴ := by
  rw [controlled_eq, controlled_eq, conjTranspose_reindex, conjTranspose_add,
    conjTranspose_kronecker, conjTranspose_kronecker, proj_conjTranspose, proj_conjTranspose,
    conjTranspose_one]

lemma controlled_mul (U V : Op k) : controlled U * controlled V = controlled (U * V) := by
  rw [controlled_eq, controlled_eq, controlled_eq, reindex_mul_reindex]
  congr 1
  rw [add_mul, mul_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, proj_mul_self, proj_mul_self, proj_mul_proj_of_ne vec1_zero_ne_one,
    proj_mul_proj_of_ne vec1_zero_ne_one.symm, zero_kronecker, zero_kronecker, add_zero, zero_add,
    mul_one]

lemma controlled_one : controlled (1 : Op k) = 1 := by
  rw [controlled_eq, ← add_kronecker, proj_zero_add_proj_one, one_kronecker_one, reindex_apply,
    submatrix_one_equiv]

lemma controlled_mem_unitaryGroup {U : Op k} (hU : U ∈ unitaryGroup (Qubits k) ℂ) :
    controlled U ∈ unitaryGroup (Qubits (1 + k)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, controlled_conjTranspose, controlled_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hU, controlled_one]

lemma act_reindex_add (A B : Matrix (Qubits m × Qubits n) (Qubits m × Qubits n) ℂ) :
    act (reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) (A + B)) =
      act (reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) A) +
        act (reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) B) := by
  rw [← act_add]
  rfl

/-- Lin Lin §1.3: `|a⟩|v⟩ ↦ |a⟩ U^a |v⟩`, for any `U`. -/
lemma act_controlled_tensor (U : Op k) (a : Fin 2) (v : State k) :
    act (controlled U) (tensor (ket ![a]) v) = tensor (ket ![a]) (act (U ^ (a : ℕ)) v) := by
  rw [controlled_eq, act_reindex_add, _root_.add_apply, act_reindex_kronecker,
    act_reindex_kronecker, act_proj_ket, act_proj_ket, act_one, one_apply_eq_self]
  fin_cases a
  · simp [tensor_zero_left, act_one]
  · simp [vec1_zero_ne_one.symm, tensor_zero_left]

/-! ## Elementary gates -/

theorem gate_mat_mem_unitaryGroup_and_adjoint :
    ∀ {k : ℕ} (g : Gate k), g.mat ∈ unitaryGroup (Qubits k) ℂ ∧ g.adjoint.mat = g.matᴴ
  | _, .H => by
    refine ⟨op1_mem_unitaryGroup ?_, ?_⟩
    · rw [hadamardMat_conjTranspose, hadamardMat_mul_self]
    · show op1 hadamardMat = (op1 hadamardMat)ᴴ
      rw [← op1_conjTranspose, hadamardMat_conjTranspose]
  | _, .X => by
    refine ⟨op1_mem_unitaryGroup ?_, ?_⟩
    · rw [pauliXMat_conjTranspose, pauliXMat_mul_self]
    · show op1 pauliXMat = (op1 pauliXMat)ᴴ
      rw [← op1_conjTranspose, pauliXMat_conjTranspose]
  | _, .phase φ => by
    refine ⟨op1_mem_unitaryGroup ?_, ?_⟩
    · rw [phaseMat_conjTranspose, phaseMat_mul_neg]
    · show op1 (phaseMat (-φ)) = (op1 (phaseMat φ))ᴴ
      rw [← op1_conjTranspose, phaseMat_conjTranspose]
  | _, .Ry θ => by
    refine ⟨op1_mem_unitaryGroup ?_, ?_⟩
    · rw [ryMat_conjTranspose, ryMat_mul_neg]
    · show op1 (ryMat (-θ)) = (op1 (ryMat θ))ᴴ
      rw [← op1_conjTranspose, ryMat_conjTranspose]
  | _, .SWAP => by
    refine ⟨?_, ?_⟩
    · show swapMat ∈ unitaryGroup (Qubits 2) ℂ
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, swapMat_conjTranspose, swapMat_mul_self]
    · show swapMat = swapMatᴴ
      rw [swapMat_conjTranspose]
  | _, .ctrl g => by
    obtain ⟨hu, ha⟩ := gate_mat_mem_unitaryGroup_and_adjoint g
    refine ⟨controlled_mem_unitaryGroup hu, ?_⟩
    show controlled g.adjoint.mat = (controlled g.mat)ᴴ
    rw [ha, controlled_conjTranspose]

theorem gates_unitary : GatesUnitary :=
  fun _ g => gate_mat_mem_unitaryGroup_and_adjoint g

theorem controlled_claim : Controlled :=
  fun _ _ hU => ⟨controlled_mem_unitaryGroup hU, act_controlled_tensor _⟩

lemma vec2_eq_append (a b : Fin 2) : (![a, b] : Qubits 2) = Fin.append ![a] ![b] := by
  funext i
  fin_cases i <;> rfl

theorem gate_actions : GateActions := by
  refine ⟨fun a => ?_, fun a => ?_, fun φ => ⟨?_, ?_⟩, fun s => ?_, fun a b => ?_, fun a b => ?_⟩
  · show act (op1 hadamardMat) (ket ![a]) = _
    rw [act_op1_ket]
    fin_cases a <;> simp [hadamardMat, smul_add]
  · show act (op1 pauliXMat) (ket ![a]) = _
    rw [act_op1_ket]
    fin_cases a <;> simp [pauliXMat]
  · show act (op1 (phaseMat φ)) (ket ![0]) = _
    rw [act_op1_ket]
    simp [phaseMat]
  · show act (op1 (phaseMat φ)) (ket ![1]) = _
    rw [act_op1_ket]
    simp [phaseMat]
  · show op1 (phaseMat (2 * Real.pi / 2 ^ s)) = _
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseMat]
    congr 1
    ring
  · show act (controlled (op1 pauliXMat)) (ket ![a, b]) = ket ![a, a + b]
    rw [vec2_eq_append, ← tensor_ket, act_controlled_tensor, vec2_eq_append, ← tensor_ket]
    congr 1
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases ha with rfl | rfl
    · simp [act_one]
    · rw [Fin.val_one, pow_one]
      have hX : act (op1 pauliXMat) (ket ![b]) = ket ![1 + b] := by
        rw [act_op1_ket]
        fin_cases b <;> simp [pauliXMat]
      simpa using hX
  · show act swapMat (ket ![a, b]) = ket ![b, a]
    ext x
    rw [act_ket]
    show swapMat x ![a, b] = ket ![b, a] x
    rw [swapMat_apply, ket_apply]
    rfl

end

end QCertBench.CIRCUIT
