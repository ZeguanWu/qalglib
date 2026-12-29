import QAlgLib.BLOCKFLAT.Statement
import QAlgLib.BLOCKENC.Basic
import QAlgLib.DENSITY.Basic
import QAlgLib.QPE.Run

/-!
# BLOCKFLAT: facts about the definitions (YZZ26 p. 3, the setup of Lemma III.1)

* `blockSel_apply`, `blockSel_mul_apply`, `mul_blockSel_conjTranspose_apply`, `blockIJ_apply`: `P_I`
  in coordinates; the entry `(y, y')` of `P_I V P_J†` is the entry of `V` at `|I, y⟩, |J, y'⟩`.
* `blockSel_mul_conjTranspose`, `blockSel_mul_conjTranspose_self`,
  `sum_conjTranspose_mul_blockSel`: `P_I P_J† = δ_{IJ} I_b` and `∑_I P_I† P_I = I_d`, the two
  identities the source states after (13).
* `walsh_apply`: `(H_d)_{xy} = d^{−1/2} (−1)^{x·y}`; `walsh_unitary`: `H_d` is unitary.
* `IsPhaseOracle.mem_unitaryGroup`: a Boolean phase oracle is unitary.
* `flatBound_eq`: `g = min{1, 16 √(b/d) ln(2d)}`, the last lines of the proof (p. 4).

These facts are used by the proof and by `Sanity.lean`.
-/

namespace QAlgLib.BLOCKFLAT

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n r k : ℕ}

/-! ## The block maps `P_I` -/

lemma blockSel_apply (I : Qubits r) (y : Qubits k) (z : Qubits (r + k)) :
    blockSel k I y z = if z = Fin.append I y then 1 else 0 := by
  rw [blockSel, conjTranspose_apply, BLOCKENC.ancIn_apply, tensor_ket, ket_apply]
  split_ifs <;> simp

/-- Row `y` of `P_I M` is row `|I, y⟩` of `M`. -/
lemma blockSel_mul_apply {ι : Type*} (I : Qubits r) (M : Matrix (Qubits (r + k)) ι ℂ) (y : Qubits k)
    (j : ι) : (blockSel k I * M) y j = M (Fin.append I y) j := by
  simp [mul_apply, blockSel_apply]

/-- Column `y` of `M P_J†` is column `|J, y⟩` of `M`. -/
lemma mul_blockSel_conjTranspose_apply {ι : Type*} (M : Matrix ι (Qubits (r + k)) ℂ) (J : Qubits r)
    (i : ι) (y : Qubits k) : (M * (blockSel k J)ᴴ) i y = M i (Fin.append J y) := by
  simp only [mul_apply, conjTranspose_apply, blockSel_apply]
  simp

/-- **The `(I, J)`-block of `V`**: entry `(y, y')` of `P_I V P_J†` is the entry of `V` at
`|I, y⟩, |J, y'⟩`. -/
lemma blockIJ_apply (V : Op (r + k)) (I J : Qubits r) (y y' : Qubits k) :
    blockIJ V I J y y' = V (Fin.append I y) (Fin.append J y') := by
  rw [blockIJ, mul_blockSel_conjTranspose_apply, blockSel_mul_apply]

/-- **`P_I P_J† = δ_{IJ} I_b`** (YZZ26 p. 3, after (13)). -/
lemma blockSel_mul_conjTranspose (I J : Qubits r) :
    blockSel k I * (blockSel k J)ᴴ = if I = J then 1 else 0 := by
  ext y y'
  rw [mul_blockSel_conjTranspose_apply, blockSel_apply]
  by_cases h : I = J
  · subst h
    simp [DENSITY.append_inj, one_apply, eq_comm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (DENSITY.append_inj.1 h').1.symm]
    rfl

lemma blockSel_mul_conjTranspose_self (I : Qubits r) : blockSel k I * (blockSel k I)ᴴ = 1 := by
  rw [blockSel_mul_conjTranspose, ite_eq_left rfl]

/-- **`∑_I P_I† P_I = I_d`** (YZZ26 p. 3, after (13)). -/
lemma sum_conjTranspose_mul_blockSel :
    ∑ I : Qubits r, (blockSel k I)ᴴ * blockSel k I = 1 := by
  refine DENSITY.op_ext_append fun I I' y y' => ?_
  rw [Matrix.sum_apply]
  have h : ∀ J : Qubits r, ((blockSel k J)ᴴ * blockSel k J) (Fin.append I y) (Fin.append I' y') =
      if I = J ∧ I' = J ∧ y = y' then 1 else 0 := by
    intro J
    simp only [mul_apply, conjTranspose_apply, blockSel_apply, DENSITY.append_inj]
    by_cases h1 : I = J
    · by_cases h2 : I' = J
      · by_cases h3 : y = y'
        · subst h3
          simp [h1, h2]
        · simp [h1, h2, h3]
      · simp [h2]
    · simp [h1]
  simp only [h, one_apply, DENSITY.append_inj]
  by_cases h1 : I = I'
  · subst h1
    by_cases h3 : y = y' <;> simp [h3]
  · have h2 : ∀ J : Qubits r, ¬(I = J ∧ I' = J ∧ y = y') := fun J hJ => h1 (hJ.1.trans hJ.2.1.symm)
    simp [h1, h2]

/-! ## The Walsh transform -/

/-- The entries of the Hadamard gate: `H_{ab} = 2^{−1/2} (−1)^{ab}`. -/
lemma hadamardMat_apply (a b : Fin 2) :
    hadamardMat a b = ((√2 : ℝ) : ℂ)⁻¹ * (-1) ^ ((a : ℕ) * (b : ℕ)) := by
  fin_cases a <;> fin_cases b <;> simp [hadamardMat]

/-- **The entries of `H_d = H^{⊗n}`**: `(H_d)_{xy} = d^{−1/2} (−1)^{x·y}` with `d = 2^n`. -/
lemma walsh_apply (x y : Qubits n) :
    COUNT.walsh n x y =
      ((√((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * (-1) ^ ∑ i, (x i : ℕ) * (y i : ℕ) := by
  have h : COUNT.walsh n x y = act (COUNT.walsh n) (ket y) x := by
    rw [act_ket]
  rw [h, QFT.ket_eq_prodState, COUNT.walsh, QPE.hadamards,
    QPE.act_hadamards_list _ (List.nodup_finRange n), QFT.prodState_apply]
  have h1 : ∀ i : Fin n, (if i ∈ List.finRange n then hadamardMat *ᵥ QFT.basisVec (y i)
      else QFT.basisVec (y i)) (x i) = ((√2 : ℝ) : ℂ)⁻¹ * (-1) ^ ((x i : ℕ) * (y i : ℕ)) := by
    intro i
    rw [ite_eq_left (List.mem_finRange i), ← hadamardMat_apply]
    simp [mulVec, dotProduct, QFT.basisVec]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, QFT.sqrt_two_pow]
  push_cast
  rw [inv_pow]

/-- `H_d` is unitary. -/
lemma walsh_unitary (n : ℕ) : COUNT.walsh n ∈ unitaryGroup (Qubits n) ℂ :=
  Circuit.eval_mem_unitaryGroup _ (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).1) _

/-! ## Phase oracles -/

/-- A Boolean phase oracle is unitary. -/
lemma IsPhaseOracle.mem_unitaryGroup {D : Op n} (h : IsPhaseOracle D) :
    D ∈ unitaryGroup (Qubits n) ℂ := by
  obtain ⟨σ, hσ, rfl⟩ := h
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext x
  rcases hσ x with h | h <;> simp [h]

/-! ## The bound `g` -/

/-- **The last lines of the proof** (YZZ26 p. 4): `(16 ln 2) √(b/d) log₂(2d) = 16 √(b/d) ln(2d)`. -/
lemma flatBound_eq (n k : ℕ) :
    flatBound n k = min 1 (16 * √((2 : ℝ) ^ k / 2 ^ n) * Real.log (2 * 2 ^ n)) := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [flatBound, Cflat, Real.logb]
  congr 1
  field_simp

end

end QAlgLib.BLOCKFLAT
