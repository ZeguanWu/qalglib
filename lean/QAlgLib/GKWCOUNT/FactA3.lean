import QAlgLib.GKWCOUNT.Statement2
import QAlgLib.GKWCOUNT.Stab

/-!
# GKWCOUNT, part 2: Fact A.3

GKW24 (arXiv:2411.04790v3) Fact A.3, p. 33: "Suppose that `P, Q` are Hermitian Pauli operators that
anticommute. Then `−iPQ` is a Hermitian Pauli operator and `(I + PQ)/√2` is a Clifford unitary."

The printed proof: "Consider the Clifford that conjugates `P` to `X ⊗ I` and `Q` to `Z ⊗ I`. Then the
result follows." That Clifford is built here from item `PAULI`'s reductions (AG04 §VI): `exists_to_Z`
sends `Q` to `Z` on wire `0`; the image of `P` then has `X` or `Y` on wire `0` (it anticommutes with
that `Z`), and `exists_to_X` sends it to `X` on wire `0` while it keeps `Z` there (`exists_conj_XZ`).
Then `(I + XZ)/√2 = H S S` is a product of gates on wire `0` (`cliffordOp_hzz`) and `−iXZ = −Y`, and
conjugating back gives both claims (`factA3`).
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI QAlgLib.CTADAPTIVE

noncomputable section

variable {N K : ℕ}

/-! ## Algebra of conjugation -/

lemma conj_mul (A B X : Op N) : A * B * X * (A * B)ᴴ = A * (B * X * Bᴴ) * Aᴴ := by
  rw [conjTranspose_mul]
  simp only [mul_assoc]

/-- Undoing a conjugation by a unitary. -/
lemma unconj (V : UOp N) {A B : Op N} (h : (V : Op N) * A * (V : Op N)ᴴ = B) :
    (V : Op N)ᴴ * B * (V : Op N) = A := by
  rw [← h]
  calc (V : Op N)ᴴ * ((V : Op N) * A * (V : Op N)ᴴ) * (V : Op N)
      = ((V : Op N)ᴴ * (V : Op N)) * A * ((V : Op N)ᴴ * (V : Op N)) := by simp only [mul_assoc]
    _ = A := by rw [uOp_conjTranspose_mul, one_mul, mul_one]

lemma conjT_mul (V : UOp N) (A B : Op N) :
    (V : Op N)ᴴ * (A * B) * (V : Op N) =
      ((V : Op N)ᴴ * A * (V : Op N)) * ((V : Op N)ᴴ * B * (V : Op N)) := by
  simp only [mul_assoc]
  rw [← mul_assoc (V : Op N) ((V : Op N)ᴴ), uOp_mul_conjTranspose, one_mul]

/-! ## Hermitian Pauli operators -/

lemma herm_mul_self (P : HermPauli N) : P.op * P.op = 1 := by
  rw [HermPauli.op, smul_mul_smul_comm, pauliString_mul_self, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_smul]

lemma herm_of_sign {d : ℂ} (hd : d = 1 ∨ d = -1) (t : PauliIndex N) :
    ∃ R : HermPauli N, R.op = d • pauliString t := by
  rcases hd with rfl | rfl
  · exact ⟨⟨0, t⟩, by simp [HermPauli.op]⟩
  · exact ⟨⟨1, t⟩, by simp [HermPauli.op]⟩

lemma sign_mul {c : ℂ} (hc : c = 1 ∨ c = -1) (a : Fin 2) :
    (-1 : ℂ) ^ (a : ℕ) * c = 1 ∨ (-1 : ℂ) ^ (a : ℕ) * c = -1 := by
  rcases neg_one_pow_eq_or ℂ (a : ℕ) with h | h <;> rcases hc with rfl | rfl <;> rw [h] <;> norm_num

/-- A Clifford conjugate of a Hermitian Pauli operator is a Hermitian Pauli operator. -/
lemma conj_herm {V : UOp N} (hV : V ∈ cliffordGroup N) (P : HermPauli N) :
    ∃ R : HermPauli N, (V : Op N) * P.op * (V : Op N)ᴴ = R.op := by
  obtain ⟨c, t, hc, h⟩ := clifford_conj_string hV P.string
  obtain ⟨R, hR⟩ := herm_of_sign (sign_mul hc P.sign) t
  refine ⟨R, ?_⟩
  rw [hR, HermPauli.op, mul_smul_comm, smul_mul_assoc, h, smul_smul]

lemma mul_ne_zero_of_sq {A B : Op N} (hA : A * A = 1) (hB : B * B = 1) : A * B ≠ 0 := by
  intro h
  have h1 : A * (A * B) * B = 1 := by rw [← mul_assoc, hA, one_mul, hB]
  rw [h, mul_zero, zero_mul] at h1
  exact zero_ne_one h1

/-- Two operators that square to `I` and anticommute do not commute. -/
lemma anticomm_ne_comm {A B : Op N} (hA : A * A = 1) (hB : B * B = 1) (h : A * B = -(B * A)) :
    A * B ≠ B * A := by
  intro hc
  rw [hc] at h
  have h2 : (2 : ℂ) • (B * A) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h
  rcases smul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · exact mul_ne_zero_of_sq hB hA h3

/-- `Q` is not `± I`, since it anticommutes with `P`. -/
lemma anticomm_string_ne {P Q : HermPauli N} (h : P.op * Q.op = -(Q.op * P.op)) :
    ∃ j, Q.string j ≠ 0 := by
  by_contra hq
  push Not at hq
  refine anticomm_ne_comm (herm_mul_self P) (herm_mul_self Q) h ?_
  have hQ : Q.op = (-1 : ℂ) ^ (Q.sign : ℕ) • (1 : Op N) := by
    rw [HermPauli.op, show Q.string = fun _ => 0 from funext hq, pauliString_zero']
  rw [hQ, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-! ## The Clifford that conjugates `P` to `X ⊗ I` and `Q` to `Z ⊗ I` -/

/-- After `Q` is sent to `Z` on wire `0`, the image of `P` is `±` a string with `X` or `Y` on
wire `0`. -/
lemma image_X_or_Y {V : UOp (K + 1)} (hV : V ∈ cliffordGroup (K + 1)) {P Q : HermPauli (K + 1)}
    (h : P.op * Q.op = -(Q.op * P.op))
    (hQ : (V : Op (K + 1)) * Q.op * (V : Op (K + 1))ᴴ = pauliString (zAt 0)) :
    ∃ (c : ℂ) (t : PauliIndex (K + 1)), (c = 1 ∨ c = -1) ∧
      (V : Op (K + 1)) * P.op * (V : Op (K + 1))ᴴ = c • pauliString t ∧ (t 0 = 1 ∨ t 0 = 2) := by
  obtain ⟨R, hR⟩ := conj_herm hV P
  refine ⟨(-1 : ℂ) ^ (R.sign : ℕ), R.string, neg_one_pow_eq_or ℂ _, hR, ?_⟩
  have hanti : R.op * pauliString (zAt 0) = -(pauliString (zAt 0) * R.op) := by
    rw [← hR, ← hQ, conj_mul_conj, conj_mul_conj, h, mul_neg, neg_mul]
  have hcomm := pauliString_comm R.string (zAt (0 : Fin (K + 1)))
  have hn : anticommCount R.string (zAt (0 : Fin (K + 1))) =
      if Anticommuting (R.string 0) 3 then 1 else 0 := by
    rw [zAt, anticommCount_single]
  have hA : Anticommuting (R.string 0) 3 := by
    by_contra hna
    rw [hn, ite_eq_right hna, pow_zero, one_smul] at hcomm
    refine anticomm_ne_comm (herm_mul_self R) (pauliString_mul_self _) hanti ?_
    show (-1 : ℂ) ^ (R.sign : ℕ) • pauliString R.string * pauliString (zAt 0) =
      pauliString (zAt 0) * ((-1 : ℂ) ^ (R.sign : ℕ) • pauliString R.string)
    rw [smul_mul_assoc, hcomm, mul_smul_comm]
  revert hA
  generalize R.string 0 = x
  revert x
  decide

/-- **The Clifford of the printed proof of Fact A.3**: it conjugates `P` to `X` on wire `0` and `Q`
to `Z` on wire `0`. -/
lemma exists_conj_XZ {P Q : HermPauli (K + 1)} (h : P.op * Q.op = -(Q.op * P.op)) :
    ∃ V : UOp (K + 1), V ∈ cliffordGroup (K + 1) ∧
      (V : Op (K + 1)) * P.op * (V : Op (K + 1))ᴴ = pauliString (xAt 0) ∧
      (V : Op (K + 1)) * Q.op * (V : Op (K + 1))ᴴ = pauliString (zAt 0) := by
  obtain ⟨C₁, -, hC₁⟩ := exists_to_Z (0 : Fin (K + 1)) Q.string (fun j hj => by simp at hj)
    (anticomm_string_ne h) (neg_one_pow_eq_or ℂ (Q.sign : ℕ))
  have hQ1 : ((uC C₁ : UOp (K + 1)) : Op (K + 1)) * Q.op * ((uC C₁ : UOp (K + 1)) : Op (K + 1))ᴴ =
      pauliString (zAt 0) := hC₁
  obtain ⟨c, t, hc, hP1, ht0⟩ := image_X_or_Y (uC_mem C₁) h hQ1
  obtain ⟨C₂, -, hZ2, hX2⟩ := exists_to_X (0 : Fin (K + 1)) t (fun j hj => by simp at hj) ht0 hc
  refine ⟨uC C₂ * uC C₁, mul_mem (uC_mem C₂) (uC_mem C₁), ?_, ?_⟩
  · rw [coe_uMul, conj_mul, hP1]
    exact hX2
  · rw [coe_uMul, conj_mul, hQ1]
    unfold Maps at hZ2
    rw [one_smul] at hZ2
    exact hZ2

/-! ## `(I + XZ)/√2` and `XZ` on wire `0` -/

lemma op1_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : op1 (A + B) = op1 A + op1 B := by
  ext x y
  rfl

lemma xAt0 : pauliString (xAt (0 : Fin (K + 1))) = embed (PAULI.wire 0) (op1 (pauliMat 1)) := by
  rw [← pauliString_single, embed_pauliString, extend_wire]
  rfl

lemma zAt0 : pauliString (zAt (0 : Fin (K + 1))) = embed (PAULI.wire 0) (op1 (pauliMat 3)) := by
  rw [← pauliString_single, embed_pauliString, extend_wire]
  rfl

/-- `H S S = H Z = (I + XZ)/√2` as `2 × 2` matrices. -/
lemma hzz_mat : hadamardMat * !![1, 0; 0, Complex.I] * !![1, 0; 0, Complex.I] =
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + pauliMat 1 * pauliMat 3) := by
  have hSS : (!![1, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, Complex.I] =
      !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [mul_assoc, hSS, hadamardMat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliMat, pauliXMat, pauliZMat]

/-- The gates `P`, `P`, `H` on wire `0` (in this order) make `(I + XZ)/√2`. -/
lemma cliffordOp_hzz :
    cliffordOp ([pI 0, pI 0, hI 0] : Circuit CliffordGate (K + 1)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + pauliString (xAt 0) * pauliString (zAt 0)) := by
  have h : cliffordOp ([pI 0, pI 0, hI 0] : Circuit CliffordGate (K + 1)) =
      embed (PAULI.wire 0) (cliffordMat 1 .H) * embed (PAULI.wire 0) (cliffordMat 1 .P) *
        embed (PAULI.wire 0) (cliffordMat 1 .P) := by
    show (1 : Op (K + 1)) * (hI 0).eval cliffordMat * (pI 0).eval cliffordMat *
      (pI 0).eval cliffordMat = _
    rw [one_mul]
    rfl
  rw [h, ← embed_mul, ← embed_mul, cliffordMat_H, cliffordMat_P, ← op1_mul, ← op1_mul, hzz_mat,
    ← op1_smul, embed_smul, op1_add, embed_add, op1_one, embed_one, op1_mul, embed_mul, ← xAt0,
    ← zAt0]

/-- `XZ = −iY` on wire `0`. -/
lemma xz_eq : pauliString (xAt (0 : Fin (K + 1))) * pauliString (zAt 0) =
    (-Complex.I) • pauliString (Function.extend (PAULI.wire (0 : Fin (K + 1))) ![2] fun _ => 0) := by
  have h1 : ((pauliPhase 1 3 : Fin 4) : ℕ) = 3 := by decide
  have h2 : pauliXor 1 3 = 2 := by decide
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  rw [xAt0, zAt0, ← embed_mul, ← op1_mul, pauliMat_mul, ← op1_smul, embed_smul, ← pauliString_single,
    embed_pauliString, h1, h2, hI3]

/-! ## Fact A.3 -/

/-- **GKW24 Fact A.3** (p. 33). -/
theorem factA3 : FactA3 := by
  intro K P Q h
  obtain ⟨j, -⟩ := anticomm_string_ne h
  cases K with
  | zero => exact j.elim0
  | succ K =>
    obtain ⟨V, hV, hX, hZ⟩ := exists_conj_XZ h
    refine ⟨?_, V⁻¹ * uC [pI 0, pI 0, hI 0] * V, mul_mem (mul_mem (inv_mem hV) (uC_mem _)) hV, ?_⟩
    · obtain ⟨c, t, hc, ht⟩ := clifford_conj_string (inv_mem hV)
        (Function.extend (PAULI.wire (0 : Fin (K + 1))) ![2] fun _ => 0)
      rw [coe_uInv, conjTranspose_conjTranspose] at ht
      obtain ⟨R, hR⟩ := herm_of_sign (d := -c) (by rcases hc with rfl | rfl <;> norm_num) t
      refine ⟨R, ?_⟩
      rw [hR, ← unconj V hX, ← unconj V hZ, ← conjT_mul, xz_eq, mul_smul_comm, smul_mul_assoc, ht,
        smul_smul, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_mul]
    · rw [coe_uMul, coe_uMul, coe_uInv, coe_uC, cliffordOp_hzz, mul_smul_comm, smul_mul_assoc,
        mul_add, add_mul, mul_one, uOp_conjTranspose_mul, conjT_mul, unconj V hX, unconj V hZ]

end

end QAlgLib.GKWCOUNT
