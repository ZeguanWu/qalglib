import QCertBench.SSOLCU.Eq48

/-!
# SSOLCU: Eq. (49), the 32 unitaries, `H̃'` Hermitian, and evolution under `H̃'(s)`
-/

namespace QCertBench.SSOLCU

open Matrix QCertBench.CIRCUIT
open QCertBench.DENSITY (kron kron_apply kron_mul_kron kron_conjTranspose kron_one_one)
open QCertBench.SSOHAM (Amat bbar H')
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {n : ℕ}

/-! ## Sums over five bits -/

lemma sum_qubits_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (f : Qubits (k + 1) → M) :
    ∑ l, f l = ∑ c : Fin 2, ∑ l : Qubits k, f (Matrix.vecCons c l) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) => Fin 2) f, Fintype.sum_prod_type]
  rfl

lemma sum_qubits_zero {M : Type*} [AddCommMonoid M] (f : Qubits 0 → M) : ∑ l, f l = f ![] := by
  rw [Fintype.sum_unique]
  congr 1

lemma op1_sub (A B : Matrix (Fin 2) (Fin 2) ℂ) : op1 (A - B) = op1 A - op1 B := by
  ext x y; simp [op1]

lemma op1_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : op1 (A + B) = op1 A + op1 B := by
  ext x y; simp [op1]

lemma xmz_eq : xmz = pauliXMat - pauliXMat * PAULI.pauliZMat := by rw [xmz, mul_sub, mul_one]

lemma xpz_eq : xpz = pauliXMat + pauliXMat * PAULI.pauliZMat := by rw [xpz, mul_add, mul_one]

/-- **The 32 terms add up to the bracket of (48).** -/
theorem sum_Vterm (Ux Uy : Op ((1 + n) + L n)) (Ub : Op (1 + n)) :
    ∑ l : Qubits 5, Vterm Ux Uy Ub l =
      kron (op1 xmz) ((1 - ePi (Pl n)) * W Ux Uy * (1 - ePi (Pl n)) * (1 + liftR (G Ub))) +
        kron (op1 xpz) ((1 + liftR (G Ub)) * (1 - ePi (Pl n)) * W Ux Uy * (1 - ePi (Pl n))) := by
  simp only [sum_qubits_succ 4, sum_qubits_succ 3, sum_qubits_succ 2, sum_qubits_succ 1,
    sum_qubits_succ 0, sum_qubits_zero, Fin.sum_univ_two]
  simp (config := { decide := true }) only [Vterm, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, ite_true, ite_false, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, zero_add, add_zero, mul_one, one_mul, one_smul, neg_smul]
  rw [xmz_eq, xpz_eq, op1_sub, op1_add]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, kron_add_left, kron_add_right,
    kron_sub_left, kron_sub_right]
  norm_num
  abel

/-! ## Unitarity -/

lemma isU_smul_neg_one_pow {k : ℕ} {U : Op k} (hU : IsU U) (m : ℕ) : IsU (((-1 : ℂ) ^ m) • U) := by
  rw [IsU, mem_unitaryGroup_iff, star_eq_conjTranspose] at hU ⊢
  rw [conjTranspose_smul, smul_mul_smul_comm, hU, star_pow, star_neg, star_one, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_smul]

lemma isU_ePi {k : ℕ} {Q : Op k} (hQ : Q * Q = Q) (hH : Q.IsHermitian) : IsU (ePi Q) := by
  rw [IsU, mem_unitaryGroup_iff, star_eq_conjTranspose, expPiProj _ _ hQ, conjTranspose_sub,
    conjTranspose_one, conjTranspose_smul, hH.eq]
  simp only [star_ofNat, sub_mul, mul_sub, one_mul, mul_one, hQ, smul_mul_assoc,
    mul_smul_comm]
  module

lemma isU_mul {k : ℕ} {U V : Op k} (hU : IsU U) (hV : IsU V) : IsU (U * V) := mul_mem hU hV

lemma isU_one {k : ℕ} : IsU (1 : Op k) := one_mem _

lemma isU_conjTranspose {k : ℕ} {U : Op k} (hU : IsU U) : IsU Uᴴ := by
  rw [IsU, mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 hU

lemma isU_op1_XZ (a : Fin 2) : IsU (op1 (pauliXMat * (if a = 1 then PAULI.pauliZMat else 1))) := by
  refine op1_mem_unitaryGroup ?_
  split_ifs
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliXMat, PAULI.pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

theorem vUnitary : VUnitary := by
  intro n Ux Uy Ub hUx hUy hUb l
  apply unassoc_mem_unitaryGroup
  have hG : IsU (liftR (n := n) (G Ub)) :=
    kron_mem_unitaryGroup (isU_mul (isU_mul hUb (isU_ePi (proj_mul_self 0) (proj_isHermitian 0)))
      (isU_conjTranspose hUb)) isU_one
  have hGb : IsU (if l 4 = 1 then liftR (n := n) (G Ub) else 1) := by
    split <;> first | exact hG | exact isU_one
  have hL : IsU (if l 0 = 1 then (if l 4 = 1 then liftR (n := n) (G Ub) else 1) else 1) := by
    split <;> first | exact hGb | exact isU_one
  have hR : IsU (if l 0 = 0 then (if l 4 = 1 then liftR (n := n) (G Ub) else 1) else 1) := by
    split <;> first | exact hGb | exact isU_one
  have hEp : IsU (ePi (Pl n)) := isU_ePi Pl_mul_self Pl_isHermitian
  have hE2 : IsU (if l 2 = 1 then ePi (Pl n) else 1) := by split <;> first | exact hEp | exact isU_one
  have hE3 : IsU (if l 3 = 1 then ePi (Pl n) else 1) := by split <;> first | exact hEp | exact isU_one
  have hW : IsU (W Ux Uy) := isU_mul (isU_mul (isU_conjTranspose hUx) hUy) (swapAction n).1
  exact isU_smul_neg_one_pow (kron_mem_unitaryGroup (isU_op1_XZ _)
    (isU_mul (isU_mul (isU_mul (isU_mul hL hE2) hW) hE3) hR)) _

theorem eq49 : Eq49 := by
  intro n d A b s F Ux Uy Ub hA hpad hUx hUy hx hy hb hU h0
  rw [eq48 n d A b s F Ux Uy Ub hA hpad hUx hUy hx hy hb hU h0, ← Finset.smul_sum, ← unassoc_sum,
    sum_Vterm, ← unassoc_smul, rhs48]

/-! ## `H̃'` Hermitian and its evolution -/

theorem htilHermitian : HtilHermitian := by
  intro n A b s hA
  exact kron_isHermitian (SSOHAM.ham'_isHermitian (SSOHAM.Amat_isHermitian hA s)) (proj_isHermitian 0)

lemma kron_one_pow' {m k : ℕ} (Y : Op m) : ∀ j : ℕ, (kron Y (1 : Op k)) ^ j = kron (Y ^ j) 1
  | 0 => by rw [pow_zero, pow_zero, kron_one_one]
  | j + 1 => by rw [pow_succ, kron_one_pow' Y j, kron_mul_kron, mul_one, pow_succ]

lemma exp_kron_one' {m k : ℕ} (Y : Op m) :
    NormedSpace.exp (kron Y (1 : Op k)) = kron (NormedSpace.exp Y) (1 : Op k) := by
  let Lf : Op m →ₗ[ℂ] Op (m + k) :=
    { toFun := fun M => kron M 1, map_add' := fun A B => kron_add_left A B 1,
      map_smul' := fun c A => kron_smul_left c A 1 }
  let L : Op m →L[ℂ] Op (m + k) := LinearMap.toContinuousLinearMap Lf
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Y).mapL L
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (kron Y (1 : Op k))
  refine h2.unique ?_
  have hL : kron (NormedSpace.exp Y) (1 : Op k) = L (NormedSpace.exp Y) := rfl
  rw [hL]
  convert h1 using 1
  funext j
  simp [L, Lf, kron_one_pow']

theorem evolTilde : EvolTilde := by
  intro n A b s t
  set H := H' A b s
  set c : Op (1 + (1 + n)) := t • -(Complex.I • H)
  have hYQ : t • -(Complex.I • kron H (P n)) = kron c (1 : Op (L n)) * kron 1 (P n) := by
    rw [kron_mul_kron, mul_one, one_mul]
    refine DENSITY.op_ext_append fun x x' y y' => ?_
    simp [c, kron_apply, Matrix.smul_apply, Matrix.neg_apply]
    ring
  have hcomm : kron c (1 : Op (L n)) * kron 1 (P n) = kron 1 (P n) * kron c 1 := by
    rw [kron_mul_kron, kron_mul_kron, mul_one, one_mul, one_mul, mul_one]
  have hQ : kron (1 : Op (1 + (1 + n))) (P n) * kron 1 (P n) = kron 1 (P n) := by
    rw [kron_mul_kron, one_mul, P_mul_self]
  have hE : DUHAMEL.evol (kron H (P n)) t = kron (DUHAMEL.evol H t) (P n) + kron 1 (1 - P n) := by
    rw [DUHAMEL.evol, hYQ, exp_mul_proj _ _ hQ hcomm, exp_kron_one', kron_mul_kron, mul_one, one_mul,
      kron_sub_right, kron_one_one, DUHAMEL.evol]
    abel
  refine ⟨hE, fun ψ => ?_⟩
  have hPz : act (P n) (zt n) = zt n := by
    rw [P, zt, act_ket]; ext x; simp [proj, Matrix.single_apply, ket_apply, eq_comm]
  have hadd : ∀ M N : Op ((1 + (1 + n)) + L n), act (M + N) = act M + act N := fun M N =>
    map_add (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits ((1 + (1 + n)) + L n))) M N
  have hsub : ∀ M N : Op (L n), act (M - N) = act M - act N := fun M N =>
    map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits (L n))) M N
  rw [hE, hadd, _root_.add_apply, act_kron_tensor, act_kron_tensor, hPz, hsub, _root_.sub_apply, hPz]
  simp only [act_one, one_apply_eq_self, sub_self]
  ext z
  simp [tensor_apply]

end

end QCertBench.SSOLCU
