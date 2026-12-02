import QCertBench.SSOLCU.Eq40
import QCertBench.DME.Expansion

/-!
# SSOLCU: Eqs. (48)–(49), the 32 unitaries, and evolution under `H̃'(s)`

`eq48`, `printed48Zero` (issue SSO-19), `eq49`, `vUnitary`, `htilHermitian`, `evolTilde`.
-/

namespace QCertBench.SSOLCU

open Matrix QCertBench.CIRCUIT
open QCertBench.DENSITY (kron kron_apply kron_mul_kron kron_conjTranspose kron_one_one ketbra)
open QCertBench.SSOHAM (Amat bbar H')
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {n : ℕ}

/-! ## Regrouping -/

lemma regroup_symm_append {a b c : ℕ} (x : Qubits a) (y : Qubits b) (z : Qubits c) :
    (regroup a b c).symm (Fin.append (Fin.append x y) z) = Fin.append x (Fin.append y z) := by
  funext i
  simp [regroup, Fin.append_assoc]

lemma unassoc_kron {a b c : ℕ} (A : Op a) (B : Op b) (C : Op c) :
    unassoc (kron A (kron B C)) = kron (kron A B) C := by
  refine DENSITY.op_ext_append fun xy xy' z z' => ?_
  rw [← DENSITY.append_split xy, ← DENSITY.append_split xy']
  simp only [unassoc, reindex_apply, submatrix_apply, regroup_symm_append, kron_apply]
  ring

lemma unassoc_add {a b c : ℕ} (M N : Op (a + (b + c))) : unassoc (M + N) = unassoc M + unassoc N := by
  ext x y
  simp [unassoc]

lemma unassoc_smul {a b c : ℕ} (r : ℂ) (M : Op (a + (b + c))) : unassoc (r • M) = r • unassoc M := by
  ext x y
  simp [unassoc]

lemma unassoc_sum {a b c : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Op (a + (b + c))) :
    unassoc (∑ i ∈ s, f i) = ∑ i ∈ s, unassoc (f i) := by
  ext x y
  simp [unassoc, Matrix.sum_apply]

lemma unassoc_mem_unitaryGroup {a b c : ℕ} {M : Op (a + (b + c))} (hM : IsU M) : IsU (unassoc M) := by
  rw [IsU, mem_unitaryGroup_iff, star_eq_conjTranspose] at hM ⊢
  rw [unassoc, conjTranspose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv, hM,
    submatrix_one_equiv]

/-! ## The pieces of (48) -/

lemma op1_half_xmz : (1 / 2 : ℂ) • op1 xmz = SSOHAM.sigmaP := by
  rw [SSOHAM.sigmaP_eq, LTQLSP.sigmaPlus]
  ext x y
  simp only [op1, Matrix.smul_apply, of_apply, xmz, pauliXMat, PAULI.pauliZMat]
  rcases Fin.exists_fin_two.1 ⟨x 0, rfl⟩ with h | h <;> rcases Fin.exists_fin_two.1 ⟨y 0, rfl⟩ with h' | h' <;>
    simp [h, h', Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

lemma op1_half_xpz : (1 / 2 : ℂ) • op1 xpz = SSOHAM.sigmaM := by
  rw [SSOHAM.sigmaM_eq, LTQLSP.sigmaMinus]
  ext x y
  simp only [op1, Matrix.smul_apply, of_apply, xpz, pauliXMat, PAULI.pauliZMat]
  rcases Fin.exists_fin_two.1 ⟨x 0, rfl⟩ with h | h <;> rcases Fin.exists_fin_two.1 ⟨y 0, rfl⟩ with h' | h' <;>
    simp [h, h', Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

lemma mul_proj_mul_conj {k : ℕ} (U : Op k) (x : Qubits k) : U * proj x * Uᴴ = ketbra (act U (ket x)) := by
  ext a c
  simp [proj, Matrix.mul_apply, Matrix.single_apply, ketbra, act_ket, conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, ite_mul, zero_mul]

lemma one_add_G {Ub : Op (1 + n)} {b : State n} (hU : IsU Ub) (h0 : act Ub (ket 0) = bbar b) :
    1 + G Ub = (2 : ℂ) • LTQLSP.Qb (bbar b) := by
  have hUU : Ub * Ubᴴ = 1 := by
    rw [IsU, mem_unitaryGroup_iff, star_eq_conjTranspose] at hU; exact hU
  have hE : ePi (P0 n) = 1 - (2 : ℂ) • P0 n := expPiProj _ _ (proj_mul_self 0)
  rw [G, hE, mul_sub, sub_mul, mul_one,
    hUU, mul_smul_comm, smul_mul_assoc, P0, mul_proj_mul_conj, h0, LTQLSP.Qb, smul_sub, two_smul, two_smul]
  abel

lemma one_add_liftR (Y : Op (1 + n)) : 1 + liftR (n := n) Y = kron (1 + Y) 1 := by
  rw [liftR, kron_add_left, kron_one_one]

/-- `PWP = A(s) ⊗ P/(d+1)` (from (40)). -/
lemma PlWPl_eq {d : ℕ} {A : Op n} {s : ℝ}
    {Ux Uy : Op ((1 + n) + L n)} (h : kron (Amat A s) (P n) = ((d + 1 : ℕ) : ℂ) • (Pl n * W Ux Uy * Pl n)) :
    Pl n * W Ux Uy * Pl n = (((d + 1 : ℕ) : ℂ))⁻¹ • kron (Amat A s) (P n) := by
  rw [h, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero d), one_smul]

theorem eq48 : Eq48 := by
  intro n d A b s F Ux Uy Ub hA hpad hUx hUy hx hy _ hU h0
  have hP := PlWPl_eq (eq40 n d A s F Ux Uy hA hpad hUx hUy hx hy).1
  have hR : 1 + liftR (G Ub) = (2 : ℂ) • kron (LTQLSP.Qb (bbar b)) (1 : Op (L n)) := by
    rw [one_add_liftR, one_add_G hU h0, kron_smul_left]
  have t1 : (1 - ePi (Pl n)) * W Ux Uy * (1 - ePi (Pl n)) * (1 + liftR (G Ub)) =
      ((2 * 2 * 2 : ℂ) * (((d + 1 : ℕ) : ℂ))⁻¹) • kron (Amat A s * LTQLSP.Qb (bbar b)) (P n) := by
    rw [one_sub_ePi_Pl, hR]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hP, smul_mul_assoc, kron_mul_kron, mul_one, smul_smul]
    ring_nf
  have t2 : (1 + liftR (G Ub)) * (1 - ePi (Pl n)) * W Ux Uy * (1 - ePi (Pl n)) =
      ((2 * 2 * 2 : ℂ) * (((d + 1 : ℕ) : ℂ))⁻¹) • kron (LTQLSP.Qb (bbar b) * Amat A s) (P n) := by
    rw [one_sub_ePi_Pl, hR]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_assoc (kron (LTQLSP.Qb (bbar b)) 1 * Pl n) (W Ux Uy) (Pl n),
      mul_assoc (kron (LTQLSP.Qb (bbar b)) 1) (Pl n) (W Ux Uy * Pl n), ← mul_assoc (Pl n) (W Ux Uy) (Pl n),
      hP, mul_smul_comm, kron_mul_kron, one_mul, smul_smul]
    ring_nf
  rw [rhs48, t1, t2, unassoc_smul, unassoc_add, kron_smul_right, kron_smul_right, unassoc_smul, unassoc_smul,
    unassoc_kron, unassoc_kron, H', SSOHAM.Ham', kron_add_left, ← op1_half_xmz, ← op1_half_xpz,
    kron_smul_left, kron_smul_left, kron_smul_left, kron_smul_left, smul_add, smul_smul, smul_smul]
  have hd : (((d + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  congr 2 <;> field_simp <;> ring

/-- **(48) as printed is `0`** (issue SSO-19). -/
theorem printed48Zero : Printed48Zero := by
  intro n d Ux Uy Ub hU
  have hUU : liftR (n := n) Ub * (liftR Ub)ᴴ = 1 := by
    rw [IsU, mem_unitaryGroup_iff, star_eq_conjTranspose] at hU
    rw [liftR, kron_conjTranspose, conjTranspose_one, kron_mul_kron, hU, mul_one, kron_one_one]
  have hcomm : liftR (n := n) Ub * Pl n = Pl n * liftR Ub := by
    rw [liftR, Pl, kron_mul_kron, kron_mul_kron, mul_one, one_mul, one_mul, mul_one]
  have he : ePi (Pl n) = 1 - (2 : ℂ) • Pl n := expPiProj _ _ Pl_mul_self
  have hR : liftR Ub * ePi (Pl n) * (liftR Ub)ᴴ = ePi (Pl n) := by
    rw [he, mul_sub, mul_one, mul_smul_comm, hcomm, sub_mul, smul_mul_assoc, mul_assoc, hUU, mul_one]
  have hPP : Pl n * (1 + (1 - (2 : ℂ) • Pl n)) = 0 := by
    rw [mul_add, mul_sub, mul_one, mul_smul_comm, Pl_mul_self, two_smul]
    abel
  have hPP' : (1 + (1 - (2 : ℂ) • Pl n)) * Pl n = 0 := by
    rw [add_mul, sub_mul, one_mul, smul_mul_assoc, Pl_mul_self, two_smul]
    abel
  rw [rhs48, hR, one_sub_ePi_Pl, he]
  have t1 : (2 : ℂ) • Pl n * W Ux Uy * (2 : ℂ) • Pl n * (1 + (1 - (2 : ℂ) • Pl n)) = 0 := by
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, hPP, smul_zero, mul_zero]
  have t2 : (1 + (1 - (2 : ℂ) • Pl n)) * (2 : ℂ) • Pl n * W Ux Uy * (2 : ℂ) • Pl n = 0 := by
    simp only [mul_smul_comm, hPP', zero_mul, smul_zero]
  rw [t1, t2, kron_zero_right, kron_zero_right, add_zero, smul_zero]
end

end QCertBench.SSOLCU
