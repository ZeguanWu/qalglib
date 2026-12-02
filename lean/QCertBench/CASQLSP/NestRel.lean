import QCertBench.CASQLSP.Nest

/-!
# CASQLSP: `U_H² = I`, the symmetry `Z₄`, Hermiticity (CAS22 (E12))

The relations of CAS22 (E12): `X₄` exchanges `CU⁰ ↔ CU¹` and `CR⁰ ↔ CR¹` and commutes with `H₃`
and `SEL`; every factor is an involution. From them `U_H² = I` (`Unest_mul_self`). Every factor but
`X₄` commutes with `Z₄` (`σ^z` on `a₄`), and `Z₄X₄Z₄ = −X₄`, so `Z₄U_HZ₄ = −U_H` (`Zn_Unest_Zn`).
Each factor is a Hermitian involution, so `U_H` is unitary and Hermitian.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {s n : ℕ} {UA Bp : Op (s + n)} (φ : ℝ)

/-! ## Relations (CAS22 (E12)) -/

lemma X4_CUb_X4 : (X4 : Op (Kw s n)) * CUb Bp * X4 = CUa Bp := by
  simp only [CUb, CUa, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, X4,
    nest_mul, one_mul, mul_one, Xm_P1_Xm, Xm_mul_Xm, nest_one]
lemma X4_CUa_X4 : (X4 : Op (Kw s n)) * CUa Bp * X4 = CUb Bp := by
  simp only [CUb, CUa, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, X4,
    nest_mul, one_mul, mul_one, Xm_P0_Xm, Xm_mul_Xm, nest_one]
lemma X4_CRb_X4 : (X4 : Op (Kw s n)) * CRb φ * X4 = CRa φ := by
  simp only [CRb, CRa, mul_add, add_mul, X4, nest_mul, one_mul, mul_one, Xm_P0_Xm, Xm_P1_Xm]
lemma X4_CRa_X4 : (X4 : Op (Kw s n)) * CRa φ * X4 = CRb φ := by
  simp only [CRb, CRa, mul_add, add_mul, X4, nest_mul, one_mul, mul_one, Xm_P0_Xm, Xm_P1_Xm]
lemma X4_H3 : (X4 : Op (Kw s n)) * H3 = H3 * X4 := by
  simp only [X4, H3, nest_mul, one_mul, mul_one]
lemma X4_SEL : (X4 : Op (Kw s n)) * SEL UA = SEL UA * X4 := by
  simp only [X4, SEL, mul_add, add_mul, nest_mul, one_mul, mul_one]

/-- The abstract form of (E12): if `X² = S² = 1`, `XS = SX`, `XRXL = 1` and `XLXR = 1`, then
`(XLSR)² = 1`. -/
lemma e12_abstract {M : Type*} [Monoid M] {X L S R : M} (hX : X * X = 1) (hS : S * S = 1)
    (hXS : X * S = S * X) (hRX : X * R * X * L = 1) (hXL : X * L * X * R = 1) :
    (X * L * S * R) * (X * L * S * R) = 1 := by
  have hRXL : R * X * L = X := by
    calc R * X * L = X * (X * R * X * L) := by
          simp only [← mul_assoc, hX, one_mul]
      _ = X := by rw [hRX, mul_one]
  calc (X * L * S * R) * (X * L * S * R) = X * L * S * (R * X * L) * S * R := by
        simp only [mul_assoc]
    _ = X * L * (S * X) * S * R := by rw [hRXL]; simp only [mul_assoc]
    _ = X * L * X * (S * S) * R := by rw [← hXS]; simp only [mul_assoc]
    _ = 1 := by rw [hS, mul_one, hXL]

/-- Conjugation by an involution is multiplicative. -/
lemma conj3 {M : Type*} [Monoid M] {X : M} (hX : X * X = 1) (A B C : M) :
    X * (A * B * C) * X = (X * A * X) * (X * B * X) * (X * C * X) := by
  calc X * (A * B * C) * X = X * A * (X * X) * B * (X * X) * C * X := by
        rw [hX]; simp only [mul_one, mul_assoc]
    _ = (X * A * X) * (X * B * X) * (X * C * X) := by simp only [mul_assoc]

lemma L_mul_L' (hB : Bp * Bp = Bp) :
    (CRa φ * CUa Bp * H3) * (H3 * CUa Bp * CRa φ) = (1 : Op (Kw s n)) := by
  calc (CRa φ * CUa Bp * H3) * (H3 * CUa Bp * CRa φ)
      = CRa φ * CUa Bp * (H3 * H3) * CUa Bp * CRa φ := by simp only [mul_assoc]
    _ = CRa φ * (CUa Bp * CUa Bp) * CRa φ := by rw [H3_mul_H3, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [CUa_mul_CUa hB, mul_one, CRa_mul_CRa]

lemma R'_mul_R (hB : Bp * Bp = Bp) :
    (H3 * CUb Bp * CRb φ) * (CRb φ * CUb Bp * H3) = (1 : Op (Kw s n)) := by
  calc (H3 * CUb Bp * CRb φ) * (CRb φ * CUb Bp * H3)
      = H3 * CUb Bp * (CRb φ * CRb φ) * CUb Bp * H3 := by simp only [mul_assoc]
    _ = H3 * (CUb Bp * CUb Bp) * H3 := by rw [CRb_mul_CRb, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [CUb_mul_CUb hB, mul_one, H3_mul_H3]

lemma Unest_eq (UA Bp : Op (s + n)) (φ : ℝ) :
    Unest UA Bp φ = X4 * (H3 * CUa Bp * CRa φ) * SEL UA * (CRb φ * CUb Bp * H3) := by
  simp only [Unest, mul_assoc]

/-- **CAS22 (E12): `U_H² = I`.** -/
theorem Unest_mul_self (h1 : UA * UAᴴ = 1) (h2 : UAᴴ * UA = 1) (hB : Bp * Bp = Bp) :
    Unest UA Bp φ * Unest UA Bp φ = 1 := by
  rw [Unest_eq]
  refine e12_abstract X4_mul_X4 (SEL_mul_SEL h1 h2) X4_SEL ?_ ?_
  · rw [conj3 X4_mul_X4, X4_CRb_X4, X4_CUb_X4, X4_H3, mul_assoc H3 X4 X4, X4_mul_X4, mul_one,
      L_mul_L' φ hB]
  · rw [conj3 X4_mul_X4, X4_CUa_X4, X4_CRa_X4, X4_H3, mul_assoc H3 X4 X4, X4_mul_X4, mul_one,
      R'_mul_R φ hB]

/-! ## The symmetry `Z₄` on `a₄` -/

lemma Zn_X4_Zn : (Zn : Op (Kw s n)) * X4 * Zn = -X4 := by
  simp only [Zn, X4, nest_mul, mul_one, Zm_Xm_Zm, nest_neg4]
lemma Zn_comm_H3 : (Zn : Op (Kw s n)) * H3 = H3 * Zn := by
  simp only [Zn, H3, nest_mul, one_mul, mul_one]
lemma Zn_comm_SEL : (Zn : Op (Kw s n)) * SEL UA = SEL UA * Zn := by
  simp only [Zn, SEL, mul_add, add_mul, nest_mul, one_mul, mul_one]
lemma Zm_mul_P0 : Zm * P0 = P0 * Zm := by m2
lemma Zm_mul_P1 : Zm * P1 = P1 * Zm := by m2
lemma Zn_comm_CUa : (Zn : Op (Kw s n)) * CUa Bp = CUa Bp * Zn := by
  simp only [Zn, CUa, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, nest_mul,
    Zm_mul_P0]
lemma Zn_comm_CUb : (Zn : Op (Kw s n)) * CUb Bp = CUb Bp * Zn := by
  simp only [Zn, CUb, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, nest_mul,
    Zm_mul_P1]
lemma Zn_comm_CRa : (Zn : Op (Kw s n)) * CRa φ = CRa φ * Zn := by
  simp only [Zn, CRa, mul_add, add_mul, nest_mul, one_mul, mul_one, Zm_mul_P0, Zm_mul_P1]
lemma Zn_comm_CRb : (Zn : Op (Kw s n)) * CRb φ = CRb φ * Zn := by
  simp only [Zn, CRb, mul_add, add_mul, nest_mul, one_mul, mul_one, Zm_mul_P0, Zm_mul_P1]

/-- **`Z₄` anticommutes with `U_H`.** -/
theorem Zn_Unest_Zn : (Zn : Op (Kw s n)) * Unest UA Bp φ * Zn = -Unest UA Bp φ := by
  have hc : ∀ F : Op (Kw s n), Zn * F = F * Zn → Zn * F * Zn = F := fun F hF => by
    rw [hF, mul_assoc, Zn_mul_Zn, mul_one]
  have key : Zn * Unest UA Bp φ * Zn =
      (Zn * X4 * Zn) * (Zn * H3 * Zn) * (Zn * CUa Bp * Zn) * (Zn * CRa φ * Zn) *
        (Zn * SEL UA * Zn) * (Zn * CRb φ * Zn) * (Zn * CUb Bp * Zn) * (Zn * H3 * Zn) := by
    simp only [Unest, mul_assoc, Zn_mul_Zn, mul_one]
    simp only [← mul_assoc Zn Zn, Zn_mul_Zn, one_mul]
  rw [key, Zn_X4_Zn, hc _ Zn_comm_H3, hc _ Zn_comm_CUa, hc _ (Zn_comm_CRa φ), hc _ Zn_comm_SEL,
    hc _ (Zn_comm_CRb φ), hc _ Zn_comm_CUb]
  simp only [Unest, neg_mul]

/-! ## Hermitian and unitary -/

lemma X4_ct : (X4 : Op (Kw s n))ᴴ = X4 := by simp only [X4, nest_ct, conjTranspose_one, Xm_ct]
lemma H3_ct : (H3 : Op (Kw s n))ᴴ = H3 := by simp only [H3, nest_ct, conjTranspose_one, Hm_ct]
lemma Zn_ct : (Zn : Op (Kw s n))ᴴ = Zn := by simp only [Zn, nest_ct, conjTranspose_one, Zm_ct]
lemma CUa_ct (hB : Bpᴴ = Bp) : (CUa Bp : Op (Kw s n))ᴴ = CUa Bp := by
  simp only [CUa, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, nest_ct, P1_ct, P0_ct,
    hB, star_ofNat]
lemma CUb_ct (hB : Bpᴴ = Bp) : (CUb Bp : Op (Kw s n))ᴴ = CUb Bp := by
  simp only [CUb, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, nest_ct, P1_ct,
    hB, star_ofNat]
lemma CRa_ct : (CRa φ : Op (Kw s n))ᴴ = CRa φ := by
  simp only [CRa, conjTranspose_add, nest_ct, conjTranspose_one, P1_ct, P0_ct, Rm_ct, Hm_ct]
lemma CRb_ct : (CRb φ : Op (Kw s n))ᴴ = CRb φ := by
  simp only [CRb, conjTranspose_add, nest_ct, conjTranspose_one, P1_ct, P0_ct, Rm_ct, Hm_ct]
lemma SEL_ct : (SEL UA : Op (Kw s n))ᴴ = SEL UA := by
  simp only [SEL, conjTranspose_add, nest_ct, conjTranspose_one, P1_ct, P0_ct, Zm_ct, E01_ct,
    E10_ct, conjTranspose_conjTranspose]
  abel

/-- A Hermitian involution is unitary. -/
lemma mem_unitaryGroup_of_ct {k : ℕ} {F : Op k} (h1 : Fᴴ = F) (h2 : F * F = 1) :
    F ∈ unitaryGroup (Qubits k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, h1, h2]

/-- **`U_H` is unitary.** -/
theorem Unest_mem (h1 : UA * UAᴴ = 1) (h2 : UAᴴ * UA = 1) (hB : Bp * Bp = Bp) (hBh : Bpᴴ = Bp) :
    Unest UA Bp φ ∈ unitaryGroup (Qubits (Kw s n)) ℂ := by
  have u : ∀ {F : Op (Kw s n)}, Fᴴ = F → F * F = 1 → F ∈ unitaryGroup (Qubits (Kw s n)) ℂ :=
    fun h h' => mem_unitaryGroup_of_ct h h'
  unfold Unest
  refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact u X4_ct X4_mul_X4
  · exact u H3_ct H3_mul_H3
  · exact u (CUa_ct hBh) (CUa_mul_CUa hB)
  · exact u (CRa_ct φ) (CRa_mul_CRa φ)
  · exact u SEL_ct (SEL_mul_SEL h1 h2)
  · exact u (CRb_ct φ) (CRb_mul_CRb φ)
  · exact u (CUb_ct hBh) (CUb_mul_CUb hB)
  · exact u H3_ct H3_mul_H3

/-- **`U_H` is Hermitian** (unitary and self-inverse). -/
theorem Unest_ct (h1 : UA * UAᴴ = 1) (h2 : UAᴴ * UA = 1) (hB : Bp * Bp = Bp) (hBh : Bpᴴ = Bp) :
    (Unest UA Bp φ)ᴴ = Unest UA Bp φ := by
  have hu := Unest_mem φ h1 h2 hB hBh
  have hl : (Unest UA Bp φ)ᴴ * Unest UA Bp φ = 1 := Matrix.mem_unitaryGroup_iff'.1 hu
  calc (Unest UA Bp φ)ᴴ = (Unest UA Bp φ)ᴴ * (Unest UA Bp φ * Unest UA Bp φ) := by
        rw [Unest_mul_self φ h1 h2 hB, mul_one]
    _ = Unest UA Bp φ := by rw [← mul_assoc, hl, one_mul]

end

end QCertBench.CASQLSP
