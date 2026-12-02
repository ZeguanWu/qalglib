import QCertBench.CASQLSP.OpBounds

/-!
# CASQLSP: the walk's first and second differences (CAS22 Lemma 16)

`U_H(φ) = F₁ · CR¹(φ) · SEL · CR⁰(φ) · F₂` with `F₁ = X₄H₃CU⁰`, `F₂ = CU¹H₃`, and every factor
unitary. `CRᵗ(φ') − CRᵗ(φ) = |t⟩⟨t|_{a₄} ⊗ (R(φ') − R(φ))`, so `‖U_H(φ') − U_H(φ)‖ ≤ 2|φ' − φ|`
(`norm_Unest_diff`) and the second difference is at most `2‖D²R‖ + (Δφ₁)² + (Δφ₀)²`
(`norm_Unest_diff2`). CAS22 bound the first difference by `‖R(s+1/T) − R(s)‖` alone, using the
block structure in `a₄` (Lemma 16: "the spectral norm of the difference of operators is equal to the
spectral norm of the difference of `R(s)`"); the factor `2` here comes from bounding the two rotations
separately.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.QSP (anc anc_one anc_mul)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {s n : ℕ}

lemma norm_le_one_of_inv {k : ℕ} {F : Op k} (h1 : Fᴴ = F) (h2 : F * F = 1) : ‖F‖ ≤ 1 :=
  norm_unitary_le (mem_unitary_of_inv h1 h2)

lemma norm_proj_le {k : ℕ} {P : Op k} (hs : Pᴴ = P) (hi : P * P = P) : ‖P‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hs, hi] at h
  nlinarith [norm_nonneg P]

lemma norm_op1_P1 : ‖op1 P1‖ ≤ 1 := by
  refine norm_proj_le ?_ ?_
  · rw [← op1_conjTranspose, P1_ct]
  · rw [← op1_mul, P1_mul_P1]
lemma norm_op1_P0 : ‖op1 P0‖ ≤ 1 := by
  refine norm_proj_le ?_ ?_
  · rw [← op1_conjTranspose, P0_ct]
  · rw [← op1_mul, P0_mul_P0]

/-- `‖I ⊗ P ⊗ D ⊗ I ⊗ I‖ ≤ ‖D‖` for a projector `P`. -/
lemma norm_nest_rot (P D : M2) (hP : ‖op1 P‖ ≤ 1) :
    ‖(nest 1 P D 1 1 : Op (Kw s n))‖ ≤ ‖op1 D‖ := by
  have e : (nest 1 P D 1 1 : Op (Kw s n)) = anc 1 (anc P 1 * anc 1 (anc D 1)) := by
    simp only [nest, anc_mul, mul_one, one_mul, anc_one]
  rw [e]
  refine (norm_anc_one_left_le _).trans ?_
  refine (norm_mul_le _ _).trans ?_
  have h1 := norm_anc_one_le (k := 1 + (1 + (s + n))) P
  have h2 := norm_anc_one_left_le (anc D (1 : Op (1 + (s + n))))
  have h3 := norm_anc_one_le (k := 1 + (s + n)) D
  calc ‖anc P 1‖ * ‖anc 1 (anc D 1)‖ ≤ 1 * ‖op1 D‖ :=
        mul_le_mul (h1.trans hP) (h2.trans h3) (norm_nonneg _) zero_le_one
    _ = ‖op1 D‖ := one_mul _

lemma nest_neg2 (A3 A4 A A1 : M2) (M : Op (s + n)) : nest A3 A4 (-A) A1 M = -nest A3 A4 A A1 M := by
  simp only [nest, anc_neg_left, anc_neg_right]

lemma nest_sub2 (A3 A4 A A' A1 : M2) (M : Op (s + n)) :
    nest A3 A4 (A - A') A1 M = nest A3 A4 A A1 M - nest A3 A4 A' A1 M := by
  rw [sub_eq_add_neg, nest_add2, nest_neg2, ← sub_eq_add_neg]

lemma nest_smul2 (c : ℂ) (A3 A4 A A1 : M2) (M : Op (s + n)) :
    nest A3 A4 (c • A) A1 M = c • nest A3 A4 A A1 M := by
  simp only [nest, QSP.anc_smul_left, QSP.anc_smul_right]

lemma CRa_diff (φ φ' : ℝ) :
    (CRa φ' : Op (Kw s n)) - CRa φ = nest 1 P1 (Rm φ' - Rm φ) 1 1 := by
  rw [CRa, CRa, nest_sub2]; abel

lemma CRb_diff (φ φ' : ℝ) :
    (CRb φ' : Op (Kw s n)) - CRb φ = nest 1 P0 (Rm φ' - Rm φ) 1 1 := by
  rw [CRb, CRb, nest_sub2]; abel

lemma CRa_diff2 (φ₀ φ₁ φ₂ : ℝ) :
    (CRa φ₂ : Op (Kw s n)) - 2 • CRa φ₁ + CRa φ₀ = nest 1 P1 (Rm φ₂ - 2 • Rm φ₁ + Rm φ₀) 1 1 := by
  rw [nest_add2, nest_sub2, show (2 : ℕ) • Rm φ₁ = (2 : ℂ) • Rm φ₁ by rw [two_smul, two_smul],
    nest_smul2, CRa, CRa, CRa, show (2 : ℕ) • (nest 1 P1 (Rm φ₁) 1 1 + nest 1 P0 Hm 1 1 : Op (Kw s n)) =
      (2 : ℂ) • (nest 1 P1 (Rm φ₁) 1 1 + nest 1 P0 Hm 1 1) by rw [two_smul, two_smul]]
  module

lemma CRb_diff2 (φ₀ φ₁ φ₂ : ℝ) :
    (CRb φ₂ : Op (Kw s n)) - 2 • CRb φ₁ + CRb φ₀ = nest 1 P0 (Rm φ₂ - 2 • Rm φ₁ + Rm φ₀) 1 1 := by
  rw [nest_add2, nest_sub2, show (2 : ℕ) • Rm φ₁ = (2 : ℂ) • Rm φ₁ by rw [two_smul, two_smul],
    nest_smul2, CRb, CRb, CRb, show (2 : ℕ) • (nest 1 P0 (Rm φ₁) 1 1 + nest 1 P1 Hm 1 1 : Op (Kw s n)) =
      (2 : ℂ) • (nest 1 P0 (Rm φ₁) 1 1 + nest 1 P1 Hm 1 1) by rw [two_smul, two_smul]]
  module

end

end QCertBench.CASQLSP
