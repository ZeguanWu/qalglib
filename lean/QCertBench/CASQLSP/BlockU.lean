import QCertBench.CASQLSP.Block

/-!
# CASQLSP: the block of `U_H` (the computation)

`block_Unest`: `block (embed sig U_H) = Htil φ A P` when `U_A`'s block is `A` and the reflection
uses `Bp = I_s ⊗ P`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.QSP (anc anc_mul anc_one anc_apply anc_add_left anc_add_right anc_smul_left
  anc_smul_right anc_zero_right)

noncomputable section

variable {s n : ℕ}

lemma P1_mul_Zm : P1 * Zm = -P1 := by m2
lemma Zm_mul_P1' : Zm * P1 = -P1 := by m2
lemma P0_mul_Zm : P0 * Zm = P0 := by m2
lemma P1_mul_E01' : P1 * E01 = 0 := by m2

/-- The block in the block-encoding layout, as a linear map of working-register operators. -/
def blk (M : Op (Kw s n)) : Op (Sy n) :=
  block (embed (sig s n) M)

lemma blk_add (M N : Op (Kw s n)) : blk (M + N) = blk M + blk N := by
  simp only [blk, embed_add, block, Matrix.mul_add, Matrix.add_mul]
lemma blk_smul (c : ℂ) (M : Op (Kw s n)) : blk (c • M) = c • blk M := by
  simp only [blk, embed_smul, block, Matrix.mul_smul, Matrix.smul_mul]
lemma blk_neg (M : Op (Kw s n)) : blk (-M) = -blk M := by
  rw [← neg_one_smul ℂ M, blk_smul, neg_one_smul]
lemma blk_sub (M N : Op (Kw s n)) : blk (M - N) = blk M - blk N := by
  rw [sub_eq_add_neg, blk_add, blk_neg, ← sub_eq_add_neg]
lemma blk_zero : blk (0 : Op (Kw s n)) = 0 := by
  simp only [blk, embed_zero, block, Matrix.mul_zero, Matrix.zero_mul]
lemma blk_nest (A3 A4 A2 A1 : M2) (M : Op (s + n)) :
    blk (nest A3 A4 A2 A1 M) = (A3 0 0 * A2 0 0) • anc A4 (anc A1 (block M)) :=
  block_sig_nest A3 A4 A2 A1 M

/-- The two corrections of the reflections. -/
def Ca (Bp : Op (s + n)) : Op (Kw s n) := nest P1 P0 1 P1 Bp
def Cb (Bp : Op (s + n)) : Op (Kw s n) := nest P1 P1 1 P1 Bp

lemma CUa_eq (Bp : Op (s + n)) : (CUa Bp : Op (Kw s n)) = 1 - (2 : ℂ) • Ca Bp := rfl
lemma CUb_eq (Bp : Op (s + n)) : (CUb Bp : Op (Kw s n)) = 1 - (2 : ℂ) • Cb Bp := rfl

lemma Ca_mid (UA Bp : Op (s + n)) (φ : ℝ) :
    Ca Bp * (CRa φ * SEL UA * CRb φ) =
      -nest P1 P0 (Hm * P0 * Rm φ) P1 Bp + nest P1 P0 (Hm * P1 * Rm φ) E10 (Bp * UA) := by
  rw [mid_eq]
  simp only [Ca, mul_add, nest_mul, one_mul, mul_one, P1_mul_P1, P0_mul_P0, P0_mul_P1, P1_mul_Zm,
    P1_mul_E01', P1_mul_E10, nest_zero4, nest_zero1, add_zero, zero_add, nest_neg1, neg_zero]

lemma mid_Cb (UA Bp : Op (s + n)) (φ : ℝ) :
    (CRa φ * SEL UA * CRb φ) * Cb Bp =
      -nest P1 P1 (Rm φ * P0 * Hm) P1 Bp + nest P1 P1 (Rm φ * P1 * Hm) E01 (UAᴴ * Bp) := by
  rw [mid_eq]
  simp only [Cb, add_mul, nest_mul, one_mul, mul_one, P1_mul_P1, P0_mul_P0, P0_mul_P1, Zm_mul_P1',
    E01_mul_P1, E10_mul_P1, nest_zero4, nest_zero1, add_zero, zero_add, nest_neg1, neg_zero]

lemma Ca_mid_Cb (UA Bp : Op (s + n)) (φ : ℝ) :
    Ca Bp * (CRa φ * SEL UA * CRb φ) * Cb Bp = 0 := by
  rw [Ca_mid]
  simp only [Cb, add_mul, neg_mul, nest_mul, P0_mul_P1, nest_zero4, neg_zero, add_zero]

lemma Unest_expand (UA Bp : Op (s + n)) (φ : ℝ) :
    Unest UA Bp φ =
      X4 * H3 * (CRa φ * SEL UA * CRb φ) * H3 -
        (2 : ℂ) • (X4 * H3 * (Ca Bp * (CRa φ * SEL UA * CRb φ)) * H3) -
        (2 : ℂ) • (X4 * H3 * ((CRa φ * SEL UA * CRb φ) * Cb Bp) * H3) := by
  have e : CUa Bp * CRa φ * SEL UA * CRb φ * CUb Bp =
      (CRa φ * SEL UA * CRb φ) - (2 : ℂ) • (Ca Bp * (CRa φ * SEL UA * CRb φ)) -
        (2 : ℂ) • ((CRa φ * SEL UA * CRb φ) * Cb Bp) +
        (4 : ℂ) • (Ca Bp * (CRa φ * SEL UA * CRb φ) * Cb Bp) := by
    rw [CUa_eq, CUb_eq]
    have hm : (1 - (2 : ℂ) • Ca Bp) * CRa φ * SEL UA * CRb φ * (1 - (2 : ℂ) • Cb Bp) =
        (1 - (2 : ℂ) • Ca Bp) * (CRa φ * SEL UA * CRb φ) * (1 - (2 : ℂ) • Cb Bp) := by
      simp only [mul_assoc]
    rw [hm]
    generalize CRa φ * SEL UA * CRb φ = m
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_smul, mul_assoc]
    module
  have e2 : Unest UA Bp φ = X4 * H3 * (CUa Bp * CRa φ * SEL UA * CRb φ * CUb Bp) * H3 := by
    simp only [Unest, mul_assoc]
  rw [e2, e, Ca_mid_Cb, smul_zero, add_zero]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

/-- Conjugating a term by `X₄ H₃ · … · H₃`. -/
lemma X4H3_nest (A3 A4 A2 A1 : M2) (M : Op (s + n)) :
    X4 * H3 * nest A3 A4 A2 A1 M * H3 = nest (Hm * A3 * Hm) (Xm * A4) A2 A1 M := by
  simp only [X4, H3, nest_mul, one_mul, mul_one]

/-! ## The weights -/

lemma w_HH : (Hm * 1 * Hm) 0 0 = 1 := by rw [mul_one, Hm_mul_Hm]; rfl
lemma w_HP1H : (Hm * P1 * Hm) 0 0 = 1 / 2 := by
  simp [Hm, P1, Matrix.mul_apply, Fin.sum_univ_two, sqrt2_inv_sq]
lemma w_HP0R (φ : ℝ) : (Hm * P0 * Rm φ) 0 0 = cs * Real.cos φ := by
  simp [Hm, P0, Rm, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
lemma w_HP1R (φ : ℝ) : (Hm * P1 * Rm φ) 0 0 = cs * Real.sin φ := by
  simp [Hm, P1, Rm, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
lemma w_RP0H (φ : ℝ) : (Rm φ * P0 * Hm) 0 0 = cs * Real.cos φ := by
  simp [Hm, P0, Rm, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
  ring
lemma w_RP1H (φ : ℝ) : (Rm φ * P1 * Hm) 0 0 = cs * Real.sin φ := by
  simp [Hm, P1, Rm, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

/-! ## The block -/

lemma block_embed_natAdd {a k : ℕ} (O : Op k) : block (embed (Fin.natAddEmb a) O) = O := by
  have h := block_embed_mul (a := a) O 1
  rwa [mul_one, block_one, mul_one] at h

/-- The expansion of `Htil` into tensor products. -/
lemma Htil_expand (φ : ℝ) (A P : Op n) :
    Htil φ A P =
      anc E10 (cs • ((Real.cos φ : ℂ) • anc Zm 1 + (Real.sin φ : ℂ) • (anc E01 Aᴴ + anc E10 A)) +
        cs • ((Real.cos φ : ℂ) • anc P1 P - (Real.sin φ : ℂ) • anc E10 (P * A))) +
      anc E01 (cs • ((Real.cos φ : ℂ) • anc Zm 1 + (Real.sin φ : ℂ) • (anc E01 Aᴴ + anc E10 A)) +
        cs • ((Real.cos φ : ℂ) • anc P1 P - (Real.sin φ : ℂ) • anc E01 (Aᴴ * P))) := by
  simp only [Htil, Qb, Atil, sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, anc_mul, P1_mul_Zm, Zm_mul_P1', P1_mul_E01', P1_mul_E10,
    E01_mul_P1, E10_mul_P1, one_mul, mul_one, anc_zero_left, anc_neg_left]
  congr 1 <;> congr 1 <;> module

/-- **The block of `U_H(s)`** in the block-encoding layout is `Htil φ A P` (CAS22 (124), (129), (E8)),
for `U_A` with block `A` and `Bp = I_s ⊗ P`. -/
theorem block_Unest (UA : Op (s + n)) (P : Op n) (φ : ℝ) :
    blk (Unest UA (embed (Fin.natAddEmb s) P) φ) = Htil φ (block UA) P := by
  rw [Unest_expand, Ca_mid, mid_Cb, mid_eq]
  simp only [mul_add, add_mul, mul_neg, neg_mul, X4H3_nest, blk_sub, blk_add, blk_smul, blk_neg,
    blk_nest, w_HH, w_HP1H, w_HP0R, w_HP1R, w_RP0H, w_RP1H, Xm_mul_P0, Xm_mul_P1, block_one,
    block_ct, block_embed_mul, block_mul_embed, block_embed_natAdd, one_mul]
  rw [Htil_expand]
  simp only [anc_add_right, anc_smul_right, anc_sub_right, smul_add, smul_sub]
  module

end

end QCertBench.CASQLSP
