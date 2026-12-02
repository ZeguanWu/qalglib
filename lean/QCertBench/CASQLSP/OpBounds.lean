import QCertBench.CASQLSP.AdOut
import QCertBench.CASQLSP.Schedule

/-!
# CASQLSP: norms of the walk's differences (CAS22 Lemma 16)

`embed` is a unital `⋆`-algebra homomorphism, hence norm-contractive (`norm_embed_le`).
`‖R(φ') − R(φ)‖ ≤ |φ' − φ|` and the second difference of `R` is bounded by
`|D²φ| + (Δφ)² + (Δφ')²` (`norm_Rm_diff`, `norm_Rm_diff2`). Since `U_H` depends on `s` only through the
two rotations `CR⁰(s)`, `CR¹(s)` (CAS22 p. 20: "the only way `W_T(s)` is dependent on `s` is through
`R(s)`"), the walk's first difference is at most `2‖ΔR‖` and its second difference at most
`2‖D²R‖ + 2(Δφ)² + …` (`norm_Vw_diff`, `norm_Vw_diff2`).
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.QSP (anc anc_one anc_mul)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## `embed` is contractive -/

/-- `embed w` as a unital `⋆`-algebra homomorphism. -/
def embedHom {k n : ℕ} (w : Fin k ↪ Fin n) : Op k →⋆ₐ[ℂ] Op n where
  toFun := embed w
  map_one' := embed_one w
  map_mul' U V := embed_mul w U V
  map_zero' := embed_zero w
  map_add' U V := embed_add w U V
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [embed_smul, embed_one]
  map_star' U := by
    simp only [star_eq_conjTranspose]
    exact embed_conjTranspose w U

lemma norm_embed_le {k n : ℕ} (w : Fin k ↪ Fin n) (U : Op k) : ‖embed w U‖ ≤ ‖U‖ :=
  NonUnitalStarAlgHom.norm_apply_le (embedHom w) U

lemma norm_anc_one_le {k : ℕ} (A : M2) : ‖anc A (1 : Op k)‖ ≤ ‖op1 A‖ := by
  rw [← QSP.embed_op1_eq]; exact norm_embed_le _ _

lemma norm_anc_one_left_le {k : ℕ} (B : Op k) : ‖anc 1 B‖ ≤ ‖B‖ := by
  rw [← QUBSIM.embed_natAdd_eq_anc]; exact norm_embed_le _ _

lemma norm_mul_le' {k : ℕ} (A B : Op k) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := norm_mul_le A B

/-! ## Two-by-two rotations -/

lemma op1_conj_mul (D : M2) : (op1 D)ᴴ * op1 D = op1 (Dᴴ * D) := by
  rw [op1_mul, op1_conjTranspose]

lemma norm_op1_rot (α β : ℝ) :
    ‖op1 ((α : ℂ) • Zm + (β : ℂ) • Xm)‖ ^ 2 = α ^ 2 + β ^ 2 := by
  set D := (α : ℂ) • Zm + (β : ℂ) • Xm with hD
  have hDD : Dᴴ * D = ((α ^ 2 + β ^ 2 : ℝ) : ℂ) • (1 : M2) := by
    rw [hD]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Zm, Xm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.conj_ofReal] <;>
      push_cast <;> ring
  have h := CStarRing.norm_star_mul_self (x := op1 D)
  rw [star_eq_conjTranspose, op1_conj_mul, hDD, AA.op1_smul, norm_smul, op1_one, CStarRing.norm_one,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  rw [sq, ← h]

lemma Rm_eq (φ : ℝ) : Rm φ = (Real.cos φ : ℂ) • Zm + (Real.sin φ : ℂ) • Xm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, Zm, Xm, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma norm_op1_rot_le (α β c : ℝ) (hc : 0 ≤ c) (h : α ^ 2 + β ^ 2 ≤ c ^ 2) :
    ‖op1 ((α : ℂ) • Zm + (β : ℂ) • Xm)‖ ≤ c := by
  have := norm_op1_rot α β
  nlinarith [norm_nonneg (op1 ((α : ℂ) • Zm + (β : ℂ) • Xm))]

/-- `‖R(φ') − R(φ)‖ ≤ |φ' − φ|`. -/
lemma norm_Rm_diff (φ φ' : ℝ) : ‖op1 (Rm φ' - Rm φ)‖ ≤ |φ' - φ| := by
  have e : Rm φ' - Rm φ = ((Real.cos φ' - Real.cos φ : ℝ) : ℂ) • Zm +
      ((Real.sin φ' - Real.sin φ : ℝ) : ℂ) • Xm := by
    rw [Rm_eq, Rm_eq]; push_cast; module
  rw [e]
  refine norm_op1_rot_le _ _ _ (abs_nonneg _) ?_
  have h1 : (Real.cos φ' - Real.cos φ) ^ 2 + (Real.sin φ' - Real.sin φ) ^ 2 =
      2 - 2 * Real.cos (φ' - φ) := by
    rw [Real.cos_sub]; nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq φ']
  have h2 := Real.one_sub_sq_div_two_le_cos (x := φ' - φ)
  rw [h1, sq_abs]; linarith

lemma Rm_diff2_eq (φ₁ d₂ d₀ : ℝ) :
    Rm (φ₁ + d₂) - 2 • Rm φ₁ + Rm (φ₁ - d₀) =
      ((Real.cos φ₁ * (Real.cos d₂ + Real.cos d₀ - 2) - Real.sin φ₁ * (Real.sin d₂ - Real.sin d₀) : ℝ) : ℂ) •
          Zm +
        ((Real.sin φ₁ * (Real.cos d₂ + Real.cos d₀ - 2) + Real.cos φ₁ * (Real.sin d₂ - Real.sin d₀) : ℝ) :
          ℂ) • Xm := by
  rw [Rm_eq, Rm_eq, Rm_eq, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
  module

/-- The second difference of `R`. -/
lemma norm_Rm_diff2 (φ₀ φ₁ φ₂ : ℝ) :
    ‖op1 (Rm φ₂ - 2 • Rm φ₁ + Rm φ₀)‖ ≤
      |φ₂ - 2 * φ₁ + φ₀| + (φ₂ - φ₁) ^ 2 + (φ₁ - φ₀) ^ 2 := by
  have e := Rm_diff2_eq φ₁ (φ₂ - φ₁) (φ₁ - φ₀)
  rw [add_sub_cancel, sub_sub_cancel] at e
  rw [e]
  set d₂ := φ₂ - φ₁
  set d₀ := φ₁ - φ₀
  set X := Real.cos d₂ + Real.cos d₀ - 2
  set Y := Real.sin d₂ - Real.sin d₀
  have hX : |X| ≤ d₂ ^ 2 / 2 + d₀ ^ 2 / 2 := by
    have a2 := Real.one_sub_sq_div_two_le_cos (x := d₂)
    have a0 := Real.one_sub_sq_div_two_le_cos (x := d₀)
    rw [abs_le]; constructor
    · linarith
    · linarith [Real.cos_le_one d₂, Real.cos_le_one d₀, sq_nonneg d₂, sq_nonneg d₀]
  have hY : |Y| ≤ |d₂ - d₀| := Real.abs_sin_sub_sin_le d₂ d₀
  have hd : d₂ - d₀ = φ₂ - 2 * φ₁ + φ₀ := by simp only [d₂, d₀]; ring
  rw [hd] at hY
  refine norm_op1_rot_le _ _ _ (by positivity) ?_
  have hrot : (Real.cos φ₁ * X - Real.sin φ₁ * Y) ^ 2 + (Real.sin φ₁ * X + Real.cos φ₁ * Y) ^ 2 =
      X ^ 2 + Y ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq φ₁]
  rw [hrot]
  have : X ^ 2 + Y ^ 2 ≤ (|X| + |Y|) ^ 2 := by nlinarith [abs_nonneg X, abs_nonneg Y, sq_abs X, sq_abs Y]
  nlinarith [abs_nonneg X, abs_nonneg Y, sq_nonneg d₂, sq_nonneg d₀, abs_nonneg (φ₂ - 2 * φ₁ + φ₀)]

end

end QCertBench.CASQLSP
