import QCertBench.CASQLSP.Statement
import QCertBench.QSP.Block
import QCertBench.QUBSIM.Program
import QCertBench.BLOCKENC.Basic

/-!
# CASQLSP: the block encoding of `H(s)` of CAS22 App. E, as an operator (algebra)

The working register of `U_H` has the wires `a₃, a₄, a₂, a₁` (one qubit each, in this order) and then
the `s + n` qubits on which `U_A` acts (its `s` ancillas, then the `n` system qubits). Every operator
used here is a sum of terms `nest A₃ A₄ A₂ A₁ M = A₃ ⊗ A₄ ⊗ A₂ ⊗ A₁ ⊗ M` (item `QSP`'s `anc`, four
times), which multiply slot by slot.

The factors, in CAS22 App. E's order (pp. 41–42; time order is right to left):
`U_H = X₄ · H₃ · CU₀ · CR¹ · SEL · CR⁰ · CU¹ · H₃` (steps 1–8 of p. 42), with
* `CU¹ = 1 − 2 |1⟩⟨1|_{a₃} ⊗ |1⟩⟨1|_{a₄} ⊗ |1⟩⟨1|_{a₁} ⊗ (I ⊗ |b⟩⟨b|)` (E9) and `CU⁰` with
  `|0⟩⟨0|_{a₄}` (the reflection `I − 2|1⟩⟨1| ⊗ |b⟩⟨b|` controlled on `a₃` and `a₄`; CASQLSP-2, -3);
* `CR⁰ = |0⟩⟨0|_{a₄} ⊗ R(s)_{a₂} + |1⟩⟨1|_{a₄} ⊗ H_{a₂}` (E10) and `CR¹` with the roles of `a₄`
  exchanged (E11), `R = [[cos φ, sin φ], [sin φ, −cos φ]]` (127) with the angle `φ` of `f(s)`;
* `SEL = |0⟩⟨0|_{a₂} ⊗ Z_{a₁} + |1⟩⟨1|_{a₂} ⊗ (|0⟩⟨1|_{a₁} ⊗ U_A† + |1⟩⟨0|_{a₁} ⊗ U_A)` (E4, with
  `U_A` and `U_A†` exchanged, CASQLSP-1).

Proved here: `Unest² = 1` (CAS22 (E12)), the anticommutation with `Z` on `a₄`, and Hermiticity.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.QSP (anc anc_mul anc_one anc_apply anc_add_left anc_add_right anc_smul_left
  anc_smul_right anc_zero_right)

noncomputable section

/-! ## `2 × 2` matrices -/

/-- `2 × 2` complex matrices. -/
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- `|0⟩⟨0|`. -/
def P0 : M2 := !![1, 0; 0, 0]
/-- `|1⟩⟨1|`. -/
def P1 : M2 := !![0, 0; 0, 1]
/-- `|0⟩⟨1|`. -/
def E01 : M2 := !![0, 1; 0, 0]
/-- `|1⟩⟨0|`. -/
def E10 : M2 := !![0, 0; 1, 0]
/-- `σ_z`. -/
def Zm : M2 := !![1, 0; 0, -1]
/-- `σ_x`. -/
def Xm : M2 := !![0, 1; 1, 0]
/-- The Hadamard matrix. -/
def Hm : M2 := !![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹;
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹]
/-- CAS22 (127): `R = [[cos φ, sin φ], [sin φ, −cos φ]]`. -/
def Rm (φ : ℝ) : M2 := !![(Real.cos φ : ℂ), (Real.sin φ : ℂ); (Real.sin φ : ℂ), -(Real.cos φ : ℂ)]

lemma Xm_eq : Xm = pauliXMat := rfl
lemma Hm_eq : Hm = hadamardMat := rfl

lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

/-- A tactic for identities between explicit `2 × 2` matrices. -/
macro "m2" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  simp [P0, P1, E01, E10, Zm, Xm, Hm, Rm, Matrix.mul_apply, Fin.sum_univ_two, sqrt2_inv_sq,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, Matrix.one_apply,
    -Complex.ofReal_cos, -Complex.ofReal_sin]))

lemma P0_mul_P0 : P0 * P0 = P0 := by m2
lemma P1_mul_P1 : P1 * P1 = P1 := by m2
lemma P0_mul_P1 : P0 * P1 = 0 := by m2
lemma P1_mul_P0 : P1 * P0 = 0 := by m2
lemma P0_add_P1 : P0 + P1 = 1 := by m2
lemma Xm_mul_Xm : Xm * Xm = 1 := by m2
lemma Zm_mul_Zm : Zm * Zm = 1 := by m2
lemma Hm_mul_Hm : Hm * Hm = 1 := by
  rw [Hm_eq]; exact hadamardMat_mul_self
lemma Rm_mul_Rm (φ : ℝ) : Rm φ * Rm φ = 1 := by
  have h' : (Real.cos φ : ℂ) * Real.cos φ + Real.sin φ * Real.sin φ = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq]; simp
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rm, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    first | ring1 | linear_combination h'
lemma Xm_P0_Xm : Xm * P0 * Xm = P1 := by m2
lemma Xm_P1_Xm : Xm * P1 * Xm = P0 := by m2
lemma P0_Xm_P0 : P0 * Xm * P0 = 0 := by m2
lemma P0_Xm_P1 : P0 * Xm * P1 = E01 := by m2
lemma P1_Xm_P0 : P1 * Xm * P0 = E10 := by m2
lemma P1_Xm_P1 : P1 * Xm * P1 = 0 := by m2
lemma Zm_Xm_Zm : Zm * Xm * Zm = -Xm := by m2
lemma Zm_P0_Zm : Zm * P0 * Zm = P0 := by m2
lemma Zm_P1_Zm : Zm * P1 * Zm = P1 := by m2
lemma Xm_mul_P0 : Xm * P0 = E10 := by m2
lemma Xm_mul_P1 : Xm * P1 = E01 := by m2
lemma E01_mul_E10 : E01 * E10 = P0 := by m2
lemma E10_mul_E01 : E10 * E01 = P1 := by m2
lemma E01_mul_E01 : E01 * E01 = 0 := by m2
lemma E10_mul_E10 : E10 * E10 = 0 := by m2
lemma P0_mul_E01 : P0 * E01 = E01 := by m2
lemma E01_mul_P1 : E01 * P1 = E01 := by m2
lemma P1_mul_E10 : P1 * E10 = E10 := by m2
lemma E10_mul_P0 : E10 * P0 = E10 := by m2
lemma P1_mul_E01 : P1 * E01 = 0 := by m2
lemma P0_mul_E10 : P0 * E10 = 0 := by m2
lemma E01_mul_P0 : E01 * P0 = 0 := by m2
lemma E10_mul_P1 : E10 * P1 = 0 := by m2

lemma P0_ct : P0ᴴ = P0 := by m2
lemma P1_ct : P1ᴴ = P1 := by m2
lemma E01_ct : E01ᴴ = E10 := by m2
lemma E10_ct : E10ᴴ = E01 := by m2
lemma Zm_ct : Zmᴴ = Zm := by m2
lemma Xm_ct : Xmᴴ = Xm := by m2
lemma Hm_ct : Hmᴴ = Hm := by rw [Hm_eq]; exact hadamardMat_conjTranspose
lemma Rm_ct (φ : ℝ) : (Rm φ)ᴴ = Rm φ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rm, conjTranspose_apply, Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-! ## Tensor products of four qubits and a register -/

lemma anc_zero_left {k : ℕ} (B : Op k) : anc (0 : M2) B = 0 := by
  ext x y; simp [anc_apply, op1]

lemma anc_conjTranspose {k : ℕ} (A : M2) (B : Op k) : (anc A B)ᴴ = anc Aᴴ Bᴴ := by
  ext x y
  simp only [conjTranspose_apply, anc_apply, op1, of_apply, star_mul']
  try ring

lemma anc_sub_right {k : ℕ} (A : M2) (B B' : Op k) : anc A (B - B') = anc A B - anc A B' := by
  ext x y; simp only [anc_apply, Matrix.sub_apply]; ring

lemma anc_neg_right {k : ℕ} (A : M2) (B : Op k) : anc A (-B) = -anc A B := by
  ext x y; simp only [anc_apply, Matrix.neg_apply]; ring

lemma anc_neg_left {k : ℕ} (A : M2) (B : Op k) : anc (-A) B = -anc A B := by
  ext x y; simp only [anc_apply, op1, of_apply, Matrix.neg_apply]; ring

variable {s n : ℕ}

/-- The working register of `U_H`: `a₃, a₄, a₂, a₁`, then the `s + n` qubits of `U_A`. -/
abbrev Kw (s n : ℕ) : ℕ := 1 + (1 + (1 + (1 + (s + n))))

/-- `A₃ ⊗ A₄ ⊗ A₂ ⊗ A₁ ⊗ M` on the working register. -/
def nest (A3 A4 A2 A1 : M2) (M : Op (s + n)) : Op (Kw s n) :=
  anc A3 (anc A4 (anc A2 (anc A1 M)))

lemma nest_mul (A3 A4 A2 A1 B3 B4 B2 B1 : M2) (M N : Op (s + n)) :
    nest A3 A4 A2 A1 M * nest B3 B4 B2 B1 N = nest (A3 * B3) (A4 * B4) (A2 * B2) (A1 * B1) (M * N) := by
  simp only [nest, anc_mul]

lemma nest_one : nest (1 : M2) 1 1 1 (1 : Op (s + n)) = 1 := by
  simp only [nest, anc_one]

lemma nest_ct (A3 A4 A2 A1 : M2) (M : Op (s + n)) :
    (nest A3 A4 A2 A1 M)ᴴ = nest A3ᴴ A4ᴴ A2ᴴ A1ᴴ Mᴴ := by
  simp only [nest, anc_conjTranspose]

lemma nest_add3 (A A' A4 A2 A1 : M2) (M : Op (s + n)) :
    nest (A + A') A4 A2 A1 M = nest A A4 A2 A1 M + nest A' A4 A2 A1 M := by
  simp only [nest, anc_add_left]
lemma nest_add4 (A3 A A' A2 A1 : M2) (M : Op (s + n)) :
    nest A3 (A + A') A2 A1 M = nest A3 A A2 A1 M + nest A3 A' A2 A1 M := by
  simp only [nest, anc_add_left, anc_add_right]
lemma nest_add2 (A3 A4 A A' A1 : M2) (M : Op (s + n)) :
    nest A3 A4 (A + A') A1 M = nest A3 A4 A A1 M + nest A3 A4 A' A1 M := by
  simp only [nest, anc_add_left, anc_add_right]
lemma nest_add1 (A3 A4 A2 A A' : M2) (M : Op (s + n)) :
    nest A3 A4 A2 (A + A') M = nest A3 A4 A2 A M + nest A3 A4 A2 A' M := by
  simp only [nest, anc_add_left, anc_add_right]
lemma nest_addM (A3 A4 A2 A1 : M2) (M M' : Op (s + n)) :
    nest A3 A4 A2 A1 (M + M') = nest A3 A4 A2 A1 M + nest A3 A4 A2 A1 M' := by
  simp only [nest, anc_add_right]
lemma nest_zero3 (A4 A2 A1 : M2) (M : Op (s + n)) : nest 0 A4 A2 A1 M = 0 := by
  simp only [nest, anc_zero_left]
lemma nest_zero4 (A3 A2 A1 : M2) (M : Op (s + n)) : nest A3 0 A2 A1 M = 0 := by
  simp only [nest, anc_zero_left, anc_zero_right]
lemma nest_zero2 (A3 A4 A1 : M2) (M : Op (s + n)) : nest A3 A4 0 A1 M = 0 := by
  simp only [nest, anc_zero_left, anc_zero_right]
lemma nest_zero1 (A3 A4 A2 : M2) (M : Op (s + n)) : nest A3 A4 A2 0 M = 0 := by
  simp only [nest, anc_zero_left, anc_zero_right]
lemma nest_smul (c : ℂ) (A3 A4 A2 A1 : M2) (M : Op (s + n)) :
    nest A3 A4 A2 A1 (c • M) = c • nest A3 A4 A2 A1 M := by
  simp only [nest, anc_smul_right]
lemma nest_neg1 (A3 A4 A2 A1 : M2) (M : Op (s + n)) :
    nest A3 A4 A2 (-A1) M = -nest A3 A4 A2 A1 M := by
  simp only [nest, anc_neg_left, anc_neg_right]
lemma nest_neg4 (A3 A4 A2 A1 : M2) (M : Op (s + n)) :
    nest A3 (-A4) A2 A1 M = -nest A3 A4 A2 A1 M := by
  simp only [nest, anc_neg_left, anc_neg_right]

/-! ## The factors of `U_H` -/

section Factors

variable (UA Bp : Op (s + n)) (φ : ℝ)

/-- `H` on `a₃` (steps 1 and 7). -/
def H3 : Op (Kw s n) := nest Hm 1 1 1 1
/-- `σ^x` on `a₄` (step 8). -/
def X4 : Op (Kw s n) := nest 1 Xm 1 1 1
/-- `σ^z` on `a₄`, the symmetry of the walk. -/
def Zn : Op (Kw s n) := nest 1 Zm 1 1 1
/-- `CU⁰`: the reflection about `|1⟩_{a₁}|b⟩`, controlled on `a₃ = 1` and `a₄ = 0` (step 6). Here
`Bp = I ⊗ |b⟩⟨b|` on the register of `U_A`. -/
def CUa : Op (Kw s n) := 1 - (2 : ℂ) • nest P1 P0 1 P1 Bp
/-- `CU¹`: the same, controlled on `a₃ = 1` and `a₄ = 1` (step 2). -/
def CUb : Op (Kw s n) := 1 - (2 : ℂ) • nest P1 P1 1 P1 Bp
/-- `CR¹(s)`: `R` on `a₂` if `a₄ = 1`, `H` if `a₄ = 0` (step 5, (E11)). -/
def CRa : Op (Kw s n) := nest 1 P1 (Rm φ) 1 1 + nest 1 P0 Hm 1 1
/-- `CR⁰(s)`: `R` on `a₂` if `a₄ = 0`, `H` if `a₄ = 1` (step 3, (E10)). -/
def CRb : Op (Kw s n) := nest 1 P0 (Rm φ) 1 1 + nest 1 P1 Hm 1 1
/-- `U_{A(f)}` of (E4), with `U_A` and `U_A†` exchanged (CASQLSP-1) (step 4). -/
def SEL : Op (Kw s n) := nest 1 1 P0 Zm 1 + nest 1 1 P1 E01 UAᴴ + nest 1 1 P1 E10 UA

/-- **`U_H(s)`** (CAS22 App. E, steps 1–8). -/
def Unest : Op (Kw s n) :=
  X4 * H3 * CUa Bp * CRa φ * SEL UA * CRb φ * CUb Bp * H3

end Factors

/-! ## Each factor is a Hermitian involution -/

section Involutions

variable {UA Bp : Op (s + n)} (φ : ℝ)

lemma X4_mul_X4 : (X4 : Op (Kw s n)) * X4 = 1 := by
  rw [X4, nest_mul]; simp only [mul_one, Xm_mul_Xm]; exact nest_one
lemma H3_mul_H3 : (H3 : Op (Kw s n)) * H3 = 1 := by
  rw [H3, nest_mul]; simp only [mul_one, Hm_mul_Hm]; exact nest_one
lemma Zn_mul_Zn : (Zn : Op (Kw s n)) * Zn = 1 := by
  rw [Zn, nest_mul]; simp only [mul_one, Zm_mul_Zm]; exact nest_one

/-- `(1 − 2P)² = 1` for an idempotent `P`. -/
lemma refl_sq {k : ℕ} {P : Op k} (hP : P * P = P) : (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • P) = 1 := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm, hP]
  module

lemma CUa_mul_CUa (hB : Bp * Bp = Bp) : CUa Bp * CUa Bp = (1 : Op (Kw s n)) := by
  refine refl_sq ?_
  simp only [nest_mul, P1_mul_P1, P0_mul_P0, mul_one, hB]
lemma CUb_mul_CUb (hB : Bp * Bp = Bp) : CUb Bp * CUb Bp = (1 : Op (Kw s n)) := by
  refine refl_sq ?_
  simp only [nest_mul, P1_mul_P1, mul_one, hB]

lemma CRa_mul_CRa : CRa φ * CRa φ = (1 : Op (Kw s n)) := by
  simp only [CRa, add_mul, mul_add, nest_mul, mul_one, P1_mul_P1, P0_mul_P0, P0_mul_P1, P1_mul_P0,
    Rm_mul_Rm, Hm_mul_Hm, nest_zero4, add_zero, zero_add]
  rw [← nest_add4, add_comm, P0_add_P1]; exact nest_one
lemma CRb_mul_CRb : CRb φ * CRb φ = (1 : Op (Kw s n)) := by
  simp only [CRb, add_mul, mul_add, nest_mul, mul_one, P1_mul_P1, P0_mul_P0, P0_mul_P1, P1_mul_P0,
    Rm_mul_Rm, Hm_mul_Hm, nest_zero4, add_zero, zero_add]
  rw [← nest_add4, P0_add_P1]; exact nest_one

lemma SEL_mul_SEL (h1 : UA * UAᴴ = 1) (h2 : UAᴴ * UA = 1) : SEL UA * SEL UA = (1 : Op (Kw s n)) := by
  simp only [SEL, add_mul, mul_add, nest_mul, mul_one, P1_mul_P1, P0_mul_P0, P0_mul_P1, P1_mul_P0,
    nest_zero2, Zm_mul_Zm, E01_mul_E10, E10_mul_E01, E01_mul_E01, E10_mul_E10, nest_zero1, h1, h2,
    zero_add, add_zero, one_mul]
  rw [add_assoc, ← nest_add1, add_comm P1 P0, P0_add_P1, ← nest_add2, P0_add_P1, nest_one]

end Involutions

end

end QCertBench.CASQLSP
