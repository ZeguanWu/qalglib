import QCertBench.FPAA.Pal
import QCertBench.FPAA.Cheb
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# FPAA: the palindromic `2 × 2` product `K`

For odd `L = 2l + 1`, a real `g`, and a real rotation `R = [[x, −σ], [σ, x]]` (`x² + σ² = 1`), let
`E_k = diag(z_k, z̄_k)` with `z_k = cos(kπ/L) + i g sin(kπ/L)` and
`K = R E_{L−1} R ⋯ E_1 R` (`pdesc R E 0 (L − 1)`). Then

`K₀₀ = (−1)^l V_L(x, (1 − g²)/4)`,

with `V` the Lucas sequence (`lucasV`). Proof (`items/FPAA/ITEM.md`, "Proof route", steps 4–6):
`X K X = Kᵀ`, so `K₀₀ = tr K / 2`; `E_k = ζ^k P₊ + ζ^{−k} P₋` with `ζ = e^{iπ/L}`, so the cyclic
trace lemma (`trace_prodBelow`) gives `tr K = (−1)^l (tr((P₋R)^L) + tr((P₊R)^L))`; and
`P_± R` has trace `x` and determinant `(1 − g²)/4`.
-/

namespace QCertBench.FPAA

open Matrix QCertBench.CIRCUIT

noncomputable section

/-- `z_k = cos(kπ/L) + i g sin(kπ/L)`. -/
def zk (L : ℕ) (g : ℝ) (k : ℕ) : ℂ :=
  (Real.cos (k * Real.pi / L) : ℂ) + ((g * Real.sin (k * Real.pi / L) : ℝ) : ℂ) * Complex.I

/-- `z̄_k = cos(kπ/L) − i g sin(kπ/L)`. -/
def zbk (L : ℕ) (g : ℝ) (k : ℕ) : ℂ :=
  (Real.cos (k * Real.pi / L) : ℂ) - ((g * Real.sin (k * Real.pi / L) : ℝ) : ℂ) * Complex.I

/-- `E_k = diag(z_k, z̄_k)`. -/
def Emat (L : ℕ) (g : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![zk L g k, 0; 0, zbk L g k]

/-- The real rotation `[[x, −σ], [σ, x]]`. -/
def Rmat (x σ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x : ℂ), -(σ : ℂ); (σ : ℂ), (x : ℂ)]

/-- `P₊ = diag((1 + g)/2, (1 − g)/2)`. -/
def Pplus (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 + g) / 2 : ℝ) : ℂ), 0; 0, (((1 - g) / 2 : ℝ) : ℂ)]

/-- `P₋ = diag((1 − g)/2, (1 + g)/2)`. -/
def Pminus (g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 - g) / 2 : ℝ) : ℂ), 0; 0, (((1 + g) / 2 : ℝ) : ℂ)]

/-- `ζ = e^{iπ/L}`. -/
def zeta (L : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / L)

/-! ## `ζ` -/

lemma zeta_pow (L k : ℕ) :
    zeta L ^ k = (Real.cos (k * Real.pi / L) : ℂ) + (Real.sin (k * Real.pi / L) : ℂ) * Complex.I := by
  rw [zeta, ← Complex.exp_nat_mul]
  have : (k : ℂ) * (Real.pi * Complex.I / L) = ((k * Real.pi / L : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma zeta_pow_inv (L k : ℕ) :
    (zeta L ^ k)⁻¹ = (Real.cos (k * Real.pi / L) : ℂ) - (Real.sin (k * Real.pi / L) : ℂ) * Complex.I := by
  rw [zeta, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  have : -((k : ℂ) * (Real.pi * Complex.I / L)) = ((-(k * Real.pi / L) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg]
  push_cast
  ring

lemma zeta_pow_self {L : ℕ} (hL : L ≠ 0) : zeta L ^ L = -1 := by
  rw [zeta, ← Complex.exp_nat_mul]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  rw [show (L : ℂ) * (Real.pi * Complex.I / L) = Real.pi * Complex.I by field_simp,
    Complex.exp_pi_mul_I]

lemma zeta_sq_primitive {L : ℕ} (hL : L ≠ 0) : IsPrimitiveRoot (zeta L ^ 2) L := by
  have h := Complex.isPrimitiveRoot_exp L hL
  rw [zeta, ← Complex.exp_nat_mul]
  convert h using 2
  push_cast
  ring

/-! ## `E_k` -/

lemma Emat_eq (L : ℕ) (g : ℝ) (k : ℕ) :
    Emat L g k = zeta L ^ k • Pplus g + (zeta L ^ k)⁻¹ • Pminus g := by
  rw [zeta_pow_inv, zeta_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Emat, Pplus, Pminus, zk, zbk] <;> ring

lemma Emat_zero (L : ℕ) (g : ℝ) : Emat L g 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Emat, zk, zbk]

lemma Emat_transpose (L : ℕ) (g : ℝ) (k : ℕ) : (Emat L g k)ᵀ = Emat L g k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Emat]

lemma Emat_mul_eq_tfac (L : ℕ) (g : ℝ) (R : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    Emat L g k * R = tfac (zeta L) 1 (Pplus g) (Pminus g) R k := by
  rw [Emat_eq, tfac, one_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]

/-- `X E_k X = −E_{L−k}` for `k ≤ L`. -/
lemma conj_Emat {L : ℕ} (hL : L ≠ 0) (g : ℝ) {k : ℕ} (hk : k ≤ L) :
    pauliXMat * Emat L g k * pauliXMat = -Emat L g (L - k) := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  have harg : ((L - k : ℕ) : ℝ) * Real.pi / L = Real.pi - k * Real.pi / L := by
    rw [Nat.cast_sub hk]; field_simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliXMat, Emat, zk, zbk, Matrix.mul_apply, Fin.sum_univ_two, harg, Real.cos_pi_sub,
      Real.sin_pi_sub] <;> ring

/-! ## `2 × 2` traces -/

lemma pauliX_mul_self : pauliXMat * pauliXMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma conj_Rmat (x σ : ℝ) : pauliXMat * Rmat x σ * pauliXMat = (Rmat x σ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Rmat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cayley–Hamilton for `2 × 2` matrices. -/
lemma mul_self_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M * M = trace M • M - det M • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- `tr(M^n) = V_n(tr M, det M)`. -/
lemma trace_pow_two (M : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    trace (M ^ n) = lucasV (trace M) (det M) n := by
  have key : ∀ n, trace (M ^ n) = lucasV (trace M) (det M) n ∧
      trace (M ^ (n + 1)) = lucasV (trace M) (det M) (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, by simp [lucasV]⟩
      simp [lucasV]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, lucasV, ← ih.1, ← ih.2, pow_add, pow_two, mul_self_two,
        Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul,
        trace_smul, ← pow_succ, smul_eq_mul, smul_eq_mul]
  exact (key n).1

lemma trace_Pplus_mul (g x σ : ℝ) : trace (Pplus g * Rmat x σ) = x := by
  simp [Pplus, Rmat, Matrix.trace_fin_two]
  ring

lemma trace_Pminus_mul (g x σ : ℝ) : trace (Pminus g * Rmat x σ) = x := by
  simp [Pminus, Rmat, Matrix.trace_fin_two]
  ring

lemma det_Pplus_mul {x σ : ℝ} (h : x ^ 2 + σ ^ 2 = 1) (g : ℝ) :
    det (Pplus g * Rmat x σ) = ((1 - g ^ 2) / 4 : ℝ) := by
  rw [det_mul]
  simp [Pplus, Rmat, Matrix.det_fin_two]
  have h' : (x : ℂ) ^ 2 + (σ : ℂ) ^ 2 = 1 := by exact_mod_cast h
  linear_combination ((1 - (g : ℂ) ^ 2) / 4) * h'

lemma det_Pminus_mul {x σ : ℝ} (h : x ^ 2 + σ ^ 2 = 1) (g : ℝ) :
    det (Pminus g * Rmat x σ) = ((1 - g ^ 2) / 4 : ℝ) := by
  rw [det_mul]
  simp [Pminus, Rmat, Matrix.det_fin_two]
  have h' : (x : ℂ) ^ 2 + (σ : ℂ) ^ 2 = 1 := by exact_mod_cast h
  linear_combination ((1 - (g : ℂ) ^ 2) / 4) * h'

/-! ## `K₀₀` -/

/-- `∏_{k < 2l+1} ζ^k = (−1)^l`. -/
lemma prod_zeta_pow (l : ℕ) :
    ∏ k ∈ Finset.range (2 * l + 1), zeta (2 * l + 1) ^ k = (-1) ^ l := by
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ k ∈ Finset.range (2 * l + 1), k = (2 * l + 1) * l := by
    have := Finset.sum_range_id_mul_two (2 * l + 1)
    rw [show 2 * l + 1 - 1 = 2 * l by omega] at this
    nlinarith
  rw [hs, pow_mul, zeta_pow_self (by omega)]

/-- **The trace of `K`**: `tr K = (−1)^l · 2 V_L(x, (1 − g²)/4)`. -/
lemma trace_K {x σ : ℝ} (h : x ^ 2 + σ ^ 2 = 1) (g : ℝ) (l : ℕ) :
    trace (pdesc (Rmat x σ) (Emat (2 * l + 1) g) 0 (2 * l)) =
      (-1) ^ l * (2 * lucasV x ((1 - g ^ 2) / 4 : ℝ) (2 * l + 1)) := by
  set L := 2 * l + 1 with hL
  have hL0 : L ≠ 0 := by omega
  rw [trace_pdesc _ _ (Emat_zero L g)]
  simp_rw [Emat_mul_eq_tfac]
  rw [trace_prodBelow (Pplus g) (Pminus g) (Rmat x σ) (by omega) (zeta_pow_self hL0)
    (zeta_sq_primitive hL0), prodBelow_const_smul, prodBelow_const_smul, trace_smul, trace_smul,
    Finset.prod_inv_distrib, prod_zeta_pow, trace_pow_two, trace_pow_two, trace_Pplus_mul,
    trace_Pminus_mul, det_Pplus_mul h, det_Pminus_mul h, smul_eq_mul, smul_eq_mul]
  have : ((-1 : ℂ) ^ l)⁻¹ = (-1) ^ l := by rw [← inv_pow, inv_neg_one]
  rw [this]
  ring

/-- **The symmetry** `X K X = Kᵀ`. -/
lemma conj_K (x σ g : ℝ) (l : ℕ) :
    pauliXMat * pdesc (Rmat x σ) (Emat (2 * l + 1) g) 0 (2 * l) * pauliXMat =
      (pdesc (Rmat x σ) (Emat (2 * l + 1) g) 0 (2 * l))ᵀ := by
  rw [conj_pdesc pauliX_mul_self (Rmat x σ) (Emat (2 * l + 1) g)
      (fun k => Emat (2 * l + 1) g (2 * l + 1 - k)) 0 (2 * l)
      fun k _ hk => conj_Emat (by omega) g (by omega),
    pow_mul, neg_one_sq, one_pow, one_smul, conj_Rmat, transpose_pdesc]
  simp_rw [Emat_transpose]
  exact pdesc_eq_pasc _ _ _ (2 * l) 0 0 fun k _ _ => by congr 1; omega

/-- **`K₀₀ = (−1)^l V_L(x, (1 − g²)/4)`.** -/
theorem K_zero_zero {x σ : ℝ} (h : x ^ 2 + σ ^ 2 = 1) (g : ℝ) (l : ℕ) :
    pdesc (Rmat x σ) (Emat (2 * l + 1) g) 0 (2 * l) 0 0 =
      (-1) ^ l * lucasV x ((1 - g ^ 2) / 4 : ℝ) (2 * l + 1) := by
  have hsym : pdesc (Rmat x σ) (Emat (2 * l + 1) g) 0 (2 * l) 1 1 =
      pdesc (Rmat x σ) (Emat (2 * l + 1) g) 0 (2 * l) 0 0 := by
    have h1 := congrFun (congrFun (conj_K x σ g l) 0) 0
    simp only [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at h1
    simpa using h1
  have htr := trace_K h g l
  rw [Matrix.trace_fin_two, hsym] at htr
  linear_combination htr / 2

end

end QCertBench.FPAA
