import QCertBench.CONV.Main
import QCertBench.DFT.Quantum

/-!
# CONV: sanity checks

`QCertBench.CONV.Statement` has no hypotheses, so nothing in it can be vacuous. These checks are
about the definitions and the conventions (`ITEM.md`, R3–R8):

* **The shift direction** (R4): `τ_t |j⟩ = |j + t⟩`, and `τ_t` is Mathlib's circulant matrix of `|t⟩`.
* **`N = 1`**: `F_1 = τ_t = φ_t = (1)`, and the convolution is `a_0 b_0`.
* **`N = 2`**: `F_2 = H`, `τ_1 = X`, `φ_1 = Z`, so Lomont's (69) is `H X = Z H`, also checked entry by
  entry without (69); and the Fourier basis state `F_2|1⟩ = |−⟩` has the eigenvalue `ω_2^{−1} = −1`.
* **The identity circulant** `circulant δ_0 = I`: `F_N I F_N^† = I`, and every eigenvalue
  `√N (F_N δ_0)_g` is `1`.
* **Convolution with a delta**: `a ⊛ δ_0 = a`, and both sides of `ConvolutionSqrtN` are `F_N a`;
  de Wolf's `a ∗ δ_0 = a/√N`.
* **dW's real vectors** (R6): `Exercise2` for `a, b ∈ ℝ^N`.
* **Lomont (67) and (68)** for `ℤ_N` (issue CONV-3): true as printed; the agent's check, not counted.
-/

namespace QCertBench.CONV

open Matrix QCertBench.DFT

noncomputable section

/-! ### The direction of the shift (R4) -/

/-- `τ_t |j⟩ = |j + t⟩`: the shift `x ↦ x + t` (Lomont (58)). -/
theorem shift_single {n : ℕ} (t j : Fin (n + 1)) :
    shift (n + 1) t *ᵥ Pi.single j 1 = Pi.single (j + t) 1 := by
  ext i
  rw [shift_mulVec]
  simp [Pi.single_apply, sub_eq_iff_eq_add]

/-- `τ_t` is Mathlib's circulant matrix of `|t⟩`. -/
theorem shift_eq_circulant {n : ℕ} (t : Fin (n + 1)) :
    shift (n + 1) t = circulant (Pi.single t 1) := by
  ext i j
  simp [shift, circulant_apply, Pi.single_apply, sub_eq_iff_eq_add]

/-! ### `N = 1` -/

theorem dft_one : dft 1 = 1 := by
  ext j k
  fin_cases j; fin_cases k
  simp [dft_apply, scale]

theorem shift_one (t : Fin 1) : shift 1 t = 1 := by
  ext i j
  fin_cases i; fin_cases j; fin_cases t
  simp [shift]

theorem phase_one (t : Fin 1) : phase 1 t = 1 := by
  ext i j
  fin_cases i; fin_cases j; fin_cases t
  simp [phase]

/-- `N = 1`: (69) is `1 · 1 = 1 · 1`. -/
theorem shiftLaw_one (t : Fin 1) : dft 1 * shift 1 t = phase 1 t * dft 1 := by
  rw [dft_one, shift_one, phase_one]

/-- `N = 1`: the cyclic convolution is the product `a_0 b_0`. -/
theorem cconv_one (a b : Fin 1 → ℂ) (l : Fin 1) : cconv 1 a b l = a 0 * b 0 := by
  fin_cases l
  simp [cconv]

/-! ### `N = 2`: `F_2 = H`, `τ_1 = X`, `φ_1 = Z` -/

theorem shift_two : shift 2 1 = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shift]

theorem phase_two : phase 2 1 = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase, root_two]

/-- `N = 2`: Lomont's (69) for `t = 1` is `H X = Z H`. -/
theorem hadamard_X_eq_Z_hadamard :
    CIRCUIT.hadamardMat * !![0, 1; 1, 0] = !![1, 0; 0, -1] * CIRCUIT.hadamardMat := by
  have h := shiftLaw 2 1
  rwa [dft_two, shift_two, phase_two] at h

/-- The same identity, computed entry by entry without (69). -/
theorem hadamard_X_eq_Z_hadamard' :
    CIRCUIT.hadamardMat * !![0, 1; 1, 0] = !![1, 0; 0, -1] * CIRCUIT.hadamardMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CIRCUIT.hadamardMat, mul_apply, Fin.sum_univ_two]

/-- `N = 2` (R4): the Fourier basis state `F_2|1⟩ = |−⟩` is an eigenvector of `X = τ_1` with the
eigenvalue `ω_2^{−1} = −1`. -/
theorem shift_two_minus :
    shift 2 1 *ᵥ (dft 2 *ᵥ Pi.single 1 1) = (-1 : ℂ) • (dft 2 *ᵥ Pi.single 1 1) := by
  rw [shift_dft_single]
  congr 1
  rw [root_two]
  norm_num

/-! ### The identity circulant -/

/-- `(F_N δ_0)_g = 1/√N`. -/
theorem dft_delta {n : ℕ} (g : Fin (n + 1)) :
    (dft (n + 1) *ᵥ Pi.single 0 1) g = scale (n + 1) := by
  rw [mulVec_single_apply, dft_apply]
  simp

/-- The identity is the circulant matrix of `δ_0` (Mathlib's `circulant_single_one`); `F_N I F_N^† = I`
agrees with `CirculantDiagonal`, whose eigenvalues `√N (F_N δ_0)_g` are all `1`. -/
theorem identity_circulant (n : ℕ) :
    circulant (Pi.single 0 1 : Fin (n + 1) → ℂ) = 1 ∧
    dft (n + 1) * circulant (Pi.single 0 1) * (dft (n + 1))ᴴ = 1 ∧
    ∀ g : Fin (n + 1),
      ((Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) * (dft (n + 1) *ᵥ Pi.single 0 1) g = 1 := by
  refine ⟨circulant_single_one ℂ (Fin (n + 1)), ?_, fun g => ?_⟩
  · rw [circulant_single_one, Matrix.mul_one, dft_mul_conjTranspose_dft]
  · rw [dft_delta]
    exact sqrt_mul_scale (by omega)

/-! ### Convolution with a delta -/

/-- `a ⊛ δ_0 = a`. -/
theorem cconv_delta {n : ℕ} (a : Fin (n + 1) → ℂ) : cconv (n + 1) a (Pi.single 0 1) = a := by
  funext l
  simp [cconv, Pi.single_apply, sub_eq_zero]

/-- de Wolf's `a ∗ δ_0 = a/√N`. -/
theorem dwConv_delta {n : ℕ} (a : Fin (n + 1) → ℂ) :
    dwConv (n + 1) a (Pi.single 0 1) = scale (n + 1) • a := by
  funext l
  simp [dwConv, Pi.single_apply, sub_eq_zero, scale]

/-- `ConvolutionSqrtN` with `b = δ_0`: its left side is `F_N (a ⊛ δ_0) = F_N a`, and its right side
`√N (F_N a)_ℓ (F_N δ_0)_ℓ` is `(F_N a)_ℓ` too. -/
theorem convolution_delta {n : ℕ} (a : Fin (n + 1) → ℂ) (l : Fin (n + 1)) :
    (dft (n + 1) *ᵥ cconv (n + 1) a (Pi.single 0 1)) l = (dft (n + 1) *ᵥ a) l ∧
    ((Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) *
        ((dft (n + 1) *ᵥ a) l * (dft (n + 1) *ᵥ Pi.single 0 1) l) = (dft (n + 1) *ᵥ a) l := by
  refine ⟨by rw [cconv_delta], ?_⟩
  rw [dft_delta]
  linear_combination (dft (n + 1) *ᵥ a) l * sqrt_mul_scale (N := n + 1) (by omega)

/-! ### de Wolf's real vectors (R6) -/

/-- dW's Exercise 2 is for `a, b ∈ ℝ^N`: the instance of `Exercise2` with real entries. -/
theorem exercise2_real (N : ℕ) (a b : Fin N → ℝ) (l : Fin N) :
    (dft N *ᵥ dwConv N (fun j => (a j : ℂ)) (fun j => (b j : ℂ))) l =
      (dft N *ᵥ fun j => (a j : ℂ)) l * (dft N *ᵥ fun j => (b j : ℂ)) l :=
  exercise2 N _ _ l

/-! ### Lomont (67) and (68) for `ℤ_N` (issue CONV-3; the agent's check, not counted) -/

/-- Lomont (67): `χ_h(t) τ_t φ_h = φ_h τ_t`, with `χ_h(t) = ω_N^{ht}`. -/
theorem lomont67 (N : ℕ) (h t : Fin N) :
    root N ^ ((h : ℕ) * (t : ℕ)) • (shift N t * phase N h) = phase N h * shift N t := by
  ext i j
  rw [Matrix.smul_apply, phase, mul_diagonal, diagonal_mul, smul_eq_mul]
  simp only [shift, of_apply]
  by_cases hij : i = t + j
  · subst hij
    simp [root_pow_val_add_mul, Nat.mul_comm (h : ℕ) (t : ℕ)]
  · simp [hij]

/-- Lomont (68): `F_N φ_h = τ_{−h} F_N`. -/
theorem lomont68 {n : ℕ} (h : Fin (n + 1)) :
    dft (n + 1) * phase (n + 1) h = shift (n + 1) (-h) * dft (n + 1) := by
  ext a g
  rw [phase, mul_diagonal, mul_apply]
  have e : ∀ i : Fin (n + 1), (a = -h + i) ↔ (i = a + h) := fun i => by
    rw [eq_neg_add_iff_add_eq, add_comm h a, eq_comm]
  simp only [shift, of_apply, ite_mul, one_mul, zero_mul, e, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, dft_apply]
  rw [root_pow_val_add_mul]
  ring

end

end QCertBench.CONV
