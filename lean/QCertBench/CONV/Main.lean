import QCertBench.CONV.Basic
import QCertBench.DFT.Quantum

/-!
# CONV: the shift diagonalization, and the derivation of the circulant and convolution sentences

`statement` is Lomont's (69) for `ℤ_N` (`shiftLaw`, in `Basic.lean`) with its reading as a
diagonalization, by DFT's unitarity: the item's one complete source theorem.

`derived` is the agent's derivation of the block's other two sentences from (69), not a source proof
(issues CONV-1 and CONV-2): a circulant matrix is the combination `∑_t c_t τ_t` of shifts, so
`F_N (circulant c) F_N^† = ∑_t c_t φ_t`, the diagonal matrix of `∑_t c_t ω_N^{gt} = √N (F_N c)_g`; and
`a ⊛ b = circulant b *ᵥ a`, so `F_N (a ⊛ b) = diag(√N F_N b) F_N a`. de Wolf's convolution is
`(1/√N) (a ⊛ b)`, which removes the `√N`.
-/

namespace QCertBench.CONV

open Matrix QCertBench.DFT

noncomputable section

/-- `F_N τ_t F_N^† = φ_t`, from (69) and `F_N F_N^† = I`. -/
lemma dft_shift_conj (N : ℕ) (t : Fin N) : dft N * shift N t * (dft N)ᴴ = phase N t := by
  rw [shiftLaw N t, Matrix.mul_assoc, dft_mul_conjTranspose_dft, Matrix.mul_one]

/-- `τ_t = F_N^† φ_t F_N`, from (69) and `F_N^† F_N = I`. -/
lemma shift_eq_conj (N : ℕ) (t : Fin N) : shift N t = (dft N)ᴴ * phase N t * dft N := by
  rw [Matrix.mul_assoc, ← shiftLaw N t, ← Matrix.mul_assoc, conjTranspose_dft_mul_dft,
    Matrix.one_mul]

/-- `τ_t F_N^† = F_N^† φ_t`. -/
lemma shift_mul_conjTranspose_dft (N : ℕ) (t : Fin N) :
    shift N t * (dft N)ᴴ = (dft N)ᴴ * phase N t := by
  rw [shift_eq_conj N t, Matrix.mul_assoc, dft_mul_conjTranspose_dft, Matrix.mul_one]

/-- `F_N^†|g⟩` is an eigenvector of `τ_t` with eigenvalue `ω_N^{gt}`. -/
lemma shift_conjTranspose_dft_single (N : ℕ) (t g : Fin N) :
    shift N t *ᵥ ((dft N)ᴴ *ᵥ Pi.single g 1) =
      root N ^ ((g : ℕ) * (t : ℕ)) • ((dft N)ᴴ *ᵥ Pi.single g 1) := by
  rw [mulVec_mulVec, shift_mul_conjTranspose_dft, ← mulVec_mulVec, phase_mulVec_single,
    mulVec_smul]

/-- The Fourier basis state `F_N|g⟩` is an eigenvector of `τ_t` with eigenvalue `ω_N^{-gt}`:
`(F_N|g⟩)_{i - t} = (1/√N) ω_N^{g(i - t)} = ω_N^{-gt} (F_N|g⟩)_i`. -/
lemma shift_dft_single (N : ℕ) (t g : Fin N) :
    shift N t *ᵥ (dft N *ᵥ Pi.single g 1) =
      root N ^ (-(((g : ℕ) : ℤ) * ((t : ℕ) : ℤ))) • (dft N *ᵥ Pi.single g 1) := by
  cases N with
  | zero => exact g.elim0
  | succ n =>
    ext i
    have key := root_pow_val_add_mul (n + 1) (g : ℕ) (i - t) t
    rw [sub_add_cancel] at key
    have hz : root (n + 1) ^ (-(((g : ℕ) : ℤ) * ((t : ℕ) : ℤ))) =
        (root (n + 1) ^ ((t : ℕ) * (g : ℕ)))⁻¹ := by
      rw [← Nat.cast_mul, _root_.zpow_neg, zpow_natCast, mul_comm]
    have hne : root (n + 1) ^ ((t : ℕ) * (g : ℕ)) ≠ 0 := pow_ne_zero _ (root_ne_zero _)
    rw [shift_mulVec, Pi.smul_apply, smul_eq_mul, mulVec_single_apply, mulVec_single_apply,
      dft_apply, dft_apply, key, hz]
    field_simp

/-- **Block `conv`, shifts**: `F_N` diagonalizes every cyclic shift. -/
theorem shiftDiagonal : ShiftDiagonal := fun N t =>
  ⟨dft_shift_conj N t, shift_eq_conj N t, shift_conjTranspose_dft_single N t,
    shift_dft_single N t⟩

/-- **The statement of item `CONV`**: Lomont (69) for `ℤ_N` and the diagonalization of every cyclic
shift. -/
theorem statement : Statement :=
  ⟨shiftLaw, shiftDiagonal⟩

/-! ### The agent's derivation of the block's other sentences (CONV-1, CONV-2) -/

/-- A circulant matrix is a combination of shifts: `circulant c = ∑_t c_t τ_t`. -/
lemma circulant_eq_sum_shift {n : ℕ} (c : Fin (n + 1) → ℂ) :
    circulant c = ∑ t : Fin (n + 1), c t • shift (n + 1) t := by
  ext i j
  have h : ∀ t : Fin (n + 1), (i = t + j) ↔ (t = i - j) := fun t => by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp [circulant_apply, Matrix.sum_apply, shift, h]

/-- `∑_t c_t φ_t = diag(∑_t c_t ω_N^{gt})_g`. -/
lemma sum_smul_phase (N : ℕ) (c : Fin N → ℂ) :
    ∑ t : Fin N, c t • phase N t =
      diagonal fun g : Fin N => ∑ t : Fin N, c t * root N ^ ((g : ℕ) * (t : ℕ)) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.sum_apply, phase]
  · simp [Matrix.sum_apply, phase, h]

/-- **Block `conv`, circulant matrices** (the agent's derivation from (69); CONV-2). -/
theorem circulantDiagonal : CirculantDiagonal := by
  intro N c
  cases N with
  | zero => ext i; exact i.elim0
  | succ n =>
    rw [circulant_eq_sum_shift, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, dft_shift_conj]
    rw [sum_smul_phase]
    congr 1
    funext g
    rw [dft_mulVec_apply, ← mul_assoc, sqrt_mul_scale (N := n + 1) (by omega), one_mul]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- `F_N (circulant c) = diag(√N F_N c) F_N`. -/
lemma dft_mul_circulant (N : ℕ) (c : Fin N → ℂ) :
    dft N * circulant c =
      (diagonal fun g => ((Real.sqrt N : ℝ) : ℂ) * (dft N *ᵥ c) g) * dft N := by
  rw [← circulantDiagonal N c, Matrix.mul_assoc (dft N * circulant c), conjTranspose_dft_mul_dft,
    Matrix.mul_one]

/-- The cyclic convolution is a circulant matrix applied to a vector: `a ⊛ b = circulant b *ᵥ a`. -/
lemma cconv_eq_circulant_mulVec (N : ℕ) (a b : Fin N → ℂ) : cconv N a b = circulant b *ᵥ a := by
  funext l
  simp only [cconv, mulVec, dotProduct, circulant_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Block `conv`, convolution**: `F_N (a ⊛ b) = √N (F_N a) ⊙ (F_N b)` (the agent's derivation;
CONV-1). -/
theorem convolutionSqrtN : ConvolutionSqrtN := by
  intro N a b l
  rw [cconv_eq_circulant_mulVec, mulVec_mulVec, dft_mul_circulant, ← mulVec_mulVec,
    mulVec_diagonal]
  ring

/-- **dW §4.3; Ch. 4, Ex. 2**, as printed: `(a ∗ b)^_ℓ = â_ℓ b̂_ℓ` (the agent's derivation; CONV-1). -/
theorem exercise2 : Exercise2 := by
  intro N a b l
  have hN : N ≠ 0 := (Fin.pos l).ne'
  have h : dwConv N a b = scale N • cconv N a b := by
    funext k
    simp [dwConv, cconv, scale]
  rw [h, mulVec_smul, Pi.smul_apply, smul_eq_mul, convolutionSqrtN N a b l]
  linear_combination ((dft N *ᵥ a) l * (dft N *ᵥ b) l) * sqrt_mul_scale hN

/-- The block's other sentences, by the agent's derivation from (69) (not counted; R1). -/
theorem derived : Derived :=
  ⟨circulantDiagonal, exercise2, convolutionSqrtN⟩

end

end QCertBench.CONV
