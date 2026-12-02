import QCertBench.CONV.Statement
import QCertBench.DFT.Basic

/-!
# CONV: the characters of `ℤ_N`, the actions of `τ_t` and `φ_h`, and Lomont's (69)

Lomont's proof of Theorem 3.12 (69) (arXiv:quant-ph/0411037v1, p. 21) is a chain of equalities that
uses `I = ∑_g |g⟩⟨g|` and the multiplicativity `χ_g(t + g') = χ_g(t) χ_g(g')` of the characters. For
`G = ℤ_N` the character is `χ_g(x) = ω_N^{gx}`, and the multiplicativity is
`ω_N^{g((t + g') mod N)} = ω_N^{gt} ω_N^{gg'}`, from `ω_N^N = 1` (`root_pow_mul_val_add`). The chain
is then the entry `(g, g')` of both sides (`shiftLaw`).
-/

namespace QCertBench.CONV

open Matrix QCertBench.DFT

noncomputable section

/-- `ω_N^{m mod N} = ω_N^m`. -/
lemma root_pow_mod (N m : ℕ) : root N ^ (m % N) = root N ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m N]
  rw [pow_add, pow_mul, root_pow_self, one_pow, mul_one]

/-- The character `x ↦ ω_N^x` of `ℤ_N` is additive on labels: `ω_N^{(a + b) mod N} = ω_N^a ω_N^b`. -/
lemma root_pow_val_add (N : ℕ) (a b : Fin N) :
    root N ^ ((a + b : Fin N) : ℕ) = root N ^ (a : ℕ) * root N ^ (b : ℕ) := by
  rw [Fin.val_add, root_pow_mod, pow_add]

/-- Lomont's multiplicativity for `ℤ_N`: `χ_g(t + j) = χ_g(t) χ_g(j)` with `χ_g(x) = ω_N^{gx}`. -/
lemma root_pow_mul_val_add (N g : ℕ) (t j : Fin N) :
    root N ^ (g * ((t + j : Fin N) : ℕ)) = root N ^ (g * (t : ℕ)) * root N ^ (g * (j : ℕ)) := by
  rw [mul_comm g, pow_mul, root_pow_val_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm (t : ℕ),
    mul_comm (j : ℕ)]

/-- The same with the label first: `ω_N^{((a + b) mod N) h} = ω_N^{ah} ω_N^{bh}`. -/
lemma root_pow_val_add_mul (N h : ℕ) (a b : Fin N) :
    root N ^ (((a + b : Fin N) : ℕ) * h) = root N ^ ((a : ℕ) * h) * root N ^ ((b : ℕ) * h) := by
  rw [mul_comm _ h, root_pow_mul_val_add, mul_comm h, mul_comm h]

/-- `F_N F_N^† = I`, from DFT's unitarity. -/
lemma dft_mul_conjTranspose_dft (N : ℕ) : dft N * (dft N)ᴴ = 1 := by
  have h := mem_unitaryGroup_iff.mp (dft_mem_unitaryGroup N)
  rwa [star_eq_conjTranspose] at h

/-- `√N · (1/√N) = 1` for `N ≠ 0`. -/
lemma sqrt_mul_scale {N : ℕ} (hN : N ≠ 0) : ((Real.sqrt N : ℝ) : ℂ) * scale N = 1 := by
  refine mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr ?_))
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)

/-- A matrix maps `|g⟩` to its column `g`. -/
lemma mulVec_single_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (g x : Fin N) :
    (A *ᵥ Pi.single g 1) x = A x g := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-- The shift acts by `(τ_t v)_i = v_{i - t}` (for `N ≥ 1`, where `ℤ_N` is a group). -/
lemma shift_mulVec {n : ℕ} (t : Fin (n + 1)) (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (shift (n + 1) t *ᵥ v) i = v (i - t) := by
  have h : ∀ x : Fin (n + 1), (i = t + x) ↔ (x = i - t) := fun x => by
    rw [eq_sub_iff_add_eq, add_comm t x, eq_comm]
  simp [mulVec, dotProduct, shift, h]

/-- The phase operator on `|g⟩`: `φ_t |g⟩ = ω_N^{gt} |g⟩`. -/
lemma phase_mulVec_single (N : ℕ) (t g : Fin N) :
    phase N t *ᵥ Pi.single g 1 = root N ^ ((g : ℕ) * (t : ℕ)) • Pi.single g 1 := by
  ext x
  rw [phase, mulVec_diagonal]
  by_cases h : x = g
  · subst h
    simp
  · simp [h]

/-- **Lomont Theorem 3.12, Eq. (69)**, `G = ℤ_N`: `F_N τ_t = φ_t F_N`. Entry `(g, j)`: the left side
is `(F_N)_{g, t + j} = (1/√N) ω_N^{g(t + j)}` and the right side is `ω_N^{gt} (1/√N) ω_N^{gj}`. -/
theorem shiftLaw : ShiftLaw := by
  intro N t
  ext g j
  rw [mul_apply, phase, diagonal_mul]
  simp only [shift, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, dft_apply]
  rw [root_pow_mul_val_add]
  ring

end

end QCertBench.CONV
