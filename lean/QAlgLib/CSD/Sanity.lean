import QAlgLib.CSD.Statement

/-!
# CSD: sanity checks for the statement

AGENTS.md §3 step 2.3 and §4 ("Well-formedness"). The statement's only hypothesis is that `U` is
unitary, with the block sizes summing to `d`; the checks below show:

* `hyps_theoremOne`, `hyps_equalBlocks`, `hyps_tan`: the hypotheses hold together for every
  parameter the sources cover (every `d` and every split `r₁ + r₂ = c₁ + c₂ = d`; every finite
  `ι`; every `n ≥ 1`), so no claim is vacuous;
* `csdForm_transpose_mul_self`, `csdForm_mul_transpose_self`: every matrix of the form of TT23
  Eq. (1) with `C² + S² = I` is real orthogonal, and `cosSinForm_mem_unitaryGroup`: every
  `(C S; S −C)` is unitary. So the right-hand sides of the claims are unitary for every choice
  of the existential data: the conclusions do not contradict the hypothesis, and each claim is a
  characterization of the unitary matrices;
* `csdForm_two`: with `a = b = m = e = 0` and `k = 1`, `csdForm` is the `2 × 2` matrix
  `(c s; s −c)`, the rotation form of TT23 Remark 2.
-/

namespace QAlgLib.CSD

open Matrix Real

/-- The hypotheses of `TheoremOne` hold together for every `d` and every split. -/
theorem hyps_theoremOne (d r₁ r₂ c₁ c₂ : ℕ) (_hr : r₁ + r₂ = d) (_hc : c₁ + c₂ = d) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ, U ∈ unitaryGroup (Fin d) ℂ :=
  ⟨1, one_mem _⟩

/-- The hypotheses of `EqualBlocks` hold together for every finite `ι`. -/
theorem hyps_equalBlocks (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ, U ∈ unitaryGroup (ι ⊕ ι) ℂ :=
  ⟨1, one_mem _⟩

/-- The hypotheses of `TanTheorem32` hold together for every `n ≥ 1`. -/
theorem hyps_tan (n : ℕ) (_hn : 1 ≤ n) :
    ∃ U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ, U ∈ unitaryGroup (Fin (2 ^ n)) ℂ :=
  ⟨1, one_mem _⟩

section Forms

variable {A B K M E : Type*} [Fintype A] [Fintype B] [Fintype K] [Fintype M] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq K] [DecidableEq M] [DecidableEq E]

/-- `DᵀD = I` for every `D` of the form of TT23 Eq. (1) with `C² + S² = I`. -/
theorem csdForm_transpose_mul_self (C S : K → ℝ) (h : ∀ j, C j ^ 2 + S j ^ 2 = 1) :
    (csdForm A B M E C S)ᵀ * csdForm A B M E C S = 1 := by
  have h₁ : ∀ j, C j * C j + S j * S j = 1 := fun j => by rw [← sq, ← sq, h]
  have h₂ : ∀ j, S j * S j + C j * C j = 1 := fun j => by rw [← sq, ← sq, add_comm, h]
  ext ((i|i|i)|(i|i|i)) ((j|j|j)|(j|j|j)) <;>
    simp [csdForm, blk3, mul_apply, Fintype.sum_sum_type, diagonal_apply, one_apply] <;>
    split_ifs <;> simp_all [mul_comm]

/-- `DDᵀ = I` for every `D` of the form of TT23 Eq. (1) with `C² + S² = I`. -/
theorem csdForm_mul_transpose_self (C S : K → ℝ) (h : ∀ j, C j ^ 2 + S j ^ 2 = 1) :
    csdForm A B M E C S * (csdForm A B M E C S)ᵀ = 1 := by
  have h₁ : ∀ j, C j * C j + S j * S j = 1 := fun j => by rw [← sq, ← sq, h]
  have h₂ : ∀ j, S j * S j + C j * C j = 1 := fun j => by rw [← sq, ← sq, add_comm, h]
  ext ((i|i|i)|(i|i|i)) ((j|j|j)|(j|j|j)) <;>
    simp [csdForm, blk3, mul_apply, Fintype.sum_sum_type, diagonal_apply, one_apply] <;>
    split_ifs <;> simp_all [mul_comm]

end Forms

/-- Tan's middle factor `(C S; S −C)` is unitary for every choice of angles. -/
theorem cosSinForm_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) :
    cosSinForm θ ∈ unitaryGroup (ι ⊕ ι) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  have h : ∀ j, (cos (θ j) : ℂ) * cos (θ j) + (sin (θ j) : ℂ) * sin (θ j) = 1 := fun j => by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      cos_sq_add_sin_sq]
    simp
  ext (i | i) (j | j) <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, cosSinForm, fromBlocks_conjTranspose,
      fromBlocks_multiply, diagonal_apply, one_apply, mul_comm] <;>
    split_ifs <;> simp_all [-Complex.ofReal_cos, -Complex.ofReal_sin, add_comm]

/-- With no `0` or `I` blocks and `k = 1`, Eq. (1) is the `2 × 2` rotation form `(c s; s −c)`. -/
theorem csdForm_two (c s : ℝ) :
    csdForm (Fin 0) (Fin 0) (Fin 0) (Fin 0) (fun _ : Fin 1 => c) (fun _ => s)
        (Sum.inl (Sum.inr (Sum.inl 0))) (Sum.inl (Sum.inr (Sum.inl 0))) = c ∧
      csdForm (Fin 0) (Fin 0) (Fin 0) (Fin 0) (fun _ : Fin 1 => c) (fun _ => s)
        (Sum.inl (Sum.inr (Sum.inl 0))) (Sum.inr (Sum.inr (Sum.inl 0))) = s ∧
      csdForm (Fin 0) (Fin 0) (Fin 0) (Fin 0) (fun _ : Fin 1 => c) (fun _ => s)
        (Sum.inr (Sum.inr (Sum.inl 0))) (Sum.inl (Sum.inr (Sum.inl 0))) = s ∧
      csdForm (Fin 0) (Fin 0) (Fin 0) (Fin 0) (fun _ : Fin 1 => c) (fun _ => s)
        (Sum.inr (Sum.inr (Sum.inl 0))) (Sum.inr (Sum.inr (Sum.inl 0))) = -c := by
  simp [csdForm, blk3]

end QAlgLib.CSD
