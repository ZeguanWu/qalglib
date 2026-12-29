import QAlgLib.HALMOSDIL.Statement
import QAlgLib.BLOCKENC.Basic
import QAlgLib.FIDELITY.Basic
import QAlgLib.SVD.Basic

/-!
# HALMOSDIL: sanity checks

The hypotheses of the claims in `QAlgLib.HALMOSDIL.Statement` can hold together, for every size,
every norm in `[0, 1]` and every square matrix, and the definitions and conclusions are not
trivial, also on contractions that are not normal (`CC† ≠ C†C`), where the two square roots of
`hal C` differ.

* **Hypotheses.** For every finite index type `ι` and every real `0 ≤ c ≤ 1`, `C = cI` is a
  contraction with the singular value decomposition `C = I · diag(c) · I†` (`scalar_hyps`), and
  `‖cI‖ = c` when `ι` is nonempty (`norm_smul_one`): the hypotheses of `Unitarity`, `Corner` and
  `Intertwining` hold together for every `b` and every norm in `[0, 1]`. Every square matrix has a
  decomposition `C = LΣR†` of the form `Intertwining` quantifies over (`decomposition_exists`, from
  item `SVD`). The matrix `C₀ = [[0, 1/2], [0, 0]]` is a contraction that is not normal
  (`C0_hyps`), with the decomposition `C₀ = I · diag(1/2, 0) · R₀†`, `R₀ = [[0, 1], [1, 0]]`
  (`C0_decomposition`); `C₁ = [[1/2, 1/2], [0, 0]]` is a contraction (`C1_norm`). The qubit
  claims `QubitBlockEncoding` and `FlagZeroAction` are the case `ι = Qubits k`, for every `k`
  (`FlagZeroAction` holds for every state `ψ`, and `Padding` has no hypothesis). For
  `ScaledBlockEncoding`, `K = gcI` satisfies `‖K‖ ≤ g` for every `g > 0` (`scaled_hyps`).
* **The square roots are the ones the sources mean.** For a contraction `C`, `I − CC†` and
  `I − C†C` are positive semidefinite (`posSemidef_one_sub_mul_conjTranspose`,
  `posSemidef_one_sub_conjTranspose_mul`), and on a positive semidefinite `P`, `cfc Real.sqrt P`
  is positive semidefinite, squares to `P`, and is Mathlib's `CFC.sqrt P`, the unique positive
  semidefinite square root (`sqrt_meaning`, from item `FIDELITY`).
* **The dilation is not trivial.** For real `c`,
  `Hal(cI) = [[cI, √(1 − c²) I], [√(1 − c²) I, −cI]]` (`hal_smul_one`); for `c = 1/2` the
  off-diagonal blocks are `(√3/2) I`, not `0`. For `C₀` the two off-diagonal blocks differ:
  `(I − C₀C₀†)^{1/2} = diag(√3/2, 1)` and `(I − C₀†C₀)^{1/2} = diag(1, √3/2)` (`sqrt_C0_left`,
  `sqrt_C0_right`), and `Hal(C₀)` is unitary (`hal_C0_unitary`). `|0⟩ ⊗ I_b` is an isometry
  (`zeroTensorId_conjTranspose_mul_self`). On qubits, the flag is the first wire, `0` names the
  first block (`flagSplit_append_zero`, `flagSplit_append_one`), and `flagSplit` is a bijection
  (`flagSplitEquiv`, `flagSplit_bijective`), so `halOp C` is `hal C` relabeled.
* **The conclusions reject wrong matrices.** The dilation of `0` without its square-root blocks
  (the zero matrix) is not unitary (`unitarity_rejects`); for `C₀`, the matrix with the two square
  roots swapped (`swapped_not_unitary`) and the one with `−C₀` in place of `−C₀†`
  (`negC_not_unitary`) are not unitary. The identity does not have corner `0`
  (`corner_rejects`). The identity of `Intertwining` depends on which square root stands on which
  side: `C₀` commutes with neither of its two square roots (`intertwining_rejects_left`,
  `intertwining_rejects_right`), and for `C₁` the identity with the two square roots exchanged,
  `C₁(I − C₁C₁†)^{1/2} = (I − C₁†C₁)^{1/2}C₁`, fails (`intertwining_exchanged_rejects`; for `C₀`
  this exchanged identity holds, because `C₀C₀†` and `C₀†C₀` are diagonal). Both equations of
  `Intertwining` hold for `C₀` and the decomposition above (`intertwining_C0`). The identity on
  `1 + k` qubits is not a block encoding of `0` (`blockEncoding_rejects`), and it does not act on
  `|0⟩|0^k⟩` as `FlagZeroAction` requires for `C = 0` (`flagZeroAction_rejects`); `X ⊗ I` is not
  the identity (`padding_rejects`).
-/

namespace QAlgLib.HALMOSDIL

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The hypotheses can hold together -/

/-- For every `0 ≤ c ≤ 1`, `C = cI` is a contraction with the singular value decomposition
`C = I · diag(c) · I†` (`L = R = I`, `σ = c`): the hypotheses of `Unitarity`, `Corner` and
`Intertwining` hold together, for every finite index type. -/
theorem scalar_hyps (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ‖(c : ℂ) • (1 : Matrix ι ι ℂ)‖ ≤ 1 ∧ (1 : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ ∧
      (∀ _ : ι, 0 ≤ c) ∧
      (c : ℂ) • (1 : Matrix ι ι ℂ) =
        1 * diagonal (fun _ : ι => (c : ℂ)) * (1 : Matrix ι ι ℂ)ᴴ := by
  refine ⟨?_, one_mem _, fun _ => hc0, ?_⟩
  · rw [smul_one_eq_diagonal, l2_opNorm_diagonal]
    refine (pi_norm_const_le (c : ℂ)).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hc0]
    exact hc1
  · rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, smul_one_eq_diagonal]

/-- `‖cI‖ = c` for `c ≥ 0` and a nonempty index: every norm in `[0, 1]` occurs. -/
theorem norm_smul_one [Nonempty ι] (c : ℝ) (hc0 : 0 ≤ c) :
    ‖(c : ℂ) • (1 : Matrix ι ι ℂ)‖ = c := by
  rw [smul_one_eq_diagonal, l2_opNorm_diagonal, pi_norm_const, Complex.norm_real,
    Real.norm_of_nonneg hc0]

/-- For every `g > 0` and `0 ≤ c ≤ 1`, `K = gcI` on `k` qubits satisfies `‖K‖ ≤ g`: the
hypotheses of `ScaledBlockEncoding` hold together. -/
theorem scaled_hyps (k : ℕ) (g : ℝ) (hg : 0 < g) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ‖((g * c : ℝ) : ℂ) • (1 : Op k)‖ ≤ g := by
  have hgc : 0 ≤ g * c := mul_nonneg hg.le hc0
  rw [smul_one_eq_diagonal, l2_opNorm_diagonal]
  refine (pi_norm_const_le _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hgc]
  exact mul_le_of_le_one_right hg.le hc1

/-- Every square matrix `C` has a decomposition `C = LΣR†` of the form `Intertwining` quantifies
over: `L`, `R` unitary and `Σ = diag(σ)` with `σ ≥ 0` (item `SVD`'s `MatrixForm`, `R = V†`). -/
theorem decomposition_exists {κ : Type} [Fintype κ] [DecidableEq κ] (C : Matrix κ κ ℂ) :
    ∃ (L R : Matrix κ κ ℂ) (σ : κ → ℝ), L ∈ unitaryGroup κ ℂ ∧ R ∈ unitaryGroup κ ℂ ∧
      (∀ j, 0 ≤ σ j) ∧ C = L * diagonal (fun j => (σ j : ℂ)) * Rᴴ := by
  obtain ⟨U, hU, V, hV, d, hd, h⟩ := QAlgLib.SVD.matrixForm_claim κ C
  exact ⟨U, Vᴴ, d, hU, Unitary.star_mem hV, hd, by rw [conjTranspose_conjTranspose]; exact h⟩

/-! ## A contraction that is not normal -/

/-- `C₀ = [[0, 1/2], [0, 0]]`: its entry in row `0`, column `1` is `1/2`, the others `0`. -/
def C0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then (1 / 2 : ℂ) else 0

/-- `σ₀ = (1/2, 0)`, the singular values of `C₀`. -/
def σ0 : Fin 2 → ℝ := fun j => if j = 0 then 1 / 2 else 0

/-- `R₀ = [[0, 1], [1, 0]]`. -/
def R0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = j then 0 else 1

/-- `√3/2`. -/
def halfSqrt3 : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)

lemma halfSqrt3_sq : halfSqrt3 * halfSqrt3 = 3 / 4 := by
  have h : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [halfSqrt3, ← Complex.ofReal_mul, h]
  norm_num

lemma halfSqrt3_nonneg : (0 : ℂ) ≤ halfSqrt3 :=
  Complex.zero_le_real.mpr (by positivity)

lemma conj_halfSqrt3 : (starRingEnd ℂ) halfSqrt3 = halfSqrt3 :=
  Complex.conj_ofReal _

lemma halfSqrt3_ne_one : halfSqrt3 ≠ 1 := by
  intro h
  have h2 := halfSqrt3_sq
  rw [h] at h2
  norm_num at h2

lemma C0_mul_conjTranspose : C0 * C0ᴴ = diagonal ![1 / 4, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [C0, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat]

lemma C0_conjTranspose_mul : C0ᴴ * C0 = diagonal ![0, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [C0, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat]

lemma one_sub_C0_mul : 1 - C0 * C0ᴴ = diagonal ![3 / 4, 1] := by
  rw [C0_mul_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

lemma one_sub_C0_conjTranspose_mul : 1 - C0ᴴ * C0 = diagonal ![1, 3 / 4] := by
  rw [C0_conjTranspose_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- `C₀` is a contraction (`‖C₀‖² = ‖C₀†C₀‖ = 1/4`) and is not normal (`C₀C₀† ≠ C₀†C₀`). -/
theorem C0_hyps : ‖C0‖ ≤ 1 ∧ C0 * C0ᴴ ≠ C0ᴴ * C0 := by
  refine ⟨?_, ?_⟩
  · have h : ‖C0‖ * ‖C0‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, C0_conjTranspose_mul, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      fin_cases i <;> norm_num
    nlinarith [norm_nonneg C0]
  · rw [C0_mul_conjTranspose, C0_conjTranspose_mul]
    intro h
    have h1 := congrFun (congrFun h 0) 0
    simp at h1

/-- `C₀ = I · diag(σ₀) · R₀†` with `I`, `R₀` unitary and `σ₀ ≥ 0`: the hypotheses of the second
part of `Intertwining` hold for `C₀` with `L = I`, `R = R₀`. -/
theorem C0_decomposition :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ ∧ R0 ∈ unitaryGroup (Fin 2) ℂ ∧
      (∀ j, 0 ≤ σ0 j) ∧ C0 = 1 * diagonal (fun j => (σ0 j : ℂ)) * R0ᴴ := by
  refine ⟨one_mem _, ?_, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · intro j
    fin_cases j <;> norm_num [σ0]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C0, R0, σ0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply]

/-! ## A contraction whose `C†C` is not diagonal -/

/-- `C₁ = [[1/2, 1/2], [0, 0]]`: both entries of row `0` are `1/2`, and row `1` is `0`. -/
def C1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i _ => if i = 0 then (1 / 2 : ℂ) else 0

lemma C1_mul_conjTranspose : C1 * C1ᴴ = diagonal ![1 / 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C1, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- `C₁` is a contraction: `‖C₁‖² = ‖C₁†‖² = ‖C₁C₁†‖ = 1/2`. -/
theorem C1_norm : ‖C1‖ ≤ 1 := by
  have h : ‖C1ᴴ‖ * ‖C1ᴴ‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose, C1_mul_conjTranspose,
      l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i <;> norm_num
  rw [l2_opNorm_conjTranspose] at h
  nlinarith [norm_nonneg C1]

/-! ## The square roots are the ones the sources mean -/

open scoped MatrixOrder in
/-- For a contraction `C`, `I − CC†` is positive semidefinite: `CC† ≤ ‖C‖² I ≤ I` (Mathlib's
`CStarAlgebra.mul_star_le_algebraMap_norm_sq`). -/
theorem posSemidef_one_sub_mul_conjTranspose {C : Matrix ι ι ℂ} (hC : ‖C‖ ≤ 1) :
    (1 - C * Cᴴ).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef, sub_nonneg]
  refine (CStarAlgebra.mul_star_le_algebraMap_norm_sq C).trans ?_
  rw [Matrix.le_iff, ← map_one (algebraMap ℝ (Matrix ι ι ℂ)), ← map_sub,
    Algebra.algebraMap_eq_smul_one]
  exact PosSemidef.one.smul (by nlinarith [norm_nonneg C])

/-- For a contraction `C`, `I − C†C` is positive semidefinite. -/
theorem posSemidef_one_sub_conjTranspose_mul {C : Matrix ι ι ℂ} (hC : ‖C‖ ≤ 1) :
    (1 - Cᴴ * C).PosSemidef := by
  have h := posSemidef_one_sub_mul_conjTranspose (C := Cᴴ) (by rwa [l2_opNorm_conjTranspose])
  rwa [conjTranspose_conjTranspose] at h

open scoped MatrixOrder in
/-- On a positive semidefinite `P`, `cfc Real.sqrt P` is positive semidefinite, squares to `P`, and
is Mathlib's `CFC.sqrt P` (item `FIDELITY`'s lemmas). With the two lemmas above, this applies to
the square roots in `hal C` for every contraction `C`. -/
theorem sqrt_meaning {P : Matrix ι ι ℂ} (hP : P.PosSemidef) :
    (cfc Real.sqrt P).PosSemidef ∧ cfc Real.sqrt P * cfc Real.sqrt P = P ∧
      cfc Real.sqrt P = CFC.sqrt P :=
  ⟨FIDELITY.posSemidef_sqrt hP, FIDELITY.sqrt_mul_sqrt hP, FIDELITY.sqrt_eq_cfcSqrt hP⟩

/-- `(I − C₀C₀†)^{1/2} = diag(√3/2, 1)`. -/
theorem sqrt_C0_left : cfc Real.sqrt (1 - C0 * C0ᴴ) = diagonal ![halfSqrt3, 1] := by
  rw [one_sub_C0_mul]
  apply FIDELITY.sqrt_eq_of_mul_self
  · apply PosSemidef.diagonal
    intro i
    fin_cases i
    · simpa using halfSqrt3_nonneg
    · simp
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i
    · simp [halfSqrt3_sq]
    · simp

/-- `(I − C₀†C₀)^{1/2} = diag(1, √3/2)`. -/
theorem sqrt_C0_right : cfc Real.sqrt (1 - C0ᴴ * C0) = diagonal ![1, halfSqrt3] := by
  rw [one_sub_C0_conjTranspose_mul]
  apply FIDELITY.sqrt_eq_of_mul_self
  · apply PosSemidef.diagonal
    intro i
    fin_cases i
    · simp
    · simpa using halfSqrt3_nonneg
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i
    · simp
    · simp [halfSqrt3_sq]

/-! ## The dilation is not trivial -/

/-- `I − (cI)(cI) = (1 − c²) I`, as `algebraMap`, for real `c`. -/
lemma one_sub_smul_mul_smul (c : ℝ) :
    (1 : Matrix ι ι ℂ) - (c : ℂ) • (1 : Matrix ι ι ℂ) * ((c : ℂ) • (1 : Matrix ι ι ℂ)) =
      algebraMap ℝ (Matrix ι ι ℂ) (1 - c ^ 2) := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  simp [Matrix.one_apply, sub_smul]
  split_ifs <;> simp [pow_two]

/-- **The dilation of a scalar matrix**: for real `c`,
`Hal(cI) = [[cI, √(1 − c²) I], [√(1 − c²) I, −cI]]`. For `c = 1/2` the off-diagonal blocks are
`(√3/2) I`. -/
theorem hal_smul_one (c : ℝ) :
    hal ((c : ℂ) • (1 : Matrix ι ι ℂ)) =
      fromBlocks ((c : ℂ) • 1) ((Real.sqrt (1 - c ^ 2) : ℂ) • 1)
        ((Real.sqrt (1 - c ^ 2) : ℂ) • 1) (-((c : ℂ) • 1)) := by
  have hstar : ((c : ℂ) • (1 : Matrix ι ι ℂ))ᴴ = (c : ℂ) • 1 := by
    rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hs : cfc Real.sqrt
      ((1 : Matrix ι ι ℂ) - (c : ℂ) • (1 : Matrix ι ι ℂ) * ((c : ℂ) • (1 : Matrix ι ι ℂ))) =
        (Real.sqrt (1 - c ^ 2) : ℂ) • 1 := by
    rw [one_sub_smul_mul_smul, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
    ext i j
    simp
  rw [hal, hstar, hs]

/-- **The dilation of the non-normal `C₀` is unitary** (both products), with the off-diagonal
blocks `diag(√3/2, 1)` and `diag(1, √3/2)`. -/
theorem hal_C0_unitary : hal C0 * (hal C0)ᴴ = 1 ∧ (hal C0)ᴴ * hal C0 = 1 := by
  rw [hal, sqrt_C0_left, sqrt_C0_right, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj, fromBlocks_inj]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [C0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, map_ofNat,
      map_one, conj_halfSqrt3, halfSqrt3_sq] <;> ring

/-- `|0⟩ ⊗ I_b` is an isometry: `(⟨0| ⊗ I_b)(|0⟩ ⊗ I_b) = I_b`. -/
theorem zeroTensorId_conjTranspose_mul_self : (zeroTensorId ι)ᴴ * zeroTensorId ι = 1 := by
  rw [zeroTensorId, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.zero_mul, add_zero]

/-- On qubits, flag `0` on the first wire names the first block. -/
theorem flagSplit_append_zero {k : ℕ} (y : Qubits k) :
    flagSplit (Fin.append (![0] : Qubits 1) y) = Sum.inl y := by
  simp [flagSplit]

/-- On qubits, flag `1` on the first wire names the second block. -/
theorem flagSplit_append_one {k : ℕ} (y : Qubits k) :
    flagSplit (Fin.append (![1] : Qubits 1) y) = Sum.inr y := by
  simp [flagSplit]

/-- Every label of `1 + k` qubits is `0` or `1` on the first wire followed by its last `k`
wires. -/
theorem flagSplit_cases {k : ℕ} (z : Qubits (1 + k)) :
    z = Fin.append ![0] (fun j => z (Fin.natAdd 1 j)) ∨
      z = Fin.append ![1] (fun j => z (Fin.natAdd 1 j)) := by
  rcases Fin.exists_fin_two.mp ⟨z (Fin.castAdd k 0), rfl⟩ with h | h
  · left
    rw [eq_append_iff]
    refine ⟨funext fun i => ?_, rfl⟩
    fin_cases i
    simpa using h
  · right
    rw [eq_append_iff]
    refine ⟨funext fun i => ?_, rfl⟩
    fin_cases i
    simpa using h

/-- `flagSplit` is a bijection `Qubits (1 + k) ≃ Qubits k ⊕ Qubits k`, with inverse
`|0⟩|y⟩ ↤ inl y`, `|1⟩|y⟩ ↤ inr y`: `halOp C` is `hal C` relabeled. -/
def flagSplitEquiv (k : ℕ) : Qubits (1 + k) ≃ Qubits k ⊕ Qubits k where
  toFun := flagSplit
  invFun := Sum.elim (Fin.append ![0]) (Fin.append ![1])
  left_inv z := by
    rcases flagSplit_cases z with h | h
    · rw [h, flagSplit_append_zero, Sum.elim_inl]
    · rw [h, flagSplit_append_one, Sum.elim_inr]
  right_inv := by
    rintro (y | y)
    · exact flagSplit_append_zero y
    · exact flagSplit_append_one y

/-- `flagSplit` is a bijection. -/
theorem flagSplit_bijective (k : ℕ) : Function.Bijective (flagSplit (k := k)) :=
  (flagSplitEquiv k).bijective

/-! ## The conclusions reject wrong matrices -/

/-- The dilation of `0` without its square-root blocks, `[[0, 0], [0, 0]]`, is not unitary: the
conclusion of `Unitarity` is not trivial. -/
theorem unitarity_rejects [Nonempty ι] :
    ¬ ((fromBlocks 0 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) *
      (fromBlocks 0 0 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)ᴴ = 1) := by
  rw [fromBlocks_zero, Matrix.zero_mul]
  exact zero_ne_one

/-- With the two square roots swapped, `[[C₀, (I − C₀†C₀)^{1/2}], [(I − C₀C₀†)^{1/2}, −C₀†]]` is
not unitary: `Unitarity` depends on the arrangement of the blocks in `hal`. -/
theorem swapped_not_unitary :
    fromBlocks C0 (cfc Real.sqrt (1 - C0ᴴ * C0)) (cfc Real.sqrt (1 - C0 * C0ᴴ)) (-C0ᴴ) *
      (fromBlocks C0 (cfc Real.sqrt (1 - C0ᴴ * C0)) (cfc Real.sqrt (1 - C0 * C0ᴴ)) (-C0ᴴ))ᴴ ≠
        1 := by
  rw [sqrt_C0_left, sqrt_C0_right]
  intro h
  have h1 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
  rw [fromBlocks_conjTranspose, fromBlocks_multiply] at h1
  simp [C0, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat, map_one] at h1

/-- With `−C₀` in place of `−C₀†`, `[[C₀, (I − C₀C₀†)^{1/2}], [(I − C₀†C₀)^{1/2}, −C₀]]` is not
unitary: its entry at `(inr 0, inr 0)` in `M M†` is `1 + 1/4`. -/
theorem negC_not_unitary :
    fromBlocks C0 (cfc Real.sqrt (1 - C0 * C0ᴴ)) (cfc Real.sqrt (1 - C0ᴴ * C0)) (-C0) *
      (fromBlocks C0 (cfc Real.sqrt (1 - C0 * C0ᴴ)) (cfc Real.sqrt (1 - C0ᴴ * C0)) (-C0))ᴴ ≠
        1 := by
  rw [sqrt_C0_left, sqrt_C0_right]
  intro h
  have h1 := congrFun (congrFun h (Sum.inr 0)) (Sum.inr 0)
  rw [fromBlocks_conjTranspose, fromBlocks_multiply] at h1
  norm_num [C0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, map_ofNat, map_div₀, map_one] at h1

/-- The identity does not have corner `0`: the conclusion of `Corner` is not trivial. -/
theorem corner_rejects [Nonempty ι] :
    (zeroTensorId ι)ᴴ * (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) * zeroTensorId ι ≠ 0 := by
  rw [Matrix.mul_one, zeroTensorId_conjTranspose_mul_self]
  exact one_ne_zero

/-- With the square root `(I − C₀C₀†)^{1/2}` on both sides, the identity of `Intertwining` fails:
`C₀(I − C₀C₀†)^{1/2} ≠ (I − C₀C₀†)^{1/2}C₀` (entry `(0, 1)`: `1/2` against `√3/4`). -/
theorem intertwining_rejects_left :
    C0 * cfc Real.sqrt (1 - C0 * C0ᴴ) ≠ cfc Real.sqrt (1 - C0 * C0ᴴ) * C0 := by
  rw [sqrt_C0_left]
  intro h
  have h1 := congrFun (congrFun h 0) 1
  have hl : (C0 * diagonal ![halfSqrt3, 1]) 0 1 = 1 / 2 := by
    norm_num [C0]
  have hr : (diagonal ![halfSqrt3, 1] * C0) 0 1 = halfSqrt3 * (1 / 2) := by
    norm_num [C0]
  rw [hl, hr] at h1
  exact halfSqrt3_ne_one (by linear_combination -2 * h1)

/-- With the square root `(I − C₀†C₀)^{1/2}` on both sides, the identity of `Intertwining` fails:
`C₀(I − C₀†C₀)^{1/2} ≠ (I − C₀†C₀)^{1/2}C₀` (entry `(0, 1)`: `√3/4` against `1/2`). -/
theorem intertwining_rejects_right :
    C0 * cfc Real.sqrt (1 - C0ᴴ * C0) ≠ cfc Real.sqrt (1 - C0ᴴ * C0) * C0 := by
  rw [sqrt_C0_right]
  intro h
  have h1 := congrFun (congrFun h 0) 1
  have hl : (C0 * diagonal ![1, halfSqrt3]) 0 1 = 1 / 2 * halfSqrt3 := by
    norm_num [C0]
  have hr : (diagonal ![1, halfSqrt3] * C0) 0 1 = 1 / 2 := by
    norm_num [C0]
  rw [hl, hr] at h1
  exact halfSqrt3_ne_one (by linear_combination 2 * h1)

/-- With the two square roots exchanged, the identity of `Intertwining` fails for `C₁`:
`C₁(I − C₁C₁†)^{1/2} ≠ (I − C₁†C₁)^{1/2}C₁`. Row `1` of the left side is `0`, so the square root
`S = (I − C₁†C₁)^{1/2}` would have `S₁₀ = 0` and, being Hermitian, `S₀₁ = 0`; then the entry
`(1, 0)` of `S S = I − C₁†C₁` would be `0`, but it is `−1/4`. -/
theorem intertwining_exchanged_rejects :
    C1 * cfc Real.sqrt (1 - C1 * C1ᴴ) ≠ cfc Real.sqrt (1 - C1ᴴ * C1) * C1 := by
  intro h
  have hP := posSemidef_one_sub_conjTranspose_mul C1_norm
  have hSS := FIDELITY.sqrt_mul_sqrt hP
  have hSh := FIDELITY.sqrt_conjTranspose hP
  set S := cfc Real.sqrt (1 - C1ᴴ * C1)
  have hL : (C1 * cfc Real.sqrt (1 - C1 * C1ᴴ)) 1 0 = 0 := by
    simp [C1, Matrix.mul_apply]
  have hR : (S * C1) 1 0 = S 1 0 * (1 / 2) := by
    simp [C1, Matrix.mul_apply]
  have h10 : S 1 0 = 0 := by
    have h1 := congrFun (congrFun h 1) 0
    rw [hL, hR] at h1
    linear_combination -2 * h1
  have h01 : S 0 1 = 0 := by
    have h2 := congrFun (congrFun hSh 0) 1
    rw [conjTranspose_apply, h10, star_zero] at h2
    exact h2.symm
  have hl3 : (S * S) 1 0 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
  have hr3 : (1 - C1ᴴ * C1) 1 0 = -(1 / 4) := by
    norm_num [C1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply, map_ofNat, map_div₀, map_one]
  have h3 := congrFun (congrFun hSS 1) 0
  rw [hl3, hr3] at h3
  norm_num at h3

/-- Both equations of `Intertwining` hold for `C₀` and its decomposition `I · diag(σ₀) · R₀†`,
with the printed middle term `LΣ(I − Σ²)^{1/2}R†`. -/
theorem intertwining_C0 :
    let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun j => (σ0 j : ℂ)
    C0 * cfc Real.sqrt (1 - C0ᴴ * C0) = 1 * D * cfc Real.sqrt (1 - D ^ 2) * R0ᴴ ∧
      1 * D * cfc Real.sqrt (1 - D ^ 2) * R0ᴴ = cfc Real.sqrt (1 - C0 * C0ᴴ) * C0 := by
  intro D
  have hD : 1 - D ^ 2 = diagonal ![3 / 4, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, σ0, pow_two]
  have hs : cfc Real.sqrt (1 - D ^ 2) = diagonal ![halfSqrt3, 1] := by
    rw [hD, ← one_sub_C0_mul, sqrt_C0_left]
  rw [hs, sqrt_C0_left, sqrt_C0_right]
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [C0, D, R0, σ0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, mul_comm]

/-- The identity on `1 + k` qubits is not a block encoding of `0`: the conclusions of
`QubitBlockEncoding` and `ScaledBlockEncoding` are not trivial. -/
theorem blockEncoding_rejects (k : ℕ) :
    ¬ BLOCKENC.IsBlockEncoding 1 1 0 (0 : Op k) (1 : Op (1 + k)) := by
  rintro ⟨-, -, -, h⟩
  rw [BLOCKENC.block_one, Complex.ofReal_one, one_smul, zero_sub, norm_neg] at h
  exact one_ne_zero (norm_le_zero_iff.1 h)

/-- `√I = I`. -/
lemma cfc_sqrt_one : cfc Real.sqrt (1 : Matrix ι ι ℂ) = 1 := by
  have h := cfc_algebraMap (A := Matrix ι ι ℂ) (1 : ℝ) Real.sqrt
  rwa [map_one, Real.sqrt_one, map_one] at h

/-- The identity does not act on `|0⟩|0^k⟩` as `FlagZeroAction` requires for `C = 0` (which is
`|0⟩|0^k⟩ ↦ |1⟩|0^k⟩`): its conclusion is not trivial. -/
theorem flagZeroAction_rejects (k : ℕ) :
    act (1 : Op (1 + k)) (tensor (ket ![0]) (ket (0 : Qubits k))) ≠
      tensor (ket ![0]) (act (0 : Op k) (ket 0)) +
        tensor (ket ![1]) (act (cfc Real.sqrt (1 - (0 : Op k)ᴴ * 0)) (ket 0)) := by
  rw [conjTranspose_zero, Matrix.zero_mul, sub_zero, cfc_sqrt_one, act_one, act_zero, act_one]
  intro h
  have h1 := congrArg (fun φ : State (1 + k) => φ (Fin.append ![0] 0)) h
  have hne : Fin.append (![0] : Qubits 1) (0 : Qubits k) ≠ Fin.append ![1] 0 := by
    intro he
    have := congrFun he (Fin.castAdd k 0)
    simp at this
  simp [tensor_ket, ket_apply, tensor_apply, hne] at h1

/-- `X ⊗ I` is not the identity: the conclusion of `Padding` is not trivial. -/
theorem padding_rejects (k : ℕ) :
    reindex (Fin.appendEquiv 1 k) (Fin.appendEquiv 1 k) (op1 pauliXMat ⊗ₖ (1 : Op k)) ≠ 1 := by
  intro h
  have h1 := congrFun (congrFun h (Fin.append ![0] 0)) (Fin.append ![0] 0)
  simp [reindex_apply, kroneckerMap_apply, Fin.appendEquiv_symm_apply, op1, pauliXMat] at h1

end

end QAlgLib.HALMOSDIL
