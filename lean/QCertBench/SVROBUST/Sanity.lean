import QCertBench.SVROBUST.Statement
import QCertBench.QSVT.Main
import QCertBench.QSPREAL.Sanity
import QCertBench.QSPCHAR.Sanity

/-!
# SVROBUST: sanity checks

This file is not part of the frozen statement. It checks that `QCertBench.SVROBUST.Statement` says what
the source says and is not vacuous. Nothing here uses the proof of the statement.

1. **The hypotheses can hold, on every space and for every `n`.** Every `n` has a `P` meeting the
   requirements of Corollary 8 (`requirements_exist`: `T_n` for `n ≥ 1`, the constant `1` for `n = 0`);
   every operator has a decomposition with `Π = Π̃ = I` (`svd_exists`); so all hypotheses hold at once
   with `A = I`, `Ã = 0` (`hyps_hold`).
2. **`A = Ã`: the bound is `0`** (`bound_self`), and the claim there is item `QSVT`'s `WellDefined`,
   already proved (`claim_self`).
3. **`n = 1`, `P(x) = x`.** `x` meets the requirements (`requirements_X`), and `P^{(SV)}(A) = A` for every
   decomposition (`svOdd_X`). The claim then reads `‖A − Ã‖ ≤ 4√‖A − Ã‖`: the exact difference against
   the bound, which holds for contractions (`exact_le_bound`) and is far from tight for small
   `‖A − Ã‖`.
4. **Explicit `1 × 1` cases** on `E = ℂ`, `Π = Π̃ = I`, where `a ≥ 0` has the decomposition `ς₀ = a`,
   `ψ₀ = ψ̃₀ = 1` (`isSVD_scalar`), and `f^{(SV)}(a) = f(a)` (`svOdd_scalar`, `svEven_scalar`):
   * `n = 1`, `P = x`, `A = 1`, `Ã = 1/2`: the left side is `1/2`, the bound `4√(1/2) = 2√2`
     (`one_by_one_odd`);
   * `n = 2`, `P = T₂ = 2x² − 1`, `A = 1`, `Ã = 0`: the left side is `‖T₂(1) − T₂(0)‖ = 2`, the bound
     `8` (`one_by_one_even`).
-/

namespace QCertBench.SVROBUST.Sanity

open scoped InnerProductSpace
open Polynomial QCertBench.QSVT QCertBench.QSPREAL

noncomputable section

set_option linter.unusedSectionVars false

/-! ### 1. The hypotheses can hold -/

/-- Every `n` has a polynomial meeting the requirements of Corollary 8: `T_n` for `n ≥ 1`, `1` for
`n = 0`. -/
theorem requirements_exist (n : ℕ) : ∃ P : ℂ[X], Requirements n P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨C 1, requirements_zero (by simp)⟩
  · exact ⟨chebC n, requirements_cheb n hn⟩

/-- A `P` meeting the requirements for odd `n` is an odd function. -/
theorem polyFun_neg_of_odd {n : ℕ} {P : ℂ[X]} (hP : Requirements n P) (hn : Odd n) (x : ℝ) :
    polyFun P (-x) = -polyFun P x := by
  rcases hP.2.1.2 with ⟨he, _⟩ | ⟨_, ho⟩
  · exact absurd (Int.even_coe_nat n |>.mp he) (Nat.not_even_iff_odd.mpr hn)
  · simp only [polyFun, Complex.ofReal_neg]
    exact ho.eval_neg _

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Every operator has a singular value decomposition between `img I` and `img I`. -/
theorem svd_exists (A : E →L[ℂ] E) :
    ∃ (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E), IsSVD 1 1 A d dt ς ψ ψt :=
  exists_svd 1 1 A (IsStarProjection.one _) (IsStarProjection.one _) (mul_one A) (one_mul A)

variable (E) in
/-- **All hypotheses of `Lemma22` hold at once,** on every space and for every `n`: `P` as in
`requirements_exist`, `Π = Π̃ = I`, `A = I`, `Ã = 0`, with decompositions of both. -/
theorem hyps_hold (n : ℕ) :
    ∃ P : ℂ[X], Requirements n P ∧ IsStarProjection (1 : E →L[ℂ] E) ∧
      ‖(1 : E →L[ℂ] E)‖ ≤ 1 ∧ ‖(0 : E →L[ℂ] E)‖ ≤ 1 ∧
      (∃ (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E), IsSVD 1 1 (1 : E →L[ℂ] E) d dt ς ψ ψt) ∧
      ∃ (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E), IsSVD 1 1 (0 : E →L[ℂ] E) d dt ς ψ ψt := by
  obtain ⟨P, hP⟩ := requirements_exist n
  exact ⟨P, hP, IsStarProjection.one _, ContinuousLinearMap.norm_id_le, by simp, svd_exists 1,
    svd_exists 0⟩

/-! ### 2. `A = Ã` -/

/-- At `A = Ã` the bound is `0`. -/
theorem bound_self (n : ℕ) (A : E →L[ℂ] E) : 4 * (n : ℝ) * √‖A - A‖ = 0 := by
  simp

/-- **At `A = Ã` the claim is `QSVT`'s `WellDefined`,** which item `QSVT` proved: two decompositions of
the same `A` give the same `P^{(SV)}(A)`, so the left side is `0` too. -/
theorem claim_self {n : ℕ} {P : ℂ[X]} (hP : Requirements n P) {Pi Pit A : E →L[ℂ] E}
    (hPi : IsStarProjection Pi)
    {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E} (h : IsSVD Pi Pit A d dt ς ψ ψt)
    {d' dt' : ℕ} {ς' : ℕ → ℝ} {ψ' ψt' : ℕ → E} (h' : IsSVD Pi Pit A d' dt' ς' ψ' ψt') :
    (Odd n → ‖svOdd (polyFun P) d dt ς ψ ψt - svOdd (polyFun P) d' dt' ς' ψ' ψt'‖ ≤
      4 * (n : ℝ) * √‖A - A‖) ∧
    (Even n → ‖svEven (polyFun P) d ς ψ - svEven (polyFun P) d' ς' ψ'‖ ≤
      4 * (n : ℝ) * √‖A - A‖) := by
  refine ⟨fun hn => ?_, fun _ => ?_⟩
  · rw [svOdd_eq hPi h h' (polyFun_neg_of_odd hP hn), sub_self, norm_zero, bound_self]
  · rw [svEven_eq hPi h h' _, sub_self, norm_zero, bound_self]

/-! ### 3. `n = 1`, `P(x) = x` -/

/-- `x` meets the requirements of Corollary 8 with `n = 1`. -/
theorem requirements_X : Requirements 1 (X : ℂ[X]) := by
  have h : chebC 1 = X := by simp [chebC]
  exact h ▸ requirements_cheb 1 le_rfl

/-- For `P(x) = x`, `P^{(SV)}(A) = A`, for every decomposition. -/
theorem svOdd_X {Pi Pit A : E →L[ℂ] E} {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E}
    (h : IsSVD Pi Pit A d dt ς ψ ψt) : svOdd (polyFun X) d dt ς ψ ψt = A := by
  rw [h.A_eq]
  simp [svOdd, polyFun]

/-- **The exact difference against the bound at `n = 1`, `P = x`:** for contractions,
`‖A − Ã‖ ≤ 4 · 1 · √‖A − Ã‖`. -/
theorem exact_le_bound {A At : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (hAt : ‖At‖ ≤ 1) :
    ‖A - At‖ ≤ 4 * ((1 : ℕ) : ℝ) * √‖A - At‖ := by
  set x := ‖A - At‖ with hx
  have h0 : 0 ≤ x := norm_nonneg _
  have h2 : x ≤ 4 := (norm_sub_le A At).trans (by linarith)
  have hs : √x ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hss : √x * √x = x := Real.mul_self_sqrt h0
  have hnn : 0 ≤ √x := Real.sqrt_nonneg x
  push_cast
  nlinarith

end Space

/-! ### 4. Explicit `1 × 1` cases -/

section Scalar

/-- `|1⟩⟨1| = I` on `ℂ`. -/
theorem rankOne_one : InnerProductSpace.rankOne ℂ (1 : ℂ) (1 : ℂ) = (1 : ℂ →L[ℂ] ℂ) := by
  ext
  simp

/-- The values `ς₀ = a`, `ς_i = 0` for `i ≥ 1`. -/
def scal (a : ℝ) : ℕ → ℝ := fun i => if i = 0 then a else 0

/-- The operator `a·I` on `ℂ`. -/
def sc (a : ℝ) : ℂ →L[ℂ] ℂ := (a : ℂ) • (1 : ℂ →L[ℂ] ℂ)

theorem sc_sub (a b : ℝ) : sc a - sc b = sc (a - b) := by
  ext
  simp [sc]

theorem norm_sc (a : ℝ) : ‖sc a‖ = |a| := by
  rw [sc, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- On `E = ℂ` with `Π = Π̃ = I`, the operator `a·I` with `a ≥ 0` has the decomposition `d = d̃ = 1`,
`ς₀ = a`, `ψ₀ = ψ̃₀ = 1`. -/
theorem isSVD_scalar {a : ℝ} (ha : 0 ≤ a) :
    IsSVD (1 : ℂ →L[ℂ] ℂ) 1 (sc a) 1 1 (scal a) (fun _ => 1) (fun _ => 1) := by
  have horth : Orthonormal ℂ (fun _ : Fin 1 => (1 : ℂ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp
  have hspan : Submodule.span ℂ (Set.range fun _ : Fin 1 => (1 : ℂ)) =
      LinearMap.range ((1 : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ) := by
    rw [LinearMap.range_eq_top.mpr fun x => ⟨x, rfl⟩, Set.range_const, eq_top_iff]
    intro x _
    exact Submodule.mem_span_singleton.mpr ⟨x, by simp⟩
  refine ⟨horth, hspan, horth, hspan, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [scal]
    split_ifs <;> simp [ha]
  · intro i j hij
    simp only [scal]
    split_ifs with hj hi hi
    · exact le_rfl
    · omega
    · exact ha
    · exact le_rfl
  · intro i hi
    have : i ≠ 0 := by simp at hi; omega
    simp [scal, this]
  · simp only [min_self, Finset.sum_range_one, rankOne_one, sc, scal, ↓reduceIte]

/-- `f^{(SV)}(a·I) = f(a)·I` in the odd form. -/
theorem svOdd_scalar (f : ℝ → ℂ) (a : ℝ) :
    svOdd f 1 1 (scal a) (fun _ => (1 : ℂ)) (fun _ => 1) = f a • (1 : ℂ →L[ℂ] ℂ) := by
  simp only [svOdd, min_self, Finset.sum_range_one, rankOne_one, scal, ↓reduceIte]

/-- `f^{(SV)}(a·I) = f(a)·I` in the even form. -/
theorem svEven_scalar (f : ℝ → ℂ) (a : ℝ) :
    svEven f 1 (scal a) (fun _ => (1 : ℂ)) = f a • (1 : ℂ →L[ℂ] ℂ) := by
  simp only [svEven, Finset.sum_range_one, rankOne_one, scal, ↓reduceIte]

/-- **`1 × 1`, odd:** `n = 1`, `P = x`, `A = 1`, `Ã = 1/2`. The hypotheses hold; the left side of
Lemma 22 is `1/2` and the bound is `4√(1/2)`. -/
theorem one_by_one_odd :
    Requirements 1 (X : ℂ[X]) ∧ ‖sc 1‖ ≤ 1 ∧ ‖sc (1 / 2)‖ ≤ 1 ∧
      IsSVD (1 : ℂ →L[ℂ] ℂ) 1 (sc 1) 1 1 (scal 1) (fun _ => 1) (fun _ => 1) ∧
      IsSVD (1 : ℂ →L[ℂ] ℂ) 1 (sc (1 / 2)) 1 1 (scal (1 / 2)) (fun _ => 1) (fun _ => 1) ∧
      ‖svOdd (polyFun X) 1 1 (scal 1) (fun _ => (1 : ℂ)) (fun _ => 1) -
          svOdd (polyFun X) 1 1 (scal (1 / 2)) (fun _ => (1 : ℂ)) (fun _ => 1)‖ = 1 / 2 ∧
      4 * ((1 : ℕ) : ℝ) * √‖sc 1 - sc (1 / 2)‖ = 4 * √(1 / 2) := by
  refine ⟨requirements_X, ?_, ?_, isSVD_scalar (by norm_num), isSVD_scalar (by norm_num), ?_, ?_⟩
  · rw [norm_sc]; norm_num
  · rw [norm_sc]; norm_num
  · rw [svOdd_scalar, svOdd_scalar, ← sub_smul, norm_smul, norm_one, mul_one]
    simp only [polyFun, eval_X]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · rw [sc_sub, norm_sc]
    norm_num

/-- `T₂ = 2x² − 1` as `polyFun`. -/
theorem polyFun_cheb_two (x : ℝ) : polyFun (chebC 2) x = ((2 * x ^ 2 - 1 : ℝ) : ℂ) := by
  simp [polyFun, chebC, Polynomial.Chebyshev.T_two]

/-- **`1 × 1`, even:** `n = 2`, `P = T₂`, `A = 1`, `Ã = 0`. The hypotheses hold; the left side of
Lemma 22 is `‖T₂(1) − T₂(0)‖ = 2` and the bound is `8`. -/
theorem one_by_one_even :
    Requirements 2 (chebC 2) ∧ ‖sc 1‖ ≤ 1 ∧ ‖sc 0‖ ≤ 1 ∧
      IsSVD (1 : ℂ →L[ℂ] ℂ) 1 (sc 1) 1 1 (scal 1) (fun _ => 1) (fun _ => 1) ∧
      IsSVD (1 : ℂ →L[ℂ] ℂ) 1 (sc 0) 1 1 (scal 0) (fun _ => 1) (fun _ => 1) ∧
      ‖svEven (polyFun (chebC 2)) 1 (scal 1) (fun _ => (1 : ℂ)) -
          svEven (polyFun (chebC 2)) 1 (scal 0) (fun _ => (1 : ℂ))‖ = 2 ∧
      4 * ((2 : ℕ) : ℝ) * √‖sc 1 - sc 0‖ = 8 := by
  refine ⟨requirements_cheb 2 (by norm_num), ?_, ?_, isSVD_scalar (by norm_num),
    isSVD_scalar le_rfl, ?_, ?_⟩
  · rw [norm_sc]; norm_num
  · rw [norm_sc]; norm_num
  · rw [svEven_scalar, svEven_scalar, ← sub_smul, norm_smul, norm_one, mul_one, polyFun_cheb_two,
      polyFun_cheb_two, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  · rw [sc_sub, norm_sc]
    norm_num

end Scalar

end

end QCertBench.SVROBUST.Sanity
