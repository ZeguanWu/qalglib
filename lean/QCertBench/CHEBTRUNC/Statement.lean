import QCertBench.CHEBTRUNC.Defs

/-!
# CHEBTRUNC — statement (frozen)

ATAP (author's 2010 sample draft, `Defs.lean`), Chapter 8, pp. 42–43.

**Theorem 8.1** (Chebyshev coefficients of analytic functions). "Let a function `f` analytic in
`[-1, 1]` be analytically continuable to the open `ρ`-ellipse `E_ρ`, where it satisfies
`|f(z)| ≤ M` for some `M`. Then its Chebyshev coefficients satisfy `|a_k| ≤ 2Mρ^{-k}`, with
`|a_0| ≤ M` in the case `k = 0`."

**Theorem 8.2** (Convergence for analytic functions). "If `f` has the properties of Theorem 8.1,
then for each `n ≥ 0` its Chebyshev truncations satisfy `‖f - f_n‖ ≤ 2Mρ^{-n}/(ρ - 1)` and its
Chebyshev interpolants satisfy `‖f - p_n‖ ≤ 4Mρ^{-n}/(ρ - 1)`."

Reading choices (see `items/CHEBTRUNC/ITEM.md`):
* `f` is given by its continuation, a function `ℂ → ℂ` differentiable on the open `E_ρ` and
  bounded by `M` there; the coefficients, truncations and interpolants are those of its restriction
  to `[-1, 1]` (complex values allowed), and `ρ > 1`.
* `‖·‖` is the supremum norm on `[-1, 1]`, stated pointwise.
* The interpolant bound is claimed for `n ≥ 1`, for every polynomial of degree at most `n` that
  matches `f` at the `n + 1` Chebyshev points. For `n = 0` the grid `cos(jπ/n)` is undefined and the
  proof (through Theorem 4.2, stated for `n ≥ 1`) does not apply (issue CHEBTRUNC-1).
-/

namespace QCertBench.CHEBTRUNC

/-- ATAP Theorem 8.1 (p. 42). -/
def Theorem81 : Prop :=
  ∀ (ρ M : ℝ) (f : ℂ → ℂ), 1 < ρ → DifferentiableOn ℂ f (bernsteinEllipse ρ) →
    (∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) →
    ‖chebCoeff (fun x : ℝ => f x) 0‖ ≤ M ∧
      ∀ k : ℕ, 1 ≤ k → ‖chebCoeff (fun x : ℝ => f x) k‖ ≤ 2 * M * ρ ^ (-(k : ℤ))

/-- ATAP Theorem 8.2 (p. 43); interpolants for `n ≥ 1` (CHEBTRUNC-1). -/
def Theorem82 : Prop :=
  ∀ (ρ M : ℝ) (f : ℂ → ℂ), 1 < ρ → DifferentiableOn ℂ f (bernsteinEllipse ρ) →
    (∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) →
    (∀ n : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        ‖f x - chebTrunc (fun x : ℝ => f x) n x‖ ≤ 2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1)) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ p : Polynomial ℂ, IsChebInterp (fun x : ℝ => f x) n p →
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖f x - p.eval (x : ℂ)‖ ≤ 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1)

/-- The item's statement: ATAP Theorems 8.1 and 8.2. -/
def Statement : Prop := Theorem81 ∧ Theorem82

end QCertBench.CHEBTRUNC
