import QCertBench.QUERYPOLY.Model

/-!
# SYMMPOLY: symmetrization, Hamming weight, binomial polynomials (definitions)

Item `SYMMPOLY` (`items/SYMMPOLY/ITEM.md`), library block `symmpoly` (family `POLYMETHOD`). This file
only defines; it states and proves nothing. `QCertBench.SYMMPOLY.Statement` states the item's claims.
Later items (the block `polymethod`) build on these definitions, so every definition below is part of
the frozen statement.

## Source

R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum lower bounds by polynomials*,
arXiv:quant-ph/9802049v3 (library source `BBCMW01`), §3.1, p. 3, checked against the rendered page on
2026-11-10:

* "Let `p : ℝ^N → ℝ` be a polynomial. If `π` is some permutation and `X = (x₀, …, x_{N−1})`, then
  `π(X) = (x_{π(0)}, …, x_{π(N−1)})`. Let `S_N` be the set of all `N!` permutations. The
  *symmetrization* `p^{sym}` of `p` averages over all permutations of the input, and is defined as:
  `p^{sym}(X) = (∑_{π ∈ S_N} p(π(X)))/N!`."
* "The Hamming weight (number of 1s) of `X` is denoted by `|X|`."
* In the proof of Lemma 3.2: "Let `V_j` denote the sum of all `(N choose j)` products of `j` different
  variables, so `V₁ = x₀ + … + x_{N−1}`, `V₂ = x₀x₁ + x₀x₂ + … + x_{N−1}x_{N−2}`, etc." and "`V_j`
  assumes value `(|X| choose j) = |X|(|X| − 1)(|X| − 2)…(|X| − j + 1)/j!` on `X`".

## Model (each point is a reading choice listed in `ITEM.md`)

* **Polynomials** are item `QUERYPOLY`'s: Mathlib's `MvPolynomial (Fin N) ℝ` in the variables
  `x₀, …, x_{N−1}`, with degree `MvPolynomial.totalDegree` and `QUERYPOLY.IsMultilinear`.
* **Inputs** `X ∈ {0, 1}^N` are `x : Fin N → Fin 2`, evaluated through item `QUERYPOLY`'s `cube ℝ x`.
* **`p^{sym}`** (`sym`) is the polynomial `(1/N!) ∑_{π ∈ S_N} rename π p`. Since
  `eval X (rename π p) = eval (X ∘ π) p = p(π(X))`, its value at every `X ∈ ℝ^N` is the printed
  average (the claim `SymValue`).
* **`|X|`** (`weight`) is the number of `i` with `x_i = 1`.
* **`V_j`** is Mathlib's elementary symmetric polynomial `MvPolynomial.esymm (Fin N) ℝ j`, the sum of
  the products of the variables over the `j`-element subsets of `Fin N`.
* **`chooseP j`** is the printed single-variate polynomial `k(k − 1)…(k − j + 1)/j!`.
-/

namespace QCertBench.SYMMPOLY

open MvPolynomial

noncomputable section

/-- **`BBCMW01` §3.1, p. 3**: the Hamming weight `|X|`, the number of positions `i` with `x_i = 1`. -/
def weight {N : ℕ} (x : Fin N → Fin 2) : ℕ :=
  (Finset.univ.filter fun i => x i = 1).card

/-- **`BBCMW01` §3.1, p. 3**: the symmetrization `p^{sym} = (∑_{π ∈ S_N} p ∘ π)/N!`, as a polynomial:
`(1/N!) ∑_π rename π p`, where `rename π p` is `p` with `x_i` replaced by `x_{π(i)}`, so that its value
at `X` is `p(π(X))`. -/
def sym {N : ℕ} (p : MvPolynomial (Fin N) ℝ) : MvPolynomial (Fin N) ℝ :=
  ((N.factorial : ℝ)⁻¹) • ∑ π : Equiv.Perm (Fin N), rename π p

/-- **`BBCMW01` p. 3, proof of Lemma 3.2**: the single-variate polynomial
`k(k − 1)(k − 2)…(k − j + 1)/j!`, which gives `(k choose j)` at every natural number `k`. -/
def chooseP (j : ℕ) : Polynomial ℝ :=
  Polynomial.C ((j.factorial : ℝ)⁻¹) * ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ))

end

end QCertBench.SYMMPOLY
