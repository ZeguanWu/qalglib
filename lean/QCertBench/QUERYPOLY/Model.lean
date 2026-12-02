import QCertBench.ADVPOS.Model

/-!
# QUERYPOLY: multilinear polynomials, Boolean points, observation probabilities (definitions)

Item `QUERYPOLY` (`items/QUERYPOLY/ITEM.md`), library block `querypoly`, the target of family
`QUERY`. This file only defines; it states and proves nothing. `QCertBench.QUERYPOLY.Statement`
states the item's claims. Later items (the block `polymethod`) build on these definitions, so every
definition below is part of the frozen statement.

## Source

R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum lower bounds by polynomials*,
arXiv:quant-ph/9802049v3 (library source `BBCMW01`), checked against rendered PDF pages on
2026-11-07:

* §3.1, p. 3: "We can represent Boolean functions using `N`-variate polynomials `p : ℝ^N → ℝ`. Since
  `x^k = x` whenever `x ∈ {0, 1}`, we can restrict attention to *multilinear* `p`." The example
  `x₀x₁…x_{N-1}` "is a multilinear polynomial of degree `N`".
* §3.2, p. 4: a quantum network with `T` queries is the sequence `U₀, O₁, U₁, O₂, …, U_{T-1}, O_T, U_T`,
  "where the `U_i` are arbitrary unitary transformations"; it acts on `m` qubits, with basis states
  `|k⟩`, `k ∈ K = {0, …, 2^m - 1}`; "When `|φ⟩` is measured in the above basis, the probability of
  observing `|k⟩` is `|α_k|²`"; the initial state may be assumed to be `|0⟩`. The query `O_j` "maps
  basis state `|i, b, z⟩` to `|i, b ⊕ x_i, z⟩`", `i` of `⌈log N⌉` bits, `b` one bit, `z` the other
  `m - ⌈log N⌉ - 1` bits, and "the `O_j` are all equal".
* §4.1, pp. 4–5: Lemmas 4.1 and 4.2 with their proofs, and the remark between them: "Note that we
  have not used the assumption that the `U_j` are unitary, but only their linearity."

## Model (each point is a reading choice listed in `ITEM.md`)

* **Networks** are the accepted lower-bound model of item `ADVPOS`: `ADVPOS.Algorithm` holds the
  start label, `U₀` and the list `U₁, …, U_T` of arbitrary unitaries, on any finite set `W` of basis
  labels, and `Algorithm.queries` is `T`, counted from the same list that gives
  `Algorithm.finalState`. The query is `ADVPOS.bitQuery Z x : |i, b, z⟩ ↦ |i, b ⊕ x_i, z⟩` on the
  labels `P × Fin 2 × Z`, the same operator before every query. The positions `P` are any finite
  type (the source's `P = Fin N`), and `Z` is any finite type (the source's `m - ⌈log N⌉ - 1` bits).
* **Black boxes** are `x : P → Fin 2`, the source's `X ∈ {0, 1}^N`. `cube R x` is the point of `R^P`
  at which a polynomial is evaluated: `x_i` read as `0` or `1` in `R`.
* **Polynomials** are Mathlib's `MvPolynomial P R` in the variables `x_i`, `i ∈ P`, with complex
  (`R = ℂ`, Lemma 4.1) or real (`R = ℝ`, Lemma 4.2) coefficients, as formal polynomials. Their
  *degree* is `MvPolynomial.totalDegree`. *Multilinear* (`IsMultilinear`) means that no variable
  occurs in a monomial with an exponent above `1`, the source's "replacing all `x_i^k` by `x_i`".
* **Observation.** `probIn ψ B = ∑_{k ∈ B} |ψ_k|²` is the source's probability that observing `ψ`
  in the basis of labels yields a state from `B`. `Sanity.lean` shows that it is the Born
  probability `outcomeProb` of items `HELSTROM` and `ADVPOS` for the measurement of the labels.
* **Linear networks** (`linearFinal`) are the same sequence with arbitrary matrices `M₀, …, M_T` in
  place of the unitaries and any start vector, for the source's remark that the proof of Lemma 4.1
  uses only linearity.
-/

namespace QCertBench.QUERYPOLY

open MvPolynomial
open scoped Matrix

noncomputable section

/-- **`BBCMW01` §3.1, p. 3**: a *multilinear* polynomial. Every monomial of `p` has every exponent at
most `1`, so no `x_i^k` with `k ≥ 2` occurs. -/
def IsMultilinear {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) : Prop :=
  ∀ m ∈ p.support, ∀ i, m i ≤ 1

/-- The point `X ∈ {0, 1}^N` of the black box `x`, in `R^P`: the coordinate `i` is `x_i`, read as the
number `0` or `1` of `R`. A polynomial `p` takes the value `eval (cube R x) p` on the black box `x`. -/
def cube {P : Type*} (R : Type*) [Semiring R] (x : P → Fin 2) : P → R :=
  fun i => ((x i : ℕ) : R)

/-- **`BBCMW01` §3.2, p. 4**: the probability that observing the state `ψ` in the basis of labels
yields a state from `B`, `∑_{k ∈ B} |α_k|²` ("the probability of observing `|k⟩` is `|α_k|²`"). -/
def probIn {W : Type*} (ψ : EuclideanSpace ℂ W) (B : Finset W) : ℝ :=
  ∑ k ∈ B, ‖ψ k‖ ^ 2

/-- **`BBCMW01` §4.1, p. 5, the remark after Lemma 4.1**: the final vector
`M_T O M_{T-1} ⋯ O M₀ ψ₀` of the network sequence with arbitrary matrices `M₀, M₁, …, M_T` in place
of the unitaries, the query matrix `O` before each of `M₁, …, M_T`, and any start vector `ψ₀`. The
list `Ms` is `M₁, …, M_T`, so its length is the number of queries. -/
def linearFinal {W : Type*} [Fintype W] (ψ₀ : W → ℂ) (M₀ : Matrix W W ℂ)
    (Ms : List (Matrix W W ℂ)) (O : Matrix W W ℂ) : W → ℂ :=
  Ms.foldl (fun ψ M => M *ᵥ (O *ᵥ ψ)) (M₀ *ᵥ ψ₀)

end

end QCertBench.QUERYPOLY
