import QCertBench.QUERYPOLY.Model

/-!
# QUERYPOLY: amplitudes after `T` queries are polynomials of degree at most `T` (statement)

Item `QUERYPOLY` (`items/QUERYPOLY/ITEM.md`), library block `querypoly`, the target of family
`QUERY`: R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum lower bounds by
polynomials*, arXiv:quant-ph/9802049v3 (`BBCMW01`), §3.2 (the model) and §4.1, Lemmas 4.1 and 4.2
with their proofs. The model is item `ADVPOS`'s `Algorithm` and `bitQuery`; the new definitions are
in `QCertBench.QUERYPOLY.Model`, whose header records the model and quotes the source. This file
states; it proves nothing. `QCertBench.QUERYPOLY.Main` proves `statement : Statement`.

## What is stated

* `QueryStep`: the step of the proof of Lemma 4.1, "if the amplitude of `|i, 0, z⟩` … is `α` and the
  amplitude of `|i, 1, z⟩` is `β`, then the amplitude of `|i, 0, z⟩` after the query becomes
  `(1 - x_i)α + x_iβ` and the amplitude of `|i, 1, z⟩` becomes `x_iα + (1 - x_i)β`".
* `StatesBeforeQueries`: the induction of that proof. The amplitudes of the state `|φ_t⟩` after `t`
  queries and the unitary that follows them are multilinear polynomials of degree at most `t`.
* `Lemma41`: Lemma 4.1.
* `Lemma41Linear`: the remark after the proof of Lemma 4.1, that the proof uses only the linearity
  of the `U_j`: Lemma 4.1 for arbitrary matrices in place of the unitaries and any start vector.
* `Lemma42`: Lemma 4.2.

## Quantifier order

The positions `P` and the rest `Z` of the workspace, then the network (and, in Lemma 4.2, the set `B`
of basis states), then the polynomials, then every black box `x`. The polynomials are chosen before
`x`, as in the source's "there exist … polynomials … such that the final state of the network is the
superposition `∑_k p_k(X)|k⟩` for any black-box `X`".

Not stated (reading choices in `ITEM.md`): the use of Lemma 4.2 after its proof (the acceptance
probability, `2T ≥ deg(f)`) and Theorems 4.3 onward, which are block `polymethod`'s.
-/

namespace QCertBench.QUERYPOLY

open MvPolynomial QCertBench.ADVPOS

/-- **`BBCMW01` §4.1, the step of the proof of Lemma 4.1** (p. 4): "A query maps basis state
`|i, b, z⟩` to `|i, b ⊕ x_i, z⟩`. Hence if the amplitude of `|i, 0, z⟩` in `|φ₀⟩` is `α` and the
amplitude of `|i, 1, z⟩` is `β`, then the amplitude of `|i, 0, z⟩` *after* the query becomes
`(1 - x_i)α + x_iβ` and the amplitude of `|i, 1, z⟩` becomes `x_iα + (1 - x_i)β`", for any state `ψ`. -/
def QueryStep : Prop :=
  ∀ (P Z : Type) [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (x : P → Fin 2) (ψ : EuclideanSpace ℂ (P × Fin 2 × Z)) (i : P) (z : Z),
    opAct (bitQuery Z x) ψ (i, 0, z) = (1 - cube ℂ x i) * ψ (i, 0, z) + cube ℂ x i * ψ (i, 1, z) ∧
    opAct (bitQuery Z x) ψ (i, 1, z) = cube ℂ x i * ψ (i, 0, z) + (1 - cube ℂ x i) * ψ (i, 1, z)

/-- **`BBCMW01` §4.1, the induction of the proof of Lemma 4.1** (pp. 4–5): "Let `|φ_i⟩` be the state
of the network (using some black-box `X`) just before the `i`th query. … The amplitudes in `|φ₀⟩`
depend on the initial state and on `U₀` but not on `X`, so they are polynomials of `X` of degree
`0`. … the amplitudes in `|φ₁⟩` are polynomials of degree at most `1`. Continuing in this manner …".
`A.stateAfter O t` is `U_t O ⋯ O U₀|0⟩`, the state just before query `t + 1` (for `t ≥ T`, the final
state). Its amplitudes are multilinear polynomials of degree at most `t`, chosen before the black
box. -/
def StatesBeforeQueries : Prop :=
  ∀ (P Z : Type) [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (A : Algorithm (P × Fin 2 × Z)) (t : ℕ),
    ∃ p : P × Fin 2 × Z → MvPolynomial P ℂ,
      (∀ k, IsMultilinear (p k) ∧ (p k).totalDegree ≤ t) ∧
      ∀ (x : P → Fin 2) (k : P × Fin 2 × Z),
        A.stateAfter (bitQuery Z x) t k = eval (cube ℂ x) (p k)

/-- **`BBCMW01` Lemma 4.1** (§4.1, p. 4): "Let `𝒩` be a quantum network that makes `T` queries to a
black-box `X`. Then there exist complex-valued `N`-variate multilinear polynomials
`p₀, …, p_{2^m-1}`, each of degree at most `T`, such that the final state of the network is the
superposition `∑_{k∈K} p_k(X)|k⟩`, for any black-box `X`."

The network is any `Algorithm` on the labels `P × Fin 2 × Z`, `T` is `A.queries`, and the
polynomials are indexed by the labels `k`. -/
def Lemma41 : Prop :=
  ∀ (P Z : Type) [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (A : Algorithm (P × Fin 2 × Z)),
    ∃ p : P × Fin 2 × Z → MvPolynomial P ℂ,
      (∀ k, IsMultilinear (p k) ∧ (p k).totalDegree ≤ A.queries) ∧
      ∀ (x : P → Fin 2) (k : P × Fin 2 × Z),
        A.finalState (bitQuery Z x) k = eval (cube ℂ x) (p k)

/-- **`BBCMW01` §4.1, the remark after Lemma 4.1** (p. 5): "Note that we have not used the assumption
that the `U_j` are unitary, but only their linearity." Lemma 4.1 for the sequence
`M₀, O, M₁, …, O, M_T` with arbitrary matrices `M_j` and any start vector `ψ₀` that does not depend
on the black box (the proof: "The amplitudes in `|φ₀⟩` depend on the initial state and on `U₀` but
not on `X`"). The number of queries is the length of `M₁, …, M_T`. -/
def Lemma41Linear : Prop :=
  ∀ (P Z : Type) [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (ψ₀ : P × Fin 2 × Z → ℂ) (M₀ : Matrix (P × Fin 2 × Z) (P × Fin 2 × Z) ℂ)
    (Ms : List (Matrix (P × Fin 2 × Z) (P × Fin 2 × Z) ℂ)),
    ∃ p : P × Fin 2 × Z → MvPolynomial P ℂ,
      (∀ k, IsMultilinear (p k) ∧ (p k).totalDegree ≤ Ms.length) ∧
      ∀ (x : P → Fin 2) (k : P × Fin 2 × Z),
        linearFinal ψ₀ M₀ Ms (bitQuery Z x) k = eval (cube ℂ x) (p k)

/-- **`BBCMW01` Lemma 4.2** (§4.1, p. 5): "Let `𝒩` be a quantum network that makes `T` queries to a
black-box `X`, and `B` be a set of basis states. Then there exists a real-valued multilinear
polynomial `P(X)` of degree at most `2T`, which equals the probability that observing the final
state of the network with black-box `X` yields a state from `B`."

`B` is any set of labels, the polynomial has real coefficients, and the probability is
`probIn ψ B = ∑_{k∈B} |ψ_k|²`, the source's `P(X) = ∑_{k∈B} |p_k(X)|²`. -/
def Lemma42 : Prop :=
  ∀ (P Z : Type) [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (A : Algorithm (P × Fin 2 × Z)) (B : Finset (P × Fin 2 × Z)),
    ∃ Q : MvPolynomial P ℝ,
      IsMultilinear Q ∧ Q.totalDegree ≤ 2 * A.queries ∧
      ∀ x : P → Fin 2, eval (cube ℝ x) Q = probIn (A.finalState (bitQuery Z x)) B

/-- The statement of item `QUERYPOLY`. -/
def Statement : Prop :=
  QueryStep ∧ StatesBeforeQueries ∧ Lemma41 ∧ Lemma41Linear ∧ Lemma42

end QCertBench.QUERYPOLY
