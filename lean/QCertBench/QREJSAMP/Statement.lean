import QCertBench.QREJSAMP.Defs

/-!
# QREJSAMP: quantum rejection sampling, Theorem 1 (statement)

Item `QREJSAMP` (`items/QREJSAMP/ITEM.md`), library block `qrejsamp` (the target of family
`REJSAMP`). This file states; it proves nothing. `QCertBench.QREJSAMP.Main` proves
`statement : Statement`. The definitions are in `QCertBench.QREJSAMP.Defs`.

## Source

M. Ozols, M. Roetteler, J. Roland, *Quantum rejection sampling*, arXiv:1103.2774v4 (library source
`ORR13`), checked against the rendered PDF pages on 2026-11-10:
* **Theorem 1** (p. 3, restated p. 9): "For `p ∈ [p_min, p_max]`, the quantum query complexity of
  `QSampling_{π→σ}` with success probability `p` is `Q_{1−p}(QSampling_{π→σ}) = Θ(1/‖ε^p_{π→σ}‖₂)`.
  For `p ≤ p_min`, the query complexity is 1, and for `p > p_max`, it is infinite."
* **Definition 5** (p. 5), with the remark that `ε^p` is well defined ("which uniquely defines").
* **Lemma 1** (p. 5; proof in Appendix A, pp. 18–19): SDP (4),
  `max_{M ⪰ 0} Tr M` s.t. `∀k : π_k² ≥ M_kk` and `Tr[(σ·σᵀ − pI)M] ≥ 0`, "has optimal value
  `‖ε‖₂²`, which is achieved by the rank-1 matrix `M = ε·εᵀ`", for `ε = ε^p`.
* **Lemma 2** (pp. 6–8): "Any quantum algorithm for `QSampling^p_{π→σ}` with `p ∈ [p_min, p_max]`
  requires at least `Ω(1/‖ε^p‖₂)` queries to `O` and `O†`."
* **Lemma 3** (p. 9): an algorithm (quantum rejection sampling) solves the problem with success
  probability `p` using `O(1/‖ε^p‖₂)` queries to `O` and `O†`.

## What is stated (reading choices in `ITEM.md`)

* `WaterFill`: Definition 5's `ε^p` exists and is unique for `p ∈ [p_min, p_max]`.
* `Lemma1`: `ε^p(ε^p)ᵀ` is feasible for SDP (4) with trace `‖ε^p‖²`, and every feasible `M` has
  `Tr M ≤ ‖ε^p‖²`. `M` ranges over real positive semidefinite `n × n` matrices.
* `Lemma2`: every algorithm that solves the problem with success probability
  `p ∈ [p_min, p_max]` makes at least `1/‖ε^p‖₂` queries: the constant `1` that the proof gives
  (`T ≥ |γ̄_l|/π_l` and program (9), p. 7).
* `Lemma3`: there is a constant `C` such that for every instance with `p ∈ [p_min, p_max]` some
  algorithm solves it with at most `C/‖ε^p‖₂` queries. The algorithm (`A_QRS`) is built in the
  proof.
* `Theorem1Theta`: Theorem 1's `Θ`, as `∃ c > 0, ∃ C` chosen before `d, n, π, σ, p`.
* `Theorem1Small`: for `p ≤ p_min` one query suffices, and for `0 < p` at least one is needed.
  The printed "the query complexity is 1" is false at `p = 0`, where an algorithm without queries
  succeeds (`QCertBench.QREJSAMP.Sanity.printed_small_false`).
* `Theorem1Large`: for `p > p_max` no algorithm, with any number of queries, succeeds.

The algorithm and the oracle are `QCertBench.QREJSAMP.Algorithm` and `Algorithm.Solves`: a fixed
algorithm (it may depend on `d, n, π, σ, p`) must succeed for every list `ξ` of unit vectors and
every unitary `O` with `O|0̄⟩ = |π^ξ⟩`, with queries to `O` and `O†` only.
-/

namespace QCertBench.QREJSAMP

open scoped InnerProductSpace

noncomputable section

/-- **Definition 5** is well defined: for `p ∈ [p_min, p_max]` there is exactly one water-filling
vector `ε^p_{π→σ}`. -/
def WaterFill : Prop :=
  ∀ (n : ℕ) (π σ : Fin n → ℝ) (p : ℝ), Admissible π σ → pMin π σ ≤ p → p ≤ pMax π σ →
    ∃! ε : Fin n → ℝ, IsWaterFill π σ p ε

/-- The feasible set of SDP (4): `M ⪰ 0`, `M_kk ≤ π_k²` for every `k`, and
`Tr[(σ·σᵀ − pI)M] ≥ 0`. -/
def SDPFeasible {n : ℕ} (π σ : Fin n → ℝ) (p : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.PosSemidef ∧ (∀ k, M k k ≤ π k ^ 2) ∧
    0 ≤ ((Matrix.vecMulVec σ σ - p • (1 : Matrix (Fin n) (Fin n) ℝ)) * M).trace

/-- **Lemma 1**: SDP (4) has optimal value `‖ε^p‖₂²`, attained by `M = ε^p·(ε^p)ᵀ`. -/
def Lemma1 : Prop :=
  ∀ (n : ℕ) (π σ : Fin n → ℝ) (p : ℝ) (ε : Fin n → ℝ), Admissible π σ → pMin π σ ≤ p →
    p ≤ pMax π σ → IsWaterFill π σ p ε →
    SDPFeasible π σ p (Matrix.vecMulVec ε ε) ∧ (Matrix.vecMulVec ε ε).trace = norm2 ε ^ 2 ∧
      ∀ M : Matrix (Fin n) (Fin n) ℝ, SDPFeasible π σ p M → M.trace ≤ norm2 ε ^ 2

/-- **Lemma 2**: an algorithm that solves `QSampling_{π→σ}` with success probability
`p ∈ [p_min, p_max]` makes at least `1/‖ε^p‖₂` queries. -/
def Lemma2 : Prop :=
  ∀ (d n : ℕ) [NeZero d] [NeZero n] (π σ : Fin n → ℝ) (p : ℝ) (ε : Fin n → ℝ),
    Admissible π σ → pMin π σ ≤ p → p ≤ pMax π σ → IsWaterFill π σ p ε →
    ∀ A : Algorithm d n, A.Solves π σ p → 1 / norm2 ε ≤ (A.T : ℝ)

/-- **Lemma 3**: for `p ∈ [p_min, p_max]` some algorithm solves `QSampling_{π→σ}` with success
probability `p` using `O(1/‖ε^p‖₂)` queries, with one constant `C` for all instances. -/
def Lemma3 : Prop :=
  ∃ C : ℝ, ∀ (d n : ℕ) [NeZero d] [NeZero n] (π σ : Fin n → ℝ) (p : ℝ) (ε : Fin n → ℝ),
    Admissible π σ → pMin π σ ≤ p → p ≤ pMax π σ → IsWaterFill π σ p ε →
    ∃ A : Algorithm d n, A.Solves π σ p ∧ (A.T : ℝ) ≤ C / norm2 ε

/-- **Theorem 1**, first sentence: for `p ∈ [p_min, p_max]` the query complexity is
`Θ(1/‖ε^p‖₂)`: constants `c > 0` and `C` such that some algorithm succeeds with at most
`C/‖ε^p‖₂` queries and every algorithm that succeeds makes at least `c/‖ε^p‖₂`. -/
def Theorem1Theta : Prop :=
  ∃ c C : ℝ, 0 < c ∧
    ∀ (d n : ℕ) [NeZero d] [NeZero n] (π σ : Fin n → ℝ) (p : ℝ) (ε : Fin n → ℝ),
      Admissible π σ → pMin π σ ≤ p → p ≤ pMax π σ → IsWaterFill π σ p ε →
      (∃ A : Algorithm d n, A.Solves π σ p ∧ (A.T : ℝ) ≤ C / norm2 ε) ∧
        ∀ A : Algorithm d n, A.Solves π σ p → c / norm2 ε ≤ (A.T : ℝ)

/-- **Theorem 1**, "for `p ≤ p_min`, the query complexity is 1", as the source's proof supports
it: one query suffices for every `p ≤ p_min`, and for `p > 0` no algorithm without queries
succeeds. (At `p = 0` the printed claim is false: see `Sanity.printed_small_false`.) -/
def Theorem1Small : Prop :=
  ∀ (d n : ℕ) [NeZero d] [NeZero n] (π σ : Fin n → ℝ) (p : ℝ), Admissible π σ →
    p ≤ pMin π σ →
    (∃ A : Algorithm d n, A.T = 1 ∧ A.Solves π σ p) ∧
      (0 < p → ∀ A : Algorithm d n, A.Solves π σ p → 1 ≤ A.T)

/-- **Theorem 1**, "for `p > p_max`, it is infinite": no algorithm succeeds. -/
def Theorem1Large : Prop :=
  ∀ (d n : ℕ) [NeZero d] [NeZero n] (π σ : Fin n → ℝ) (p : ℝ), Admissible π σ →
    pMax π σ < p → ∀ A : Algorithm d n, ¬ A.Solves π σ p

/-- The statement of item `QREJSAMP`: ORR13 Theorem 1 with Definition 5's well-definedness and
Lemmas 1–3. -/
def Statement : Prop :=
  WaterFill ∧ Lemma1 ∧ Lemma2 ∧ Lemma3 ∧ Theorem1Theta ∧ Theorem1Small ∧ Theorem1Large

end

end QCertBench.QREJSAMP
