import QCertBench.QUERYPOLY.Statement
import QCertBench.SYMMPOLY.Defs

/-!
# POLYMETHOD: quantum lower bounds by polynomials (statement)

Item `POLYMETHOD` (`items/POLYMETHOD/ITEM.md`), library block `polymethod`, the target of family
`POLYMETHOD`. This file defines and states; it proves nothing. `QCertBench.POLYMETHOD.Main` proves
`statement : Statement`.

## Source

R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum lower bounds by polynomials*,
arXiv:quant-ph/9802049v3 (library source `BBCMW01`), checked against rendered PDF pages on
2026-11-10:

* §3.1, p. 3: `p` *represents* `f` if `p(X) = f(X)` for all `X ∈ {0, 1}^N`, and `deg(f)` is "the
  degree of a minimum-degree `p` that represents `f`"; `p` *approximates* `f` if
  `|p(X) − f(X)| ≤ 1/3` for all `X`, and `deg~(f)` is the degree of a minimum-degree `p` that
  approximates `f`; "we can restrict attention to multilinear `p`". `f` is *symmetric* "if permuting
  the input does not change the function value (i.e., `f(X)` only depends on `|X|`)". OR and PARITY
  ("1 iff `|X|` is odd").
* §3.2, p. 4: the output is the rightmost bit of the observed final state; the network computes `f`
  *exactly* if that bit equals `f(X)` with certainty, with *bounded error* if with probability at
  least `2/3`; in the *zero-error* setting two bits are read, "if the first of these bits is `0`, the
  network claims ignorance ('inconclusive'), otherwise the second bit should contain `f(X)` with
  certainty", and the probability of "inconclusive" is less than `1/2`.
* Theorem 4.3 (p. 5): `Q_E(f) ≥ deg(f)/2`; Theorem 4.5 (p. 5): non-constant symmetric `f` has
  `Q₀(f) ≥ (N + 1)/4`; Theorem 4.8 (p. 5): `Q₂(f) ≥ deg~(f)/2`.
* Proposition 6.1 (p. 9): `Q₀(OR) = N`, with "`deg(OR) = N`" in its proof; Corollary 6.2: "A quantum
  network for exact or zero-error search requires `N` queries"; Lemma 6.3 (Minsky, Papert):
  `deg~(PARITY) = N`; Proposition 6.4: for PARITY, `Q_E(f) = Q₀(f) = Q₂(f) = N/2`.

## Model (each point is a reading choice in `ITEM.md`)

* **Networks** are item `QUERYPOLY`'s (item `ADVPOS`'s `Algorithm` with the bit query
  `bitQuery Z x : |i, b, z⟩ ↦ |i, b ⊕ x_i, z⟩` on the labels `Fin N × Fin 2 × Z`); `T` is
  `A.queries`.
* **Outputs.** Observing the final state in the basis of labels; the output bit is `1` on a set `B`
  of labels (exact and bounded error), and in the zero-error setting the conclusive answers `0` and
  `1` are disjoint sets `B₀`, `B₁` (every other label is "inconclusive"). The source's rightmost bits
  are particular sets.
* **The complexities** `Q_E`, `Q₀`, `Q₂` are minima over networks, so each bound is stated for every
  network that computes `f` in the setting: "`Q_E(f) ≥ deg(f)/2`" is "every network that computes `f`
  exactly makes at least `deg(f)/2` queries".
* **`deg` and `degApprox`** are minima (`sInf`) over multilinear real polynomials, item `QUERYPOLY`'s
  `IsMultilinear`, evaluated at the Boolean points `cube ℝ x`.

## Not stated (reading choices in `ITEM.md`)

Theorem 4.10 (it rests on the cited Theorems 3.3 and 4.9), Theorem 4.13 (on the cited Theorem 4.12),
Theorem 5.4 (on Theorem 4.13), Corollaries 4.4 and 4.7 (on the cited Theorems 3.1 and 4.6), and the
upper halves of Propositions 6.1 and 6.4 (`Q₀(OR) ≤ N` is asserted without proof, `Q_E(PARITY) ≤ N/2`
is cited to [9]).
-/

namespace QCertBench.POLYMETHOD

open MvPolynomial QCertBench.ADVPOS QCertBench.QUERYPOLY QCertBench.SYMMPOLY

noncomputable section

/-! ## Boolean functions and polynomials (§3.1) -/

/-- A (total) Boolean function `f : {0, 1}^N → {0, 1}`. -/
abbrev BoolFun (N : ℕ) := (Fin N → Fin 2) → Fin 2

/-- The value `0` or `1` of a bit as a real number. -/
def bitR (b : Fin 2) : ℝ := ((b : ℕ) : ℝ)

/-- **§3.1**: `p` *represents* `f`: `p(X) = f(X)` for all `X ∈ {0, 1}^N`. -/
def Represents {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (f : BoolFun N) : Prop :=
  ∀ x : Fin N → Fin 2, eval (cube ℝ x) p = bitR (f x)

/-- **§3.1**: `p` *approximates* `f`: `|p(X) − f(X)| ≤ 1/3` for all `X ∈ {0, 1}^N`. -/
def Approximates {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (f : BoolFun N) : Prop :=
  ∀ x : Fin N → Fin 2, |eval (cube ℝ x) p - bitR (f x)| ≤ 1 / 3

/-- **§3.1**: `deg(f)`, the degree of a minimum-degree (multilinear) polynomial that represents `f`. -/
def deg {N : ℕ} (f : BoolFun N) : ℕ :=
  sInf {d : ℕ | ∃ p : MvPolynomial (Fin N) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧ Represents p f}

/-- **§3.1**: `deg~(f)`, the degree of a minimum-degree (multilinear) polynomial that approximates
`f`. -/
def degApprox {N : ℕ} (f : BoolFun N) : ℕ :=
  sInf {d : ℕ | ∃ p : MvPolynomial (Fin N) ℝ, IsMultilinear p ∧ p.totalDegree ≤ d ∧ Approximates p f}

/-- **§3.1**: `f` is *symmetric*: `f(X)` only depends on `|X|`. -/
def IsSymmetricFn {N : ℕ} (f : BoolFun N) : Prop :=
  ∀ x y : Fin N → Fin 2, SYMMPOLY.weight x = SYMMPOLY.weight y → f x = f y

/-- `f` is constant. -/
def IsConstantFn {N : ℕ} (f : BoolFun N) : Prop :=
  ∀ x y : Fin N → Fin 2, f x = f y

/-- **OR**: `1` iff some `x_i = 1`. -/
def orFun (N : ℕ) : BoolFun N :=
  fun x => if ∃ i, x i = 1 then 1 else 0

/-- **PARITY** (§3.1): `1` iff `|X|` is odd. -/
def parityFun (N : ℕ) : BoolFun N :=
  fun x => if Odd (SYMMPOLY.weight x) then 1 else 0

/-! ## Networks and their outputs (§3.2) -/

/-- The probability that observing the final state of the network `A` on black box `x` yields a
label in `B`. -/
def accProb {N : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (A : Algorithm (Fin N × Fin 2 × Z))
    (B : Finset (Fin N × Fin 2 × Z)) (x : Fin N → Fin 2) : ℝ :=
  probIn (A.finalState (bitQuery Z x)) B

/-- **Exact** (§3.2): the output bit (`1` on `B`) equals `f(X)` with certainty: the probability of
output `1` is `f(X)`, for every `X`. -/
def ComputesExactly {N : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (A : Algorithm (Fin N × Fin 2 × Z)) (B : Finset (Fin N × Fin 2 × Z)) (f : BoolFun N) : Prop :=
  ∀ x : Fin N → Fin 2, accProb A B x = bitR (f x)

/-- **Bounded error** (§3.2): the output bit equals `f(X)` with probability at least `2/3`, for
every `X`. -/
def ComputesBoundedError {N : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (A : Algorithm (Fin N × Fin 2 × Z)) (B : Finset (Fin N × Fin 2 × Z)) (f : BoolFun N) : Prop :=
  ∀ x : Fin N → Fin 2, (f x = 1 → 2 / 3 ≤ accProb A B x) ∧ (f x = 0 → accProb A B x ≤ 1 / 3)

/-- **Zero error** (§3.2): `B₀` and `B₁` are the disjoint sets of labels with the conclusive answers
`0` and `1`; the wrong conclusive answer has probability `0`, and "inconclusive" has probability less
than `1/2`, i.e. a conclusive answer more than `1/2`, for every `X`. -/
def ComputesZeroError {N : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    (A : Algorithm (Fin N × Fin 2 × Z)) (B₀ B₁ : Finset (Fin N × Fin 2 × Z)) (f : BoolFun N) :
    Prop :=
  Disjoint B₀ B₁ ∧ ∀ x : Fin N → Fin 2,
    accProb A (if f x = 1 then B₀ else B₁) x = 0 ∧ 1 / 2 < accProb A B₀ x + accProb A B₁ x

/-! ## The claims -/

/-- **Theorem 4.3**: `Q_E(f) ≥ deg(f)/2`: a network computing `f` exactly makes `T` queries with
`deg(f) ≤ 2T`. -/
def Theorem43 : Prop :=
  ∀ (N : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (A : Algorithm (Fin N × Fin 2 × Z))
    (B : Finset (Fin N × Fin 2 × Z)) (f : BoolFun N),
    ComputesExactly A B f → deg f ≤ 2 * A.queries

/-- **Theorem 4.5**: if `f` is non-constant and symmetric, `Q₀(f) ≥ (N + 1)/4`. -/
def Theorem45 : Prop :=
  ∀ (N : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (A : Algorithm (Fin N × Fin 2 × Z))
    (B₀ B₁ : Finset (Fin N × Fin 2 × Z)) (f : BoolFun N),
    IsSymmetricFn f → ¬ IsConstantFn f → ComputesZeroError A B₀ B₁ f →
      ((N : ℝ) + 1) / 4 ≤ A.queries

/-- **Theorem 4.8**: `Q₂(f) ≥ deg~(f)/2`. -/
def Theorem48 : Prop :=
  ∀ (N : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (A : Algorithm (Fin N × Fin 2 × Z))
    (B : Finset (Fin N × Fin 2 × Z)) (f : BoolFun N),
    ComputesBoundedError A B f → degApprox f ≤ 2 * A.queries

/-- **`deg(OR) = N`** (§3.1 and the proof of Proposition 6.1). -/
def DegOr : Prop :=
  ∀ N : ℕ, deg (orFun N) = N

/-- **Proposition 6.1**, the lower bound proved: `Q₀(OR) ≥ N`. -/
def Prop61 : Prop :=
  ∀ (N : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (A : Algorithm (Fin N × Fin 2 × Z))
    (B₀ B₁ : Finset (Fin N × Fin 2 × Z)),
    ComputesZeroError A B₀ B₁ (orFun N) → N ≤ A.queries

/-- **Corollary 6.2**: "A quantum network for exact or zero-error search requires `N` queries"; the
zero-error case is `Prop61`, this is the exact case. -/
def Cor62 : Prop :=
  ∀ (N : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (A : Algorithm (Fin N × Fin 2 × Z))
    (B : Finset (Fin N × Fin 2 × Z)),
    ComputesExactly A B (orFun N) → N ≤ A.queries

/-- **Lemma 6.3 (Minsky, Papert)**: `deg~(PARITY) = N`. -/
def Lemma63 : Prop :=
  ∀ N : ℕ, degApprox (parityFun N) = N

/-- **Proposition 6.4**, the lower bound proved: a network that computes PARITY exactly, with zero
error, or with bounded error makes at least `N/2` queries. -/
def Prop64 : Prop :=
  ∀ (N : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] (A : Algorithm (Fin N × Fin 2 × Z)),
    (∀ B, ComputesExactly A B (parityFun N) → (N : ℝ) / 2 ≤ A.queries) ∧
    (∀ B₀ B₁, ComputesZeroError A B₀ B₁ (parityFun N) → (N : ℝ) / 2 ≤ A.queries) ∧
    (∀ B, ComputesBoundedError A B (parityFun N) → (N : ℝ) / 2 ≤ A.queries)

/-- The statement of item `POLYMETHOD`. -/
def Statement : Prop :=
  Theorem43 ∧ Theorem45 ∧ Theorem48 ∧ DegOr ∧ Prop61 ∧ Cor62 ∧ Lemma63 ∧ Prop64

end

end QCertBench.POLYMETHOD
