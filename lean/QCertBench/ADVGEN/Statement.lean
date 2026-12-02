import QCertBench.ADVGEN.Model

/-!
# ADVGEN: the general adversary bound with negative weights (statement)

Item `ADVGEN` (`items/ADVGEN/ITEM.md`), library block `advgen`, the second target of family `ADV`:
P. Høyer, T. Lee, R. Špalek, *Negative weights make adversaries stronger*, arXiv:quant-ph/0611054v2
(`HLS07`), Theorem 2 with its proof (§3, pp. 7–9), and the remark after Definition 2 (p. 3) that
`ADV^± ≥ ADV`. The definitions are in `QCertBench.ADVGEN.Model`, whose header records the model and
quotes the source. This file states; it proves nothing. `QCertBench.ADVGEN.Main` states
`statement : Statement`.

## What is stated

* `TopEigenvector`: the start of the proof, an eigenvector for `‖Γ‖` of `Γ` or of `-Γ`.
* `ProgressStart`: item 1, `W⁰ = ‖Γ‖`.
* `ProgressStep`: item 2, `W^t - W^{t+1} ≤ 2 max_i ‖Γ ∘ D_i‖`, for both query forms.
* `ProgressEnd`, `ProgressEndBoolean`: item 3, `W^T ≤ (2√(ε(1-ε)) + 2ε)‖Γ‖`, and `≤ 2√(ε(1-ε))‖Γ‖` when
  `|Σ_O| = 2`.
* `PointwiseBound`, `PointwiseBoundBoolean`: the bound for every adversary matrix `Γ`, with no division.
  `Γ = 0` gives `0 ≤ 0`.
* `DenominatorPos`: for an adversary matrix, `max_i ‖Γ ∘ D_i‖ = 0` happens only for `Γ = 0`.
* `AdvIsMax`: `ADV^±(f)` is a maximum, attained at a `Γ ≠ 0`, and positive, when `f` is not constant.
* `Theorem2`: the theorem, in both of its forms.
* `AdvLeAdvPM`: `ADV(f) ≤ ADV^±(f)`.

## The meaning of `Q_ε(f) ≥ c · ADV^±(f)`

`Q_ε(f)` is "the minimum number of queries made by an algorithm which outputs `f(x)` with probability at
least `1 - ε` for every `x`" (§2.2, p. 6). So the claim is written: every algorithm `A` and measurement
`μ` that compute `f` with error at most `ε` have `c · ADV^±(f) ≤ A.queries`.

## Quantifier order

`ε`, then the public data (positions, alphabets, workspace, inputs `S`, `f`), then the algorithm and the
measurement, then the inputs (inside `ComputesOn`). `Γ` is not chosen by anyone in the run: it appears
only in the bound. An `Algorithm` holds no input, so it cannot depend on one.

## The range of `ε`

`0 ≤ ε ≤ 1/2`, as the proof assumes ("Assuming `ε ≤ 1/2`", p. 9). `advGenConstant ε` is positive only for
`ε < (2 - √2)/4 ≈ 0.146` (`Sanity.lean`); above that the first form of the theorem is still true, and
says nothing. `advConstant ε`, the Boolean constant, is positive for all `ε < 1/2`.

## Not stated (reading choices in `ITEM.md`)

Theorem 1 (quoted from Barnum–Saks–Szegedy, not used by the proof), Theorem 3 (not used by the proof),
Theorems 4–5 as separate claims (their content for this proof is inside the proof of items 2–3), the
composition Theorems 12–13, and an exact composition for `ADV^±`, which the source says it could not
show (`ITEM.md`, issue ADV-2).
-/

namespace QCertBench.ADVGEN

open Matrix Finset QCertBench.HELSTROM QCertBench.ADVPOS
open scoped Matrix.Norms.L2Operator

/-- **`HLS07` §3, p. 7**: "As `Γ` is Hermitian, its eigenvalues will be equal to its singular values, up
to sign. Notice that `Γ` and `-Γ` have the same adversary value, thus without loss of generality we will
assume `Γ` has largest eigenvalue equal to its spectral norm. Therefore, let `δ` be an eigenvector of `Γ`
corresponding to the eigenvalue `‖Γ‖`." On a non-empty index set there is a unit eigenvector of `Γ` or of
`-Γ` for the eigenvalue `‖Γ‖`, and `-Γ` is an adversary matrix with the same norms. -/
def TopEigenvector : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (Γ : Matrix I I ℂ), Γ.IsHermitian →
    ∃ δ : I → ℂ, ∑ x, ‖δ x‖ ^ 2 = 1 ∧
      (Γ *ᵥ δ = (‖Γ‖ : ℂ) • δ ∨ (-Γ) *ᵥ δ = (‖Γ‖ : ℂ) • δ)

/-- **`HLS07` §3, item 1**, p. 7: "At the beginning of the algorithm `W⁰ = ‖Γ‖`", for `δ` a unit
eigenvector of `Γ` for the eigenvalue `‖Γ‖`. The first state does not depend on the query operators. -/
def ProgressStart : Prop :=
  ∀ (W I : Type) [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    (A : Algorithm W) (Q : I → Matrix W W ℂ) (Γ : Matrix I I ℂ) (δ : I → ℂ),
    ∑ x, ‖δ x‖ ^ 2 = 1 → Γ *ᵥ δ = (‖Γ‖ : ℂ) • δ →
    progress A Q Γ δ 0 = ‖Γ‖

/-- **`HLS07` §3, item 2**, pp. 7–8: "With any one query, the progress measure changes by at most
`W^t - W^{t+1} ≤ 2 max_i ‖Γ ∘ D_i‖`", for the source's phase query (§2.2) and for its alternative register
query, on any inputs `S`, with `δ` any unit vector. -/
def ProgressStep : Prop :=
  ∀ (P Z : Type) (q : ℕ) [NeZero q] [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (S : Finset (P → Fin q)) (A : Algorithm (P × Fin q × Z)) (Γ : Matrix S S ℂ) (δ : S → ℂ) (t : ℕ),
    Γ.IsHermitian → ∑ x, ‖δ x‖ ^ 2 = 1 → t < A.queries →
    progress A (fun x : S => rootPhaseQuery Z x.1) Γ δ t -
        progress A (fun x : S => rootPhaseQuery Z x.1) Γ δ (t + 1) ≤ 2 * maskedMax Γ ∧
    progress A (fun x : S => xorQuery Z x.1) Γ δ t -
        progress A (fun x : S => xorQuery Z x.1) Γ δ (t + 1) ≤ 2 * maskedMax Γ

/-- **`HLS07` §3, item 3**, pp. 8–9: "At the end of the algorithm `W^T ≤ (2√(ε(1-ε)) + 2ε)‖Γ‖`". The
final states may come from any unitary query operators `Q x`, and `Π_z` is the source's "complete set of
orthogonal projectors" (`IsProjective`). -/
def ProgressEnd : Prop :=
  ∀ (W I α : Type) [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α]
    (A : Algorithm W) (Q : I → Matrix W W ℂ) (μ : α → Matrix W W ℂ) (f : I → α) (Γ : Matrix I I ℂ)
    (δ : I → ℂ) (ε : ℝ),
    (∀ x, Q x ∈ Matrix.unitaryGroup W ℂ) → IsProjective μ → Γ.IsHermitian →
    (∀ x y, f x = f y → Γ x y = 0) → ∑ x, ‖δ x‖ ^ 2 = 1 → 0 ≤ ε → ε ≤ 1 / 2 →
    ComputesOn A Q μ f Set.univ ε →
    progress A Q Γ δ A.queries ≤ (2 * √(ε * (1 - ε)) + 2 * ε) * ‖Γ‖

/-- **`HLS07` §3**, end of item 3, p. 9: "the bound can be strengthened to `2√(ε(1-ε))` if the function
has Boolean output, that is `|Σ_O| = 2`". -/
def ProgressEndBoolean : Prop :=
  ∀ (W I α : Type) [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α]
    (A : Algorithm W) (Q : I → Matrix W W ℂ) (μ : α → Matrix W W ℂ) (f : I → α) (Γ : Matrix I I ℂ)
    (δ : I → ℂ) (ε : ℝ),
    Fintype.card α = 2 →
    (∀ x, Q x ∈ Matrix.unitaryGroup W ℂ) → IsProjective μ → Γ.IsHermitian →
    (∀ x y, f x = f y → Γ x y = 0) → ∑ x, ‖δ x‖ ^ 2 = 1 → 0 ≤ ε → ε ≤ 1 / 2 →
    ComputesOn A Q μ f Set.univ ε →
    progress A Q Γ δ A.queries ≤ 2 * √(ε * (1 - ε)) * ‖Γ‖

/-- **`HLS07` Theorem 2, for one adversary matrix, with no division.** Every algorithm that computes `f`
with error at most `ε`, with either query form, and every adversary matrix `Γ` have
`(1 - 2√(ε(1-ε)) - 2ε)/2 · ‖Γ‖ ≤ T · max_i ‖Γ ∘ D_i‖`. The measurement is the source's: orthogonal
projectors that sum to the identity. -/
def PointwiseBound : Prop :=
  ∀ (P Z α : Type) (q : ℕ) [NeZero q] [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    [Fintype α] [DecidableEq α] (S : Finset (P → Fin q)) (f : S → α) (Γ : Matrix S S ℂ)
    (A : Algorithm (P × Fin q × Z)) (μ : α → Matrix (P × Fin q × Z) (P × Fin q × Z) ℂ) (ε : ℝ),
    IsAdversaryMatrix f Γ → IsProjective μ → 0 ≤ ε → ε ≤ 1 / 2 →
    (ComputesOn A (fun x : S => rootPhaseQuery Z x.1) μ f Set.univ ε ∨
      ComputesOn A (fun x : S => xorQuery Z x.1) μ f Set.univ ε) →
    advGenConstant ε * ‖Γ‖ ≤ A.queries * maskedMax Γ

/-- **`HLS07` Theorem 2, Boolean output, for one adversary matrix, with no division.** -/
def PointwiseBoundBoolean : Prop :=
  ∀ (P Z α : Type) (q : ℕ) [NeZero q] [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    [Fintype α] [DecidableEq α] (S : Finset (P → Fin q)) (f : S → α) (Γ : Matrix S S ℂ)
    (A : Algorithm (P × Fin q × Z)) (μ : α → Matrix (P × Fin q × Z) (P × Fin q × Z) ℂ) (ε : ℝ),
    Fintype.card α = 2 →
    IsAdversaryMatrix f Γ → IsProjective μ → 0 ≤ ε → ε ≤ 1 / 2 →
    (ComputesOn A (fun x : S => rootPhaseQuery Z x.1) μ f Set.univ ε ∨
      ComputesOn A (fun x : S => xorQuery Z x.1) μ f Set.univ ε) →
    advConstant ε * ‖Γ‖ ≤ A.queries * maskedMax Γ

/-- The denominators of **`HLS07` Definitions 1 and 2** vanish only at `Γ = 0`, which the definitions
exclude. An entry `Γ[x, y] ≠ 0` has `f(x) ≠ f(y)`, so `x_i ≠ y_i` for some `i`, and it survives in
`Γ ∘ D_i`. -/
def DenominatorPos : Prop :=
  ∀ (P L α : Type) [Fintype P] [DecidableEq L] (S : Finset (P → L)) (f : S → α) (Γ : Matrix S S ℂ),
    IsAdversaryMatrix f Γ → Γ ≠ 0 → 0 < maskedMax Γ

/-- **`HLS07` Definition 2 is a maximum.** When `f` takes two values, `ADV^±(f)` is the greatest ratio, so
it is attained at some `Γ ≠ 0`, and it is positive. A constant `f` has no admissible `Γ ≠ 0`. -/
def AdvIsMax : Prop :=
  ∀ (P L α : Type) [Fintype P] [DecidableEq L] (S : Finset (P → L)) (f : S → α),
    (∃ x y, f x ≠ f y) → IsGreatest (advPMRatios f) (advPM f) ∧ 0 < advPM f

/-- **`HLS07` Theorem 2**, p. 3. "For any function `f`, `Q_ε(f) ≥ (1 - 2√(ε(1-ε)) - 2ε)/2 · ADV^±(f)`. If
`f` has Boolean output, i.e. if `|Σ_O| = 2`, then `Q_ε(f) ≥ (1 - 2√(ε(1-ε)))/2 · ADV^±(f)`."

`Q_ε` is written as a statement about every algorithm, with either query form. -/
def Theorem2 : Prop :=
  ∀ (P Z α : Type) (q : ℕ) [NeZero q] [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    [Fintype α] [DecidableEq α] (S : Finset (P → Fin q)) (f : S → α)
    (A : Algorithm (P × Fin q × Z)) (μ : α → Matrix (P × Fin q × Z) (P × Fin q × Z) ℂ) (ε : ℝ),
    IsProjective μ → 0 ≤ ε → ε ≤ 1 / 2 →
    (ComputesOn A (fun x : S => rootPhaseQuery Z x.1) μ f Set.univ ε ∨
      ComputesOn A (fun x : S => xorQuery Z x.1) μ f Set.univ ε) →
    advGenConstant ε * advPM f ≤ A.queries ∧
      (Fintype.card α = 2 → advConstant ε * advPM f ≤ A.queries)

/-- **`HLS07`, p. 3**: "It is clear that `ADV^±(f) ≥ ADV(f)` for any function `f` as the maximization is
taken over a larger set." -/
def AdvLeAdvPM : Prop :=
  ∀ (P L α : Type) [Fintype P] [DecidableEq L] (S : Finset (P → L)) (f : S → α),
    advPos f ≤ advPM f

/-- The statement of item `ADVGEN`. -/
def Statement : Prop :=
  TopEigenvector ∧ ProgressStart ∧ ProgressStep ∧ ProgressEnd ∧ ProgressEndBoolean ∧
    PointwiseBound ∧ PointwiseBoundBoolean ∧ DenominatorPos ∧ AdvIsMax ∧ Theorem2 ∧ AdvLeAdvPM

end QCertBench.ADVGEN
