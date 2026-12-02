import QCertBench.ADVPOS.Model

/-!
# ADVPOS: Ambainis' adversary bound (statement)

Item `ADVPOS` (`items/ADVPOS/ITEM.md`), library block `advpos`, the first target of family `ADV`:
A. Ambainis, *Quantum lower bounds by quantum arguments*, arXiv:quant-ph/0002066v1 (`Amb02`), Lemma 1,
Theorem 2 and Theorem 6, each with its proof. The definitions are in `QCertBench.ADVPOS.Model`, whose
header records the model and quotes the source. This file states; it proves nothing.
`QCertBench.ADVPOS.Main` states `statement : Statement`.

## What is stated

* `FinalOverlap` and `Lemma1`: `Amb02` Lemma 1, for any measurement of the final state.
* `ProgressStart`, `ProgressDrop`: the start value of `S_t` and item 1 of the proof of Theorem 2, with
  the source's factor corrected. The printed item 1, `S₀ - S_T ≥ (1 - 2√(ε(1-ε)))√(mm')`, is false
  (`ITEM.md`, issue ADVPOS-1).
* `ProgressStep`: item 2 of the proof of Theorem 2, `S_{k-1} - S_k ≤ √(ll')`, for both query forms.
* `ProgressStepMax`: item 2 of the proof of Theorem 6, `S_{k-1} - S_k ≤ √l_max`.
* `LmaxLe`: the source's `max l_{x,i} l_{y,i} ≤ max l_{x,i} max l_{y,i}` (p. 9).
* `Theorem2`, `Theorem6`: the theorems, with `Ω` written as a constant chosen first. The constant is
  `advConstant ε = (1 - 2√(ε(1-ε)))/2`. It depends on `ε`, the source's fixed `ε < 1/2`, and on
  nothing else.

## Quantifier order

`ε`, then the constant, then the public data (positions, workspace, outputs, `f`, its domain, `X`,
`Y`, `R` and the degrees), then the algorithm and the measurement, then the inputs (inside
`ComputesOn`). An `Algorithm` holds no input, so it cannot depend on one.

Not stated (reading choices in `ITEM.md`): the "well known" simulation of one query form by the other
(p. 2, issue ADVPOS-5), since both forms are stated directly; Theorems 1, 3, 4, 5 and 7, which are
applications; §7's "another proof".
-/

namespace QCertBench.ADVPOS

open Matrix Finset QCertBench.DENSITY QCertBench.HELSTROM
open scoped InnerProductSpace

/-- **`Amb02` Lemma 1, for vectors.** Unit vectors `ψ`, `φ` that a measurement `μ` tells apart with
error at most `ε < 1/2`, reporting `a` on `ψ` and `b ≠ a` on `φ`, have `|⟨ψ|φ⟩| ≤ 2√(ε(1-ε))`. -/
def FinalOverlap : Prop :=
  ∀ (W α : Type) [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    (μ : α → Matrix W W ℂ) (ψ φ : EuclideanSpace ℂ W) (a b : α) (ε : ℝ),
    IsMeasurement μ → ‖ψ‖ = 1 → ‖φ‖ = 1 → a ≠ b → 0 ≤ ε → ε < 1 / 2 →
    1 - ε ≤ outcomeProb μ (ketbra ψ) a → 1 - ε ≤ outcomeProb μ (ketbra φ) b →
    ‖⟪ψ, φ⟫_ℂ‖ ≤ 2 * √(ε * (1 - ε))

/-- **`Amb02` Lemma 1**, p. 4. "Let `A` be an algorithm that computes `f` with probability at least
`1 - ε`. Let `x, y` be such that `f(x) ≠ f(y)`. Then, `|(ρ_end)_{xy}| ≤ 2√(ε(1-ε)) |α_x||α_y|`." The
amplitudes `a` are any real numbers (the source's `|α_x|`), and the query operators `Q x` are any
unitaries. -/
def Lemma1 : Prop :=
  ∀ (W I α : Type) [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    (A : Algorithm W) (Q : I → Matrix W W ℂ) (μ : α → Matrix W W ℂ) (f : I → α) (D : Set I)
    (ε : ℝ) (a : I → ℝ) (x y : I),
    (∀ x, Q x ∈ Matrix.unitaryGroup W ℂ) → IsMeasurement μ → 0 ≤ ε → ε < 1 / 2 →
    ComputesOn A Q μ f D ε → x ∈ D → y ∈ D → f x ≠ f y →
    ‖rho A Q a A.queries x y‖ ≤ 2 * √(ε * (1 - ε)) * (|a x| * |a y|)

/-- **The start of the progress measure** (`Amb02` §5.1, p. 7, corrected). Before any query all states
agree, so `(ρ₀)_{xy} = α_x α_y = 1/(2√(|X||Y|))` for `(x, y) ∈ R`, by the source's own superposition,
and `S₀ = |R| / (2√(|X||Y|))`. The source prints `(ρ₀)_{xy} = 1/√(|X||Y|)` (issue ADVPOS-1). -/
def ProgressStart : Prop :=
  ∀ (W I : Type) [Fintype W] [DecidableEq W] [DecidableEq I]
    (A : Algorithm W) (Q : I → Matrix W W ℂ) (X Y : Finset I) (R : Finset (I × I)),
    Disjoint X Y → R ⊆ X ×ˢ Y →
    progress A Q X Y R 0 = #R / (2 * √(#X * #Y))

/-- **`Amb02` proof of Theorem 2, item 1, as its proof supports it.** The printed item is
`S₀ - S_T ≥ (1 - 2√(ε(1-ε)))√(mm')`. With the source's own superposition the entries are half of what
is printed (issue ADVPOS-1), so the bound is `(1 - 2√(ε(1-ε)))/2 · √(mm')`. -/
def ProgressDrop : Prop :=
  ∀ (P L W α : Type) [Fintype P] [DecidableEq L] [Fintype W] [DecidableEq W]
    [Fintype α] [DecidableEq α]
    (f : (P → L) → α) (D : Set (P → L)) (X Y : Finset (P → L)) (R : Finset ((P → L) × (P → L)))
    (m m' : ℕ) (A : Algorithm W) (Q : (P → L) → Matrix W W ℂ) (μ : α → Matrix W W ℂ) (ε : ℝ),
    IsAdversaryRelation f X Y R m m' → (X : Set (P → L)) ⊆ D → (Y : Set (P → L)) ⊆ D →
    (∀ x, Q x ∈ Matrix.unitaryGroup W ℂ) → IsMeasurement μ → 0 ≤ ε → ε < 1 / 2 →
    ComputesOn A Q μ f D ε →
    advConstant ε * √(m * m') ≤ progress A Q X Y R 0 - progress A Q X Y R A.queries

/-- **`Amb02` proof of Theorem 2, item 2**: `S_{k-1} - S_k ≤ √(ll')` for each of the `T` queries, in
both query forms. -/
def ProgressStep : Prop :=
  ∀ (P Z : Type) [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (X Y : Finset (P → Fin 2)) (R : Finset ((P → Fin 2) × (P → Fin 2))) (l l' : ℕ)
    (A : Algorithm (P × Fin 2 × Z)) (k : ℕ),
    Disjoint X Y → R ⊆ X ×ˢ Y → LocalBounds X Y R l l' → k < A.queries →
    progress A (phaseQuery Z) X Y R k - progress A (phaseQuery Z) X Y R (k + 1) ≤ √(l * l') ∧
    progress A (bitQuery Z) X Y R k - progress A (bitQuery Z) X Y R (k + 1) ≤ √(l * l')

/-- **`Amb02` proof of Theorem 6, item 2**, pp. 9–10: `S_{k-1} - S_k ≤ √l_max` for each of the `T`
queries, for variables with values in the `k₀`-bit strings. -/
def ProgressStepMax : Prop :=
  ∀ (P Z : Type) [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] (k₀ : ℕ)
    (X Y : Finset (P → Fin k₀ → Fin 2)) (R : Finset ((P → Fin k₀ → Fin 2) × (P → Fin k₀ → Fin 2)))
    (A : Algorithm (P × (Fin k₀ → Fin 2) × Z)) (k : ℕ),
    Disjoint X Y → R ⊆ X ×ˢ Y → k < A.queries →
    progress A (xorQuery Z) X Y R k - progress A (xorQuery Z) X Y R (k + 1) ≤ √(lmax X Y R)

/-- **`Amb02`, p. 9**: "`max_{(x,y)∈R, x_i≠y_i} l_{x,i} l_{y,i} ≤ max_{x,i} l_{x,i} max_{y,i} l_{y,i}`",
with `l`, `l'` the bounds of Theorem 2. -/
def LmaxLe : Prop :=
  ∀ (P L : Type) [Fintype P] [DecidableEq P] [DecidableEq L]
    (X Y : Finset (P → L)) (R : Finset ((P → L) × (P → L))) (l l' : ℕ),
    R ⊆ X ×ˢ Y → LocalBounds X Y R l l' → lmax X Y R ≤ l * l'

/-- **`Amb02` Theorem 2**, p. 6. "Let `f(x₁, …, x_N)` be a function of `n` `{0, 1}`-valued variables and
`X, Y` be two sets of inputs such that `f(x) ≠ f(y)` if `x ∈ X` and `y ∈ Y`. Let `R ⊂ X × Y` be such
that [items 1–4]. Then, any quantum algorithm computing `f` uses `Ω(√(mm'/(ll')))` queries."

For the source's fixed `ε < 1/2` the constant of the `Ω` is `advConstant ε > 0`, chosen before
everything else. The workspace is any finite `P × Fin 2 × Z`, and the unitaries are arbitrary. The
algorithm may use the phase query or the bit query, and its output is any measurement of the final
state. If `l l' = 0` then the real quotient in Lean is `0`; `Sanity.lean` shows that this happens only
when `m m' = 0`, where the bound is `0` anyway. -/
def Theorem2 : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ C = advConstant ε ∧
    ∀ (P Z α : Type) [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
      [Fintype α] [DecidableEq α]
      (f : (P → Fin 2) → α) (D : Set (P → Fin 2)) (X Y : Finset (P → Fin 2))
      (R : Finset ((P → Fin 2) × (P → Fin 2))) (m m' l l' : ℕ),
      IsAdversaryRelation f X Y R m m' → LocalBounds X Y R l l' →
      (X : Set (P → Fin 2)) ⊆ D → (Y : Set (P → Fin 2)) ⊆ D →
      ∀ (A : Algorithm (P × Fin 2 × Z)) (μ : α → Matrix (P × Fin 2 × Z) (P × Fin 2 × Z) ℂ),
        IsMeasurement μ →
        (ComputesOn A (phaseQuery Z) μ f D ε ∨ ComputesOn A (bitQuery Z) μ f D ε) →
        C * √(m * m' / (l * l')) ≤ A.queries

/-- **`Amb02` Theorem 6**, p. 9. "Let `f(x₁, …, x_N)` be a function of `n` variables with values from
some finite set and `X, Y` be two sets of inputs such that `f(x) ≠ f(y)` if `x ∈ X` and `y ∈ Y`. Let
`R ⊂ X × Y` be such that [items 1–2]. Let `l_{x,i}` be the number of `y ∈ Y` such that `(x, y) ∈ R` and
`x_i ≠ y_i` and `l_{y,i}` be the number of `x ∈ X` such that `(x, y) ∈ R` and `x_i ≠ y_i`. Let `l_max` be
the maximum of `l_{x,i} l_{y,i}` over all `(x, y) ∈ R` and `i ∈ {1, …, N}` such that `x_i ≠ y_i`. Then, any
quantum algorithm computing `f` uses `Ω(√(mm'/l_max))` queries."

The values of the variables are written in `k₀` bits, as in the source's proof ("`a` are `⌈log N⌉`
bits for the answer"), and the query is `|i, a, z⟩ ↦ |i, a ⊕ x_i, z⟩`. Values `{1, …, N}` with
`N < 2^{k₀}` are the inputs in a subset of the bit strings: `X`, `Y` and `D` need contain no others. -/
def Theorem6 : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ C = advConstant ε ∧
    ∀ (P Z α : Type) [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
      [Fintype α] [DecidableEq α] (k₀ : ℕ)
      (f : (P → Fin k₀ → Fin 2) → α) (D : Set (P → Fin k₀ → Fin 2))
      (X Y : Finset (P → Fin k₀ → Fin 2))
      (R : Finset ((P → Fin k₀ → Fin 2) × (P → Fin k₀ → Fin 2))) (m m' : ℕ),
      IsAdversaryRelation f X Y R m m' →
      (X : Set (P → Fin k₀ → Fin 2)) ⊆ D → (Y : Set (P → Fin k₀ → Fin 2)) ⊆ D →
      ∀ (A : Algorithm (P × (Fin k₀ → Fin 2) × Z))
        (μ : α → Matrix (P × (Fin k₀ → Fin 2) × Z) (P × (Fin k₀ → Fin 2) × Z) ℂ),
        IsMeasurement μ → ComputesOn A (xorQuery Z) μ f D ε →
        C * √(m * m' / lmax X Y R) ≤ A.queries

/-- The statement of item `ADVPOS`. -/
def Statement : Prop :=
  FinalOverlap ∧ Lemma1 ∧ ProgressStart ∧ ProgressDrop ∧ ProgressStep ∧ ProgressStepMax ∧ LmaxLe ∧
    Theorem2 ∧ Theorem6

end QCertBench.ADVPOS
