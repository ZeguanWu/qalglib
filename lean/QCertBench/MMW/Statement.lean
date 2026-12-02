import QCertBench.MMW.Defs

/-!
# MMW: matrix multiplicative weights and the Arora–Kale SDP framework (statement)

Item `MMW` (`items/MMW/ITEM.md`), library block `mmw` (family SDP). The definitions are in
`QCertBench.MMW.Defs`; this file states the item's claims and proves nothing.
`QCertBench.MMW.Main` proves `statement : Statement`.

## Sources

Kale07 (Princeton TR-804-07): §3.1, Corollary 2 (p. 22); §3.2, Figure 3.1 (p. 24); §4.4, Lemma 3
with its proof (p. 37). BS16 (arXiv:1609.05537v5) Lemma 7 (p. 11) and AGGW17 (arXiv:1705.01843v4)
Algorithm 1 (p. 12) and Lemma 3 (p. 13, quoting Arora–Kale's journal version, Lemma 4.2). Checked
on rendered pages (2026-11-12).

## What is stated (reading choices R1–R8 in `ITEM.md`)

* `IterateDensity` (Kale07 Figure 3.1; BS16 Lemma 7; AGGW17 Algorithm 1): for Hermitian loss
  matrices, every iterate `ρ_t = exp(−η Σ_{τ<t} M_τ) / Tr exp(−η Σ_{τ<t} M_τ)` is a density matrix.
* `ExpBounds` (Kale07 Corollary 2): for `ε ≤ 1`, `ε₁ = 1 − e^{−ε}` and `ε₂ = e^{ε} − 1`, a Hermitian
  `A` with eigenvalues in `[0, 1]` has `exp(−εA) ⪯ I − ε₁A`, and one with eigenvalues in `[−1, 0]`
  has `exp(−εA) ⪯ I − ε₂A`.
* `PrimalFromFailure` (Kale07 Lemma 3 = AGGW17 Lemma 3): if no vector of `D_α` satisfies (4.1)
  for a candidate `X ⪰ 0` of trace `R` (with `A_{j₀} = I`, `b_{j₀} = R`), then a scaled `sX`,
  `0 < s ≤ 1`, is primal feasible with objective at least `α`. `D_α` is assumed non-empty (true
  for `α ≥ 0`); for an empty `D_α` the conclusion can fail (`Sanity.lean`).

Not stated (`ITEM.md`, R1): everything that rests on the Golden–Thompson inequality (Kale07
Lemma 2, cited to Golden and Thompson; not in Mathlib or the library): Kale07 Theorem 10,
Corollary 3 and Theorems 13 and 16; BS16 Lemma 7 and Theorem 8; AGGW17 Theorems 2 and 5.
-/

namespace QCertBench.MMW

open Matrix QCertBench.DENSITY
open scoped ComplexOrder

universe u v

/-- **The iterates are density matrices** (Kale07 Figure 3.1: "Use the density matrix
`P(t) = W(t)/Tr(W(t))`"; BS16 Lemma 7: "the density matrices `ρ(t) = W(t)/tr(W(t))`"; AGGW17
Algorithm 1): for Hermitian loss matrices `M_τ`, every real `η` and every round `t`, the iterate
`ρ_t` is positive semidefinite with trace `1` (item DENSITY's `IsDensity`), on a non-empty index
set (`n ≥ 1`). -/
def IterateDensity : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] (M : ℕ → Matrix ι ι ℂ) (η : ℝ),
    (∀ τ, (M τ).IsHermitian) → ∀ t, IsDensity (mmwIterate η M t)

/-- **Kale07 Corollary 2** (p. 22: "For any `ε ≤ 1`, let `ε₁ = 1 − e^{−ε}` and `ε₂ = e^{ε} − 1`.
Then … 1. If all eigenvalues of a symmetric matrix `A` lie in `[0, 1]`, then
`exp(−εA) ⪯ I − ε₁A`. 2. If all eigenvalues of a symmetric matrix `A` lie in `[−1, 0]`, then
`exp(−εA) ⪯ I − ε₂A`"), for Hermitian `A` (the thesis's remark on p. 25: the results "hold without
change even for complex Hermitian matrices"). `B ⪯ C` is `(C − B).PosSemidef`. -/
def ExpBounds : Prop :=
  ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (ε : ℝ),
    ε ≤ 1 →
      ((∀ i, hA.eigenvalues i ∈ Set.Icc (0 : ℝ) 1) →
          ((1 - (((1 - Real.exp (-ε) : ℝ)) : ℂ) • A) -
            NormedSpace.exp ((-(ε : ℂ)) • A)).PosSemidef) ∧
        ((∀ i, hA.eigenvalues i ∈ Set.Icc (-1 : ℝ) 0) →
          ((1 - (((Real.exp ε - 1 : ℝ)) : ℂ) • A) -
            NormedSpace.exp ((-(ε : ℂ)) • A)).PosSemidef)

/-- **Kale07 Lemma 3** (p. 37: "If there is no vector `y ∈ 𝒟_α` which satisfies (4.1), then a
suitably scaled version of `X(t)` is a primal feasible solution of objective value at least `α`";
its proof: "`X* = (1/φ*) X(t)`" with `φ* ≥ 1`; AGGW17 Lemma 3: "If for a given candidate solution
`X ⪰ 0` the polytope `P_0(X)` is empty, then a scaled version of `X` is primal-feasible and of
objective value at least `α`"). For Hermitian data with `A_{j₀} = I` and `b_{j₀} = R > 0` (Kale07
p. 36: "assume that `A_1 = I` and `b_1 = R`"), a candidate `X ⪰ 0` with `Tr X = R` (the thesis's
`X(t) = R P(t)`), a non-empty `D_α`, and `P_0(X)` empty: some `sX` with `0 < s ≤ 1` is primal
feasible with objective at least `α`. -/
def PrimalFromFailure : Prop :=
  ∀ (ι : Type u) (κ : Type v) [Fintype ι] [DecidableEq ι] [Fintype κ] (P : SDP ι κ) (j₀ : κ)
    (R α : ℝ) (X : Matrix ι ι ℂ),
    P.IsHermitianData → P.A j₀ = 1 → P.b j₀ = R → 0 < R →
    X.PosSemidef → X.trace = (R : ℂ) → (P.dualBox α).Nonempty → P.polytope α 0 X = ∅ →
      ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ P.PrimalFeasible (s • X) ∧ α ≤ P.primalValue (s • X)

/-- **The statement of item `MMW`**: the iterates are density matrices, Kale07 Corollary 2 and
Kale07 Lemma 3. -/
def Statement : Prop :=
  IterateDensity.{u} ∧ ExpBounds.{u} ∧ PrimalFromFailure.{u, v}

end QCertBench.MMW
