import QCertBench.MARKOV.Statement

/-!
# MARKOV: the target after the first review (statement)

`Statement.lean` is frozen and stays as it was (AGENTS.md §2 rule 1). Astra's first review
(`items/MARKOV/reviews/MARKOV_2026-10-31/REVIEW.md`, F1, blocking) found that its clause
`ResistanceAttained` quantifies over every real `σ`, while Bel13 p. 2 introduces `σ` as "an initial
probability distribution". The block adds no claim for signed or unnormalized `σ`.

This file gives the new reading (R16 in `ITEM.md`): `ResistanceAttained2` keeps Belovs's domain, and
`Statement2` is `Statement` with that one clause replaced. Every other clause is unchanged. The stronger
clause remains a proved fact (`resistanceAttained`), no longer part of the target.
`QCertBench.MARKOV.Main` states `statement2 : Statement2`.
-/

namespace QCertBench.MARKOV

open Matrix MeasureTheory

universe u v

/-- Bel13 p. 2: `R_{σ,M}` is a minimum, for every initial probability distribution `σ` and every
non-empty `M`. -/
def ResistanceAttained2 : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nontrivial V] (w : V → V → ℝ), IsWeightedGraph w →
    ∀ (σ : V → ℝ) (M : Finset V), M.Nonempty → (∀ u, 0 ≤ σ u) → ∑ u, σ u = 1 →
      IsLeast (energy w '' {p | IsFlow w σ M p}) (effRes w σ M)

/-- The target of item `MARKOV`, since the first review. -/
def Statement2 : Prop :=
  ReversibleSearch.{u, v} ∧ Proposition1.{u, v} ∧ WalkFacts.{u} ∧ ResistanceAttained2.{u} ∧
    AverageForm.{u, v} ∧ Commute.{u, v} ∧ AverageHitting.{u, v}

end QCertBench.MARKOV
