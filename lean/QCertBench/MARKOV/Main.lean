import QCertBench.MARKOV.Search
import QCertBench.MARKOV.Electric
import QCertBench.MARKOV.Statement2

/-!
# MARKOV: the main theorem

`QCertBench.MARKOV.statement2` proves the frozen target `Statement2` (`Statement2.lean`).
`QCertBench.MARKOV.statement` proves the first frozen `Statement`, whose clause `ResistanceAttained` is
wider than the source (R16 in `items/MARKOV/ITEM.md`); it stays as a proved fact, not as the target.
-/

namespace QCertBench.MARKOV

universe u v

/-- The first frozen statement: not the target since the first review. -/
theorem statement : Statement.{u, v} :=
  ⟨reversibleSearch, proposition1, walkFacts, resistanceAttained, averageForm, commute,
    averageHitting⟩

/-- **Bel13 p. 2:** `R_{σ,M}` is a minimum, for an initial probability distribution `σ`. -/
theorem resistanceAttained2 : ResistanceAttained2.{u} :=
  fun V _ _ _ w hw σ M hM _ _ => resistanceAttained V w hw σ M hM

/-- **Item `MARKOV`**: MNRS Proposition 1 in its printed form and for reversible chains, and Bel13
Theorem 1 with the facts of its first paragraph. -/
theorem statement2 : Statement2.{u, v} :=
  ⟨reversibleSearch, proposition1, walkFacts, resistanceAttained2, averageForm, commute,
    averageHitting⟩

end QCertBench.MARKOV
