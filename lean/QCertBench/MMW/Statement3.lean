import QCertBench.MMW.Statement2

/-!
# MMW: the target given Golden–Thompson (statement 3)

Item `MMW` (`items/MMW/ITEM.md`, reading choice R17), library block `mmw` (family SDP).

Astra's second review (2026-11-12, finding B1) found that two claims of the frozen `Statement2`,
`AGGWTheorem2` and `AGGWTheorem5`, are reconstructions: AGGW17 quotes its Theorems 2 and 5 from Arora–Kale's
journal version without proof, that version was not read, and Kale07 proves only the sign-split first-order
bound. The coordinating session took option B, with the owner's words "We do not try to prove things by
ourselves": these two results are **not claimed** (AGENTS.md §2 rule 5). Their derivation stays in the
repository as a recorded derivation (`Regret.aggw_theorem2`, `Runs.aggwTheorem5`, `Main2.statement2`), outside
the target.

`Statement2.lean` stays frozen (rule 1). This file states the target given the flagged Golden–Thompson
inequality: the four claims of `Statement2` whose proofs follow read source proofs. Nothing here is new: each
conjunct is the frozen definition in `Statement2.lean`.

* `KaleTheorem10`, `KaleCorollary3` (Kale07 (3.1)–(3.3), printed pp. 24–25);
* `BSLemma7` (BS16 (21), p. 11; Kale07's proof with BS16's rate, R13);
* `BSTheorem8` (BS16 p. 11, its proof pp. 11–12, as the proof supports it: R14).

`QCertBench.MMW.Main3` proves `statement3 : GoldenThompson → Statement3`; the flagged inequality
(`QCertBench.FLAGGED.GoldenThompson`, "proof not found yet", owner decision 2026-11-12) is an explicit
hypothesis, never an axiom.
-/

namespace QCertBench.MMW

universe u v

/-- **MMW statement 3**: the four claims of `Statement2` in the target (`ITEM.md`, R17).
`QCertBench.MMW.Main3` proves `statement3 : GoldenThompson → Statement3`. -/
def Statement3 : Prop :=
  KaleTheorem10.{u} ∧ KaleCorollary3.{u} ∧ BSLemma7.{u} ∧ BSTheorem8.{u, v}

end QCertBench.MMW
