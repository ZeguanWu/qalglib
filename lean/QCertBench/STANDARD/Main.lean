import QCertBench.STANDARD.EMC

/-!
# STANDARD: the main theorem

`statement : Statement`, DKP07 Theorems 2 and 3, from `Termination.lean` (the measure and the
finitely many successors), `Newman.lean` and `Confluence.lean` (the unique standard pattern) and
`EMC.lean` (its EMC form).
-/

namespace QCertBench.STANDARD

universe u

/-- **Theorem 2.** -/
theorem termination : Termination.{u} := fun _ _ =>
  ⟨wellFounded_rewrites, fun P => (finite_rewritesStar P).subset fun _ h => h.1⟩

/-- **Theorem 3, the unique standard pattern.** -/
theorem uniqueStandard : UniqueStandard.{u} := fun _ _ P =>
  existsUnique_normal wellFounded_rewrites (newman wellFounded_rewrites localConf_rewrites) P

/-- **Theorem 3, the EMC form.** -/
theorem emcForm : EMCForm.{u} := fun _ _ _ _ hD hN hX h hstd => emcForm_of hD hN hX h hstd

/-- **The statement of item `STANDARD`.** -/
theorem statement : Statement.{u} :=
  ⟨termination, uniqueStandard, emcForm⟩

end QCertBench.STANDARD
