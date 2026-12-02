import QCertBench.KITAEVMBQC.Counts

/-!
# KITAEVMBQC: the statement, proved

`statement : Statement` for item `KITAEVMBQC` (`items/KITAEVMBQC/ITEM.md`, block `kitaevmbqc`, `N = 2`),
with one theorem per claim: `trotterProduct` (Eq. (2) as the Trotter product of `H_K`), `mbqcForm`
((S32)), `step` ((S37)–(S45)), `ladderThm` (`M` steps, MBS-9), `adaptive` (the rounds) and `counts`
(Table I, SM §V.A).
-/

namespace QCertBench.KITAEVMBQC

/-- **The statement of item `KITAEVMBQC`.** -/
theorem statement : Statement :=
  ⟨trotterProduct, mbqcForm, step, ladderThm, adaptive, counts⟩

end QCertBench.KITAEVMBQC
