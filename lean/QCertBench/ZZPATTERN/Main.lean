import QCertBench.ZZPATTERN.Rest

/-!
# ZZPATTERN: the statement, proved

`statement : Statement` for item `ZZPATTERN` (`items/ZZPATTERN/ITEM.md`, block `zzpattern`), with one
theorem per part: `twoSite` (LQRSS22 SM §I.A), `threeSite` (§I.B), `rounds`, `counts` and `eulerLeg`
((S8)).
-/

namespace QCertBench.ZZPATTERN

/-- **The statement of item `ZZPATTERN`.** -/
theorem statement : Statement :=
  ⟨twoSite, threeSite, rounds, counts, eulerLeg⟩

end QCertBench.ZZPATTERN
