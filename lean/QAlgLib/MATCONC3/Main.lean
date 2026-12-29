import QAlgLib.MATCONC3.HansonWright
import QAlgLib.MATCONC3.Decoupling
import QAlgLib.MATCONC2.PartB1

/-!
# MATCONC3: the three facts of Liu et al. Appendix B1

`Liu26` (arXiv:2610.18589v1) Appendix B1 (p. 15) states three facts, frozen by item MATCONC2 in
`MATCONC2/StatementB1.lean` as the structure `MATCONC2.StatementB1`:
* Fact 1, Hanson–Wright for signs: `hansonWright` (this item, `c = 1/64`);
* Fact 2, the matrix Rademacher series: `MATCONC2.rademacherSeries` (item MATCONC2, which reuses
  item MATCONC's Lemma II.4);
* Fact 3, decoupling: `decoupling` (this item, `C = 978`).
-/

namespace QAlgLib.MATCONC3

universe u₁ u₂ u₃ u₄

/-- **`Liu26` Appendix B1, Facts 1–3** (`MATCONC2.StatementB1`). -/
theorem statementB1 : MATCONC2.StatementB1.{u₁, u₂, u₃, u₄} :=
  ⟨hansonWright, MATCONC2.rademacherSeries, decoupling⟩

end QAlgLib.MATCONC3
