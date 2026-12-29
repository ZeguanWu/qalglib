import QAlgLib.MATCONC.Main
import QAlgLib.MATCONC2.StatementB1

/-!
# MATCONC2: the part of Appendix B1 proved in this item

`Liu26` (arXiv:2610.18589v1) Appendix B1 states three facts; `StatementB1.lean` freezes them.

* **Fact 2** (matrix Rademacher series) is the inequality of item MATCONC, so `rademacherSeries` reuses
  that item's main theorem `MATCONC.lemmaII4` (Tropp, arXiv:1501.01571, Theorem 4.1.1).
* **Fact 1** (Hanson–Wright, Rudelson–Vershynin, arXiv:1306.2872v3, Theorem 1.1) and **Fact 3**
  (decoupling, de la Peña–Montgomery-Smith, arXiv:math/9309211) are not proved in this item: with them
  the item would clearly pass the 2500-line size of a combined item. `items/MATCONC2/ITEM.md` records the
  proof routes read from the cited papers. So `StatementB1` as a whole is not proved here.
-/

namespace QAlgLib.MATCONC2

universe u₁ u₂ u₃ u₄

/-- **`Liu26` Fact 2**, the matrix Rademacher series: item MATCONC's Lemma II.4. -/
theorem rademacherSeries : RademacherSeries.{u₁, u₂, u₃, u₄} :=
  MATCONC.lemmaII4

end QAlgLib.MATCONC2
