import QAlgLib.DUHAMEL.Variation

/-!
# DUHAMEL: main theorem

`statement` is the theorem of item `DUHAMEL`: LL Proposition 1.13, Eqs. (1.69)–(1.71), proved as
`prop113` in `QAlgLib.DUHAMEL.Variation`.
-/

namespace QAlgLib.DUHAMEL

theorem statement (ι : Type*) [Fintype ι] [DecidableEq ι] : Statement ι :=
  prop113 ι

end QAlgLib.DUHAMEL
