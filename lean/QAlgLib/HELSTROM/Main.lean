import QAlgLib.HELSTROM.Discrimination

/-!
# HELSTROM: main theorem

`QAlgLib.HELSTROM.statement` proves the item's frozen statement: TQI (2.201), TQI Theorem 3.4
(Holevo–Helstrom), the block's equal-prior form, tensor powers and the block's `n`-copy form.
-/

namespace QAlgLib.HELSTROM

/-- **Item `HELSTROM`.** -/
theorem statement : Statement :=
  ⟨probabilities_claim, holevoHelstrom_claim, equalPriors_claim, tensorPowers_claim, nCopies_claim⟩

end QAlgLib.HELSTROM
