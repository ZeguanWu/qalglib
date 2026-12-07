import QAlgLib.BELINCOMB.Basic

/-!
# BELINCOMB: the main theorem

`statement : Statement` for item `BELINCOMB` (`items/BELINCOMB/ITEM.md`): GSLW (arXiv:1806.01838v1)
Lemma 52 with the error its proof gives, the first equality of its proof, and its use counts.
-/

namespace QAlgLib.BELINCOMB

/-- The statement of item `BELINCOMB`. -/
theorem statement : Statement :=
  ⟨lemma52, blockIdentity, singleUse⟩

end QAlgLib.BELINCOMB
