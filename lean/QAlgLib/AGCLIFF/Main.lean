import QAlgLib.AGCLIFF.Count

/-!
# AGCLIFF: the claims

Item `AGCLIFF` (`items/AGCLIFF/ITEM.md`). All the claims of `Statement` are proved:

* `Lemma5`: AG04 Lemma 5 (`QAlgLib.AGCLIFF.Lemma5`, the module of that name);
* `AllStates`: the sentence before Lemma 5 (same module);
* `CircuitCount`, the target (AG04's count, p. 10, in its upper half), `CliffordUnitaryCount`, item
  `GKWLOWER`'s `CliffordCount` and `Theorem_4_3_restricted`: routine consequences
  (`QAlgLib.AGCLIFF.Count`).
-/

namespace QAlgLib.AGCLIFF

/-- **The claims of item `AGCLIFF`.** -/
theorem statement : Statement :=
  ⟨lemma5, allStates, circuitCount, cliffordUnitaryCount, cliffordCount, theorem_4_3_restricted⟩

end QAlgLib.AGCLIFF
