import QAlgLib.CTMODEL.Gates
import QAlgLib.CTMODEL.Ancilla

/-!
# CTMODEL: the main theorem

`statement : Statement` proves the frozen statement of item `CTMODEL` (library block `ctmodel`,
the Clifford+T circuit model of family USYN):
* `Compose.lean`: programs are unitary (`programUnitary_claim`), exact implementation is error
  zero (`exactIsZeroError_claim`), padding is `V ⊗ I` (`padTensor_claim`), composition with errors
  adding (`composition_claim`, `tanLemma21_claim`, `liuComposition_claim`,
  `programComposition_claim`) and relabeling (`relabel_claim`);
* `Basic.lean`: the error in coordinates (`pointwise_form`);
* `Ancilla.lean`: counting ancillas, issue USYN-10 (`ancillaCount_claim`);
* `Gates.lean`: Clifford words, permutations, Toffoli, controlled-`H` and controlled-`T`, issue
  USYN-12 (`cliffordWords_claim`, `permutations_claim`, `toffoliExact_claim`,
  `controlledH_claim`, `controlledT_claim`).
-/

namespace QAlgLib.CTMODEL

theorem pointwiseForm_claim : PointwiseForm :=
  fun _ _ V U ε => pointwise_form V U ε

/-- **The statement of item `CTMODEL`**. -/
theorem statement : Statement :=
  ⟨programUnitary_claim, pointwiseForm_claim, exactIsZeroError_claim, ancillaCount_claim,
    padTensor_claim, composition_claim, tanLemma21_claim, liuComposition_claim,
    programComposition_claim, cliffordWords_claim, permutations_claim, toffoliExact_claim,
    controlledH_claim, controlledT_claim, relabel_claim⟩

end QAlgLib.CTMODEL
