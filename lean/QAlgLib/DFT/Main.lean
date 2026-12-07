import QAlgLib.DFT.Proof

/-!
# DFT: main theorem

`statement : Statement`, the item's main theorem (de Wolf arXiv:1907.09415v6 §4.1, §4.4;
Dervovic et al. arXiv:1802.08227v1 Eqs. (6)–(7)).
-/

namespace QAlgLib.DFT

theorem statement : Statement :=
  ⟨entryMagnitude, twoIsHadamard, columnsOrthonormal, unitary, inverse, vectorTransform,
    quantumOperation⟩

end QAlgLib.DFT
