import QCertBench.DFT.Proof

/-!
# DFT: main theorem

`statement : Statement`, the item's main theorem (de Wolf arXiv:1907.09415v6 §4.1, §4.4;
Dervovic et al. arXiv:1802.08227v1 Eqs. (6)–(7)).
-/

namespace QCertBench.DFT

theorem statement : Statement :=
  ⟨entryMagnitude, twoIsHadamard, columnsOrthonormal, unitary, inverse, vectorTransform,
    quantumOperation⟩

end QCertBench.DFT
