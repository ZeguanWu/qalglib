import QCertBench.QFT.Circuit

/-!
# QFT: main theorem

`statement : Statement`, the item's main theorem: the product representation and the QFT circuit
(de Wolf arXiv:1907.09415v6 §4.4–4.5 and Figure 4.1; Cleve et al. arXiv:quant-ph/9708016v1 §4;
the gate counts of Coppersmith arXiv:quant-ph/0201067v1 p. 4 and Barenco et al.
arXiv:quant-ph/9601018v1 p. 4).
-/

namespace QCertBench.QFT

theorem statement : Statement :=
  ⟨labels, qubitForm, product, circuitClaim, inverseCircuit⟩

end QCertBench.QFT
