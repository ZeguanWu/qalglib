import QCertBench.AQFT.Formula
import QCertBench.AQFT.Entrywise
import QCertBench.AQFT.Counts
import QCertBench.AQFT.ErrorBound

/-!
# AQFT: main theorems

* `statement : Statement`, the item's main theorem: Coppersmith's approximate Fourier transform
  (arXiv:quant-ph/0201067v1, pp. 2–4) with the counts of Barenco et al.
  (arXiv:quant-ph/9601018v1, §2–3, Figure 2), on item QFT's circuit.
* `derived : Derived`, the block's operator-norm error and cost, which no source proves (de Wolf
  arXiv:1907.09415v6 Ch. 4 Exercise 4; Cleve–Watrous arXiv:quant-ph/0006004v1 p. 2): the item's
  derivation from item HYBRID's LL Eq. (1.68), not counted as a source theorem (`ITEM.md` R1 (b)).
-/

namespace QCertBench.AQFT

theorem statement : Statement :=
  ⟨construction, unitary, formula, extremes, entrywise, counts⟩

theorem derived : Derived :=
  ⟨perGate, totalError, cost⟩

end QCertBench.AQFT
