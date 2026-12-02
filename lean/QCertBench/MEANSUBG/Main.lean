import QCertBench.MEANSUBG.Est6

/-!
# MEANSUBG: main theorem

`statement : Statement`, the item's main theorem: Kothari and O'Donnell's `O(n)` mean estimator
under a known standard-deviation bound (arXiv:2208.07544v1 §4.1, Lemmas 4.2, 4.3 and 4.6, Problems
2, 3 and 6), with the median of repeated runs from Theorem 1.1's parenthetical, on item KODIST's
Theorem 1.3 and code access model, item MEDIAN's powering lemma, and the adaptive model `ADAPTIVE`.
-/

namespace QCertBench.MEANSUBG

theorem statement : Statement :=
  ⟨problem2, problem3, problem6, medianBoost⟩

end QCertBench.MEANSUBG
