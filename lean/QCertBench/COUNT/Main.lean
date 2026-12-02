import QCertBench.COUNT.Median

/-!
# COUNT: main theorem

`statement : Statement`, the item's main theorem. It covers BHT (arXiv:quant-ph/9805082v1)
Theorem 5 and Corollary 2 for BHT's `Count(F, P)`, with BHMT (arXiv:quant-ph/0005055v1) Theorem 13
completing the proof through Theorem 12 (item AE). It also covers the reduction to amplitude
estimation, the program for `P = 2^p` with its `P − 1` evaluations of `F`, and `Maj(k, Count)`
with the median (MEDIAN's Lemma 1).
-/

namespace QCertBench.COUNT

theorem statement : Statement :=
  ⟨reduction, theorem13, theorem5, corollary2, registerProgram, medianBoost⟩

end QCertBench.COUNT
