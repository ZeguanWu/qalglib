import QCertBench.AE.Median

/-!
# AE: main theorem

`statement : Statement`, the item's main theorem: BHMT (arXiv:quant-ph/0005055v1) Theorem 12 for
every `M > 0` as an operator and for `M = 2^m` as a program of AA's query model, with Lemma 7,
Eqs. (3)–(6) and (14), the displays of its proof and the cases `a = 0` and `a = 1`, and the median of
repeated runs (Montanaro arXiv:1504.06987v3, with MEDIAN's Lemma 1).
-/

namespace QCertBench.AE

theorem statement : Statement :=
  ⟨lemma7, eigenphases, lambda14, firstMeasurement, proofDisplays, mirror_claim, degenerate,
    theorem12, registerProgram, medianBoost⟩

end QCertBench.AE
