import QCertBench.QUNIONBOUND.Mixed

/-!
# QUNIONBOUND: main theorem

`statement` is the theorem of item `QUNIONBOUND`: the conjunction of the claims of
`QCertBench.QUNIONBOUND.Statement`. The proof modules:

* `Pure`: projector algebra, Gao's (10), Lemma 1 (`lemma1_vec`, and `lemma1` as printed), and (1-a)
  for pure states (`dist_seq`);
* `Chain`: (13), Lemma 2 for `1 ≤ k ≤ N − 1` (`lemma2_real`, Appendix A completed by Cauchy–Schwarz),
  Appendix B (`appB`), (16), and (1-b) for pure states (`chain`, `prob_lower`, `probB_pure`);
* `Mixed`: purification on qubits, `Q_i = P_i ⊗ I`, the monotonicity of the trace norm under
  partial trace (item FVDG), and a coordinate isometry for any finite `ι`.
-/

namespace QCertBench.QUNIONBOUND

/-- The theorem of item `QUNIONBOUND`. -/
theorem statement : Statement :=
  ⟨theorem1a, theorem1aDist, theorem1b⟩

end QCertBench.QUNIONBOUND
