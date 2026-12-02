import QCertBench.TRACEDIST.Pure

/-!
# TRACEDIST: main theorem

`statement : Statement`: the trace norm and the trace distance, after Watrous (`TQI`) §1.1.3
(1.181), (1.184)–(1.186) and Nielsen–Chuang (`NC`, 10th Anniversary Edition) (9.11),
(9.97)–(9.99). The claims `TraceNorm` and `Hermitian` are proved in
`QCertBench.TRACEDIST.Basic`, and `PureStates` in `QCertBench.TRACEDIST.Pure`.
-/

namespace QCertBench.TRACEDIST

/-- The statement of item `TRACEDIST`. -/
theorem statement : Statement :=
  ⟨traceNorm_claim, hermitian_claim, pureStates_claim⟩

end QCertBench.TRACEDIST
