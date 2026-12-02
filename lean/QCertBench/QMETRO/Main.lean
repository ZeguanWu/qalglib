import QCertBench.QMETRO.Scalars
import QCertBench.QMETRO.Accept
import QCertBench.QMETRO.Reject
import QCertBench.QMETRO.Error

/-!
# QMETRO: main theorem

`statement` is the theorem of item `QMETRO`: the conjunction of the claims of
`QCertBench.QMETRO.Statement`. They are proved in:
- `QCertBench.QMETRO.Scalars`: `MetropolisIdentity`, `FailureBound`;
- `QCertBench.QMETRO.Accept`: `AcceptBalance`;
- `QCertBench.QMETRO.Reject`: `RejectZeroBalance`;
- `QCertBench.QMETRO.Error`: `ErrorBound`.
-/

namespace QCertBench.QMETRO

theorem statement : Statement :=
  ⟨metropolisIdentity, acceptBalance, rejectZeroBalance, errorBound, failureBound⟩

end QCertBench.QMETRO
