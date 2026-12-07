import QAlgLib.QMETRO.Scalars
import QAlgLib.QMETRO.Accept
import QAlgLib.QMETRO.Reject
import QAlgLib.QMETRO.Error

/-!
# QMETRO: main theorem

`statement` is the theorem of item `QMETRO`: the conjunction of the claims of
`QAlgLib.QMETRO.Statement`. They are proved in:
- `QAlgLib.QMETRO.Scalars`: `MetropolisIdentity`, `FailureBound`;
- `QAlgLib.QMETRO.Accept`: `AcceptBalance`;
- `QAlgLib.QMETRO.Reject`: `RejectZeroBalance`;
- `QAlgLib.QMETRO.Error`: `ErrorBound`.
-/

namespace QAlgLib.QMETRO

theorem statement : Statement :=
  ⟨metropolisIdentity, acceptBalance, rejectZeroBalance, errorBound, failureBound⟩

end QAlgLib.QMETRO
