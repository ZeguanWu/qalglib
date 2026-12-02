import QCertBench.VTAAPORT.Main2
import QCertBench.VTAAPORT.Statement3

/-!
# Main theorem, version 3: `QCertBench.VTAAPORT.Statement3`

The algorithm of version 2, `vtaa2 t`, uses the public `t` only (`Algorithm2.lean`), so it can be
chosen before `τ`. `vtaa2_spec` (`Main2.lean`) gives its four conclusions for every `τ` and `U`,
with `C = 10^13` and `κ = 4`.
-/

namespace QCertBench.VTAAPORT

noncomputable section

/-- **VTAA, version 3** (CKS17 Theorem 21, the algorithm chosen before the upper bound `τ` on
`t_avg`). -/
theorem statement3 : Statement3 := by
  refine ⟨10 ^ 13, 4, by norm_num, ?_⟩
  intro W _ _ _ m t ht
  exact ⟨vtaa2 t, fun τ => vtaa2_spec W m t τ ht⟩

end

end QCertBench.VTAAPORT
