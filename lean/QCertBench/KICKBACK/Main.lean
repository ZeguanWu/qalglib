import QCertBench.KICKBACK.Claims

/-!
# KICKBACK: main theorem

`statement` is the theorem of item `KICKBACK`: the conjunction of the claims of
`QCertBench.KICKBACK.Statement`, proved in `QCertBench.KICKBACK.Basic` (`CondOpModel`) and
`QCertBench.KICKBACK.Claims` (the others).
-/

namespace QCertBench.KICKBACK

theorem statement : Statement :=
  ⟨kickback, kickback_pow, interference, condOp_model, kickback_family, bit_oracle_kickback⟩

end QCertBench.KICKBACK
