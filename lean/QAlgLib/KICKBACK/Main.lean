import QAlgLib.KICKBACK.Claims

/-!
# KICKBACK: main theorem

`statement` is the theorem of item `KICKBACK`: the conjunction of the claims of
`QAlgLib.KICKBACK.Statement`, proved in `QAlgLib.KICKBACK.Basic` (`CondOpModel`) and
`QAlgLib.KICKBACK.Claims` (the others).
-/

namespace QAlgLib.KICKBACK

theorem statement : Statement :=
  ⟨kickback, kickback_pow, interference, condOp_model, kickback_family, bit_oracle_kickback⟩

end QAlgLib.KICKBACK
