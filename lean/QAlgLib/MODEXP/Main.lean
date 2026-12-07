import QAlgLib.MODEXP.Claims

/-!
# MODEXP: main theorem

`statement` is the theorem of item `MODEXP`: the conjunction of the claims of
`QAlgLib.MODEXP.Statement`, proved in `QAlgLib.MODEXP.Claims` from `act_ctrlMultOn`
(`QAlgLib.MODEXP.Mult`), `act_stageOn` and `act_expOn` (`QAlgLib.MODEXP.Exp`).
-/

namespace QAlgLib.MODEXP

theorem statement : Statement :=
  ⟨inverse_exists, ctrl_mult, stage_claim, mod_exp, mod_exp_zero, superposition, gate_set_claim,
    qubit_count, exact_size, cubic_size⟩

end QAlgLib.MODEXP
