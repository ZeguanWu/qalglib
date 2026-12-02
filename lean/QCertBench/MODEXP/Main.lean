import QCertBench.MODEXP.Claims

/-!
# MODEXP: main theorem

`statement` is the theorem of item `MODEXP`: the conjunction of the claims of
`QCertBench.MODEXP.Statement`, proved in `QCertBench.MODEXP.Claims` from `act_ctrlMultOn`
(`QCertBench.MODEXP.Mult`), `act_stageOn` and `act_expOn` (`QCertBench.MODEXP.Exp`).
-/

namespace QCertBench.MODEXP

theorem statement : Statement :=
  ⟨inverse_exists, ctrl_mult, stage_claim, mod_exp, mod_exp_zero, superposition, gate_set_claim,
    qubit_count, exact_size, cubic_size⟩

end QCertBench.MODEXP
