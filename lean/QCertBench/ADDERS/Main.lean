import QCertBench.ADDERS.Claims

/-!
# ADDERS: main theorem

`statement` is the theorem of item `ADDERS`: the conjunction of the claims of
`QCertBench.ADDERS.Statement`, proved in `QCertBench.ADDERS.Basic` (`CarrySum`),
`QCertBench.ADDERS.Plain` (`PlainAdder`, `PlainAdderWrap`, `Subtractor`) and
`QCertBench.ADDERS.Claims` (`ModularAdder`, `GateSet`, and `LinearSize` with `C = 46`).
-/

namespace QCertBench.ADDERS

theorem statement : Statement :=
  ⟨carry_sum, plain_adder, plain_adder_wrap, subtractor_claim, modular_adder, gate_set,
    linear_size⟩

end QCertBench.ADDERS
