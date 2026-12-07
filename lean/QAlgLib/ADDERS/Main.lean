import QAlgLib.ADDERS.Claims

/-!
# ADDERS: main theorem

`statement` is the theorem of item `ADDERS`: the conjunction of the claims of
`QAlgLib.ADDERS.Statement`, proved in `QAlgLib.ADDERS.Basic` (`CarrySum`),
`QAlgLib.ADDERS.Plain` (`PlainAdder`, `PlainAdderWrap`, `Subtractor`) and
`QAlgLib.ADDERS.Claims` (`ModularAdder`, `GateSet`, and `LinearSize` with `C = 46`).
-/

namespace QAlgLib.ADDERS

theorem statement : Statement :=
  ⟨carry_sum, plain_adder, plain_adder_wrap, subtractor_claim, modular_adder, gate_set,
    linear_size⟩

end QAlgLib.ADDERS
