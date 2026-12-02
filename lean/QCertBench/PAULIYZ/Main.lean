import QCertBench.PAULIYZ.XMeas
import QCertBench.PAULIYZ.Statement

/-!
# PAULIYZ (with PAULIX): the main theorem

`statement : Statement`: HEB04 (arXiv:quant-ph/0307130v7) Proposition 1 with HDERVB06
(arXiv:quant-ph/0602096v1) Proposition 7: the `σ_z` and `σ_y` rules (`pauliYZ`, block `pauliyz`) and the
`σ_x` rule (`pauliX`, block `paulix`).
-/

namespace QCertBench.PAULIYZ

universe u

theorem zRule : ZRule.{u} := fun _ _ _ G _ a s => zRule_apply G a s

theorem yRule : YRule.{u} := fun _ _ _ G _ a s => yRule_apply G a s

theorem yzMeasurement : YZMeasurement.{u} := fun _ _ _ G _ a =>
  ⟨isProjMeas_pauliMeas a 3, isProjMeas_pauliMeas a 2, fun s => zMeasurement G a s,
    fun s => yMeasurement G a s⟩

/-- **The claim of block `pauliyz`.** -/
theorem pauliYZ : PauliYZ.{u} :=
  ⟨zRule, yRule, yzMeasurement⟩

theorem xRule : XRule.{u} := fun _ _ _ G _ _ _ h s => ⟨xRule_apply G h s, xRule_heb37 G h s⟩

theorem xGraphForm : XGraphForm.{u} := fun _ _ _ G _ _ _ h => xGraph_eq_heb37 G h

theorem xIsolated : XIsolated.{u} := fun _ _ _ G _ a hiso => xIsolated_apply G a hiso

theorem xMeasurement : XMeasurement.{u} := fun _ _ _ G _ a => xMeasurement_apply G a

/-- **The claim of block `paulix`.** -/
theorem pauliX : PauliX.{u} :=
  ⟨xRule, xGraphForm, xIsolated, xMeasurement⟩

/-- **The combined item's statement**: one claim per block. -/
theorem statement : Statement.{u} :=
  ⟨pauliYZ, pauliX⟩

end QCertBench.PAULIYZ
