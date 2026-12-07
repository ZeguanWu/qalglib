import QAlgLib.VREG.Bridge

/-!
# VREG: main theorem

`statement : Statement`: qubit registers indexed by a finite vertex set (block `vreg`, HEB04
§II.B, HDERVB06 §1.2, DKP07 §2.2, §3.1), with the bridge to CIRCUIT, PAULI and DENSITY. The
claims are proved in `QAlgLib.VREG.Basic` (`Register`, `FinRegisters`, `Relabel`,
`RelabelFunctor`, `CircuitBridge`), `QAlgLib.VREG.Sites` (`SiteOperators`, `SiteProducts`,
`ProductStates`), `QAlgLib.VREG.Split` (`TensorSplit`, `Partition`, `PostMeasurement`,
`Splits`, `SplitOperators`) and `QAlgLib.VREG.Bridge` (`DensityBridge`, `PartialTrace`,
`Invariance`).
-/

namespace QAlgLib.VREG

universe u v w

/-- The statement of item `VREG`. -/
theorem statement : Statement.{u, v, w} :=
  ⟨register, siteOperators, siteProducts, productStates, tensorSplit, partition,
    partialTrace_claim, postMeasurement, splits, splitOperators, finRegisters, relabel_claim,
    relabelFunctor, circuitBridge, densityBridge, invariance⟩

end QAlgLib.VREG
