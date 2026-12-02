import QCertBench.VREG.Bridge

/-!
# VREG: main theorem

`statement : Statement`: qubit registers indexed by a finite vertex set (block `vreg`, HEB04
§II.B, HDERVB06 §1.2, DKP07 §2.2, §3.1), with the bridge to CIRCUIT, PAULI and DENSITY. The
claims are proved in `QCertBench.VREG.Basic` (`Register`, `FinRegisters`, `Relabel`,
`RelabelFunctor`, `CircuitBridge`), `QCertBench.VREG.Sites` (`SiteOperators`, `SiteProducts`,
`ProductStates`), `QCertBench.VREG.Split` (`TensorSplit`, `Partition`, `PostMeasurement`,
`Splits`, `SplitOperators`) and `QCertBench.VREG.Bridge` (`DensityBridge`, `PartialTrace`,
`Invariance`).
-/

namespace QCertBench.VREG

universe u v w

/-- The statement of item `VREG`. -/
theorem statement : Statement.{u, v, w} :=
  ⟨register, siteOperators, siteProducts, productStates, tensorSplit, partition,
    partialTrace_claim, postMeasurement, splits, splitOperators, finRegisters, relabel_claim,
    relabelFunctor, circuitBridge, densityBridge, invariance⟩

end QCertBench.VREG
