import QCertBench.PWGIBBS.Median

/-!
# PWGIBBS: main theorem

`statement` is the theorem of item `PWGIBBS`: the frozen `Statement` (`Statement.lean`; SHA-256 in
`items/PWGIBBS/FROZEN.sha256`). The proofs:
* `Spectral.lean`: `e^{cH} = V diag(e^{cE}) V*` from an orthonormal eigenbasis (Mathlib's
  `Matrix.exp_conj`, `Matrix.exp_diagonal`), hence `Z(β) = ∑_a e^{−βE_a}`, `ρ(β)`, `U` (`spectral`);
* `Partition.lean`: Eq. (2), `F_k`, the schedule and `O(ε)` with `C = 16` (`eq2`, `fkExpect`,
  `schedule`, `relErr`);
* `States.lean`, `Rotation.lean`: Eq. (3) as a purification (`marked_spec`), Eqs. (4), (5), (7)
  (`rotation`), with CROT's rotation and KICKBACK's `condOp`;
* `QPEStage.lean`: QPE's `coherent`, `geo_exact`, `norm_geo_of_ne` and `amplified` for `qpeMark`,
  `ideal`, `fejer`, `window`;
* `Median.lean`: the runs by induction with QPE's `coherent` (`runs_eq`), the median bound by a union
  bound (`medianTail`), `⟨bad|bad⟩` (`badWeight`), and the uses of `U` from QPE's `cost` (`uses`).
-/

namespace QCertBench.PWGIBBS

theorem statement : Statement :=
  ⟨spectral, eq2, fkExpect, schedule, relErr, marked_spec, qpeMark, rotation, ideal, fejer, window,
    medianTail, runs_eq, badWeight, uses⟩

end QCertBench.PWGIBBS
