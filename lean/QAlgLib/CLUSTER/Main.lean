import QAlgLib.CLUSTER.Flips

/-!
# CLUSTER: the main theorem

`statement : Statement` assembles the seven claims of item `CLUSTER` (RBB03 §I A):

* `Lattice` (`QAlgLib.CLUSTER.Lattice`): the printed `γ_1, γ_2, γ_3`, lattice neighbours at
  `ℓ¹` distance `1`, the cluster's graph, the pairs of Eq. (5) and the edges of Eq. (22).
* `Entangler`, `Conjugations` (`QAlgLib.CLUSTER.Gates`): Eqs. (5)–(6) and (8)–(10).
* `ClusterStabilizer`, `Uniqueness`, `PhaseFlips`, `GraphBasisBridge`
  (`QAlgLib.CLUSTER.Flips`): Eqs. (2), (7), (11), (12); uniqueness up to a global phase
  (pp. 2–3); Eqs. (13)–(14); the bits `κ` as GRAPHBASIS's labels.

The proof uses the accepted theorems of GRAPHSTATE (`corrOp_graphState`, `norm_graphState`,
`czProd_toggle`, `cz_conj_corrOp_*`, `corrOp_eq_source`) and GRAPHBASIS (`graphStateBasis`,
`eigenvalues`, `jointEigenspaces`, `graphONB'`, `corrOp_mul_onSet`, `onSite_Z_(anti)commute`) by
name.
-/

namespace QAlgLib.CLUSTER

universe u

/-- **The theorem of item `CLUSTER`.** -/
theorem statement : Statement.{u} :=
  ⟨lattice_claim, entangler_claim, conjugations_claim, clusterStabilizer_claim, uniqueness_claim,
    phaseFlips_claim, bridge_claim⟩

end QAlgLib.CLUSTER
