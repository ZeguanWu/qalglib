import QCertBench.OPENGRAPH.Odd
import QCertBench.OPENGRAPH.Patterns
import QCertBench.OPENGRAPH.Stab

/-!
# OPENGRAPH: the main theorem

`statement : Statement`, the frozen statement of `QCertBench.OPENGRAPH.Statement`.

For later MBQC items (see `items/OPENGRAPH/ITEM.md`, "Lean"):
* `Odd`: `mem_oddNbhd`, `mem_oddNbhd_iff_odd`, `oddNbhd_empty`, `oddNbhd_singleton`,
  `oddNbhd_symmDiff`.
* `Planes`: `orthonormal_ketTP`, `ketbra_ketTP` (Bloch form), `norm_ketTP`, `isProjMeas_ketTP`,
  `ketPlane_eq`, `ketPlane_XY` (`= ketPM`), `act_ketbra`, `ketTP_add_int_mul_two_pi`,
  `ketTP_xy_add_int`, entries `ketTP0_at0` … `ketTP1_at1`, one-qubit helpers `state1_ext`,
  `op1_ext`, `inner_state1`.
* `Prep`: `prepPlus_apply`, `prepPlus_add`, `prepPlus_smul`, `inner_prepPlus`, `entPrep_add_smul`,
  `inner_entPrep`, `entPrep_of_empty`, `czProd_mem_unitaryGroup`, `inner_vact_of_mem`,
  `vPauli_prepPlus` (`X` on non-inputs fixes `N_{I^c} ψ`), `eq1_fails_on_input`.
* `Stab`: `corrOp_entPrep` (BKMP07 Eq. (1)).
* `Patterns`: `mem_edgesIn`, `edgesIn_append`, `underlying_adj`, `underlying_adj_iff`,
  `underlying_mem_I`, `underlying_mem_O`, `underlying_forget`, `underlying_onSpace`;
  `OpenGraph.mem_edgePairs`, `OpenGraph.edgesIn_entCmds`, `OpenGraph.prod_cz_edgePairs`,
  `OpenGraph.prepCmds_filterMap`, `OpenGraph.edgesIn_prepCmds`.
-/

namespace QCertBench.OPENGRAPH

universe u

/-- The theorem of item `OPENGRAPH`. -/
theorem statement : Statement.{u} :=
  ⟨oddNeighbourhood, planeBases, planeObservables, xyPlane, planeAngles, entanglingMap,
    stabilizerEq1, underlyingOpenGraph, openGraphPatterns⟩

end QCertBench.OPENGRAPH
