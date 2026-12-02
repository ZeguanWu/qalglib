import QCertBench.GRAPHSTATE.Stabilizer

/-!
# GRAPHSTATE: the main theorem

`statement : Statement`, the frozen statement of `QCertBench.GRAPHSTATE.Statement`.

For later MBQC items (see `items/GRAPHSTATE/ITEM.md`, "Lean"):
* `Gate`: `plus_eq`, `norm_plus`, `act_X_plus`; `czMat_eq` (`ctrl (phase π) = diag(1,1,1,-1)`),
  `cz_eq_place`, `cz_eq_proj` (Eq. (22)), `czSign`, `cz_eq_diag`, `cz_mul_self`,
  `cz_conjTranspose`, `cz_commute`.
* `Conj`: `cz_conj_corrOp_left`, `cz_conj_corrOp_right` (Eqs. (25)–(26)), `cz_conj_corrOp_other`,
  `cz_conj_corrOp_toggle`; for any Pauli string, `cz_conj_toggleAt`, `cz_conj_fix`; labels
  `corrLabel_self`, `corrLabel_of_ne`, `toggle_adj`.
* `Graph`: `czProd_eq_diag`, `graphState_apply` (closed form), `norm_graphState`,
  `czProd_toggle`, `graphState_toggle`, `corrOp_graphState` (`K_a |G⟩ = |G⟩`).
* `Stabilizer`: `coe_corrPauli`, `corrPauli_independent`, `card_graphStabilizer`,
  `unique_relabel`, `graphStabilizer_eq`, `eq_smul_graphState`, `corrOp_eq_source`,
  `corrOp_commute`.
* `Basic` (namespace `QCertBench.GRAPHSTATE.VLocal`): entries of VREG's `vact`, `siteProd`,
  `onSite`, `vPauli`, `relabel`, `relabelOp`, proved here because VREG's proofs were not on this
  branch.
-/

namespace QCertBench.GRAPHSTATE

universe u

/-- The theorem of item `GRAPHSTATE`. -/
theorem statement : Statement.{u} :=
  ⟨plusState, phaseGate, graphStates, correlationOperators, edgeConjugation,
    graphStateStabilized, stabilizerGroup⟩

end QCertBench.GRAPHSTATE
