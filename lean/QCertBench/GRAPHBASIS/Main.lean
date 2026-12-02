import QCertBench.GRAPHBASIS.Projector
import QCertBench.GRAPHSTATE.Main

/-!
# GRAPHBASIS: the main theorem

`statement : Statement`, the frozen statement of `QCertBench.GRAPHBASIS.Statement`.

The facts about `|G⟩` that HDERVB06 proves before Proposition 3 come from GRAPHSTATE's theorem
`QCertBench.GRAPHSTATE.statement` (reading choice R10): `‖|G⟩‖ = 1` (`GraphStates`),
`K_a |G⟩ = |G⟩` (`GraphStateStabilized`, HDERVB06 Proposition 2) and `|𝒮| = 2^{|V|}`
(`StabilizerGroup`). The rest is proved in `Comm`, `Basis` and `Projector`.

For later MBQC items:
* `Comm`: `corrOp_mul_onSet` (`K_a σ_z^W = (-1)^{W_a} σ_z^W K_a`), `onSite_Z_commute`,
  `onSite_Z_anticommute`, `vPauli_conjTranspose`, `vPauli_mul_self`, `corrOp_conjTranspose`,
  `corrOp_mul_self`, `onSet_Z_conjTranspose`, `onSet_Z_mul_self`, `inner_vact_of_hermitian`,
  `inner_onSet_Z`, `siteProd_smul_factor`, `wSign_eq_ite`.
* `Basis`: `wSign_inj`, `inner_eq_zero_of_eigen` (any graph), `graphBasis_empty`; given `hn`, `hs`:
  `corrOp_graphBasis` (Eq. (29)), `inner_graphBasis`, `orthonormal_graphBasis`, `graphONB` and
  `coe_graphONB`, `norm_graphBasis`, `graphBasis_ne_zero`, `eq_smul_graphBasis`,
  `exists_eq_wSign`, `jointEigenspace_eq`.
* `Projector`: `coe_corrPauli'`, `act_ketbra_eq_inner`; given `hn`, `hs`, `hcard`:
  `act_corrPauli_relabel`, `act_mem_graphStabilizer`, `finite_graphStabilizer`,
  `finsum_graphStabilizer`, `act_sum_graphState`, `act_sum_graphBasis_of_ne`,
  `inner_sum_graphBasis` (Eq. (32)), `ketbra_eq_sum`, `ketbra_eq_sum_vertex` (Eq. (30)).
* Here: `graphState_norm`, `graphState_stab`, `graphStabilizer_card` (GRAPHSTATE's facts, for
  any graph), and `graphONB'` (the orthonormal basis with no hypotheses).
-/

namespace QCertBench.GRAPHBASIS

open QCertBench.VREG QCertBench.GRAPHSTATE

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `‖|G⟩‖ = 1` (GRAPHSTATE's `GraphStates`). -/
theorem graphState_norm : ‖graphState G‖ = 1 :=
  (QCertBench.GRAPHSTATE.statement.{u}.2.2.1 V).1 G

/-- `K_a |G⟩ = |G⟩` (GRAPHSTATE's `GraphStateStabilized`; HDERVB06 Proposition 2). -/
theorem graphState_stab : ∀ a, vact (corrOp G a) (graphState G) = graphState G :=
  (QCertBench.GRAPHSTATE.statement.{u}.2.2.2.2.2.1 V G).1

/-- `|𝒮| = 2^{|V|}` (GRAPHSTATE's `StabilizerGroup`). -/
theorem graphStabilizer_card {n : ℕ} (e : V ≃ Fin n) :
    Nat.card (graphStabilizer G e) = 2 ^ Fintype.card V :=
  (QCertBench.GRAPHSTATE.statement.{u}.2.2.2.2.2.2 V G n e).2.2.2.2.2.2.2.2.2.1

/-- The graph-state basis as an orthonormal basis, for any graph. -/
noncomputable def graphONB' : OrthonormalBasis (Finset V) ℂ (VState V) :=
  graphONB (graphState_norm G) (graphState_stab G)

theorem coe_graphONB' : ⇑(graphONB' G) = graphBasis G :=
  coe_graphONB _ _

/-- **`Eigenvalues`** (HDERVB06 Eqs. (28), (29), (31)). -/
theorem eigenvalues : Eigenvalues.{u} := by
  intro V _ _ G _
  exact ⟨graphBasis_empty, corrOp_graphBasis (graphState_stab G), fun _ _ h => wSign_ne_of_ne h⟩

/-- **`GraphStateBasis`** (HDERVB06 Proposition 3). -/
theorem graphStateBasis : GraphStateBasis.{u} := by
  intro V _ _ G _
  have hn := graphState_norm G
  have hs := graphState_stab G
  exact ⟨fun _ _ _ _ hφ hψ hst => inner_eq_zero_of_eigen G hφ hψ hst, inner_graphBasis hn hs,
    orthonormal_graphBasis hn hs, ⟨graphONB hn hs, coe_graphONB hn hs⟩, Fintype.card_finset⟩

/-- **`JointEigenspaces`** (each joint eigenspace of the `K_a` is one-dimensional). -/
theorem jointEigenspaces : JointEigenspaces.{u} := fun _ _ _ G _ =>
  jointEigenspaces_of (graphState_norm G) (graphState_stab G)

/-- **`StabilizerProjector`** (HDERVB06 Eqs. (30), (32)). -/
theorem stabilizerProjector : StabilizerProjector.{u} := by
  intro V _ _ G _ n e
  have hn := graphState_norm G
  have hs := graphState_stab G
  have hcard := graphStabilizer_card G e
  exact ⟨graphStabilizer_finite e hcard, inner_sum_graphBasis e hn hs hcard,
    ketbra_eq_sum e hn hs hcard, ketbra_eq_sum_vertex e hn hs hcard⟩

/-- **The theorem of item `GRAPHBASIS`.** -/
theorem statement : Statement.{u} :=
  ⟨zCommutation, eigenvalues, graphStateBasis, jointEigenspaces, stabilizerProjector⟩

end QCertBench.GRAPHBASIS
