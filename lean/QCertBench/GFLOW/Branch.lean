import QCertBench.GFLOW.Run
import QCertBench.FLOW.Branch

/-!
# GFLOW: every branch map is `U_G` up to a phase

`branchMap_gflowPattern`: the run of BKMP07's pattern in the `(Y, Z)` case, along any outcome string,
is `U_G = (∏_{i∈O^c} ⟨+_{(Y,Z),α_i}|_i) E_G N_{I^c}` times a phase `c`, `|c| = 1` (no preparation at the
start, since every non-input has its `N` command). The run of `N_{I^c}` and `E_G` is item FLOW's
`run_prep_ent`.
-/

namespace QCertBench.GFLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM
  QCertBench.CIRCUIT

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With nothing measured, the bra state does not depend on the bras: it is item FLOW's `Bst` on all
of `V`. -/
lemma braSt_univ (κ : V → State 1) (α : V → ℝ) (w : VState V) :
    braSt κ Finset.univ w = FLOW.Bst α Finset.univ w := by
  ext x
  simp only [braSt_apply, FLOW.Bst_apply, Finset.compl_univ, Finset.prod_empty]

/-- No preparation at the start: every non-input has its `N` command. -/
lemma implicitPrep_gflowPattern (og : OpenGraph V) [DecidableRel og.G.Adj]
    (lam : PlaneAssignment V) (g : V → Finset V) (ord : List V) (α : V → ℝ) :
    (gflowPattern og lam g ord α).implicitPrep = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
  rw [Pattern.implicitPrep, Finset.mem_sdiff, Finset.mem_sdiff] at ha
  have haI : a ∉ og.I := ha.1.2
  refine ha.2 (FLOW.mem_preparedIn_iff.2 ?_)
  simp [gflowPattern, OpenGraph.toPattern, OpenGraph.prepCmds, haI]

lemma runCmds_gflowPattern (og : OpenGraph V) [DecidableRel og.G.Adj]
    (lam : PlaneAssignment V) (g : V → Finset V) (ord : List V) (α : V → ℝ) :
    runCmds (gflowPattern og lam g ord α) =
      og.prepCmds ++ og.entCmds ++ ord.flatMap (gflowCmds og lam g α) := by
  rw [runCmds, startCmds, implicitPrep_gflowPattern, Finset.toList_empty, List.map_nil,
    List.nil_append]
  rfl

/-- **Every branch map of BKMP07's pattern is `U_G` up to a phase** (the `(Y, Z)` case; p. 9:
`𝔓_{g,G} = (∏_{i∈O^c} ⟨+_{(Y,Z),α_i}|_i) E_G N_{I^c}`), the phase depending only on the branch. -/
theorem branchMap_gflowPattern (og : OpenGraph V) [DecidableRel og.G.Adj]
    {lam : PlaneAssignment V} {g : V → Finset V} {gt : V → V → Prop} {ord : List V} (α : V → ℝ)
    (hg : IsGFlow og lam g gt) (hyz : AllYZ og lam) (hord : FLOW.IsMeasOrder og gt ord)
    (s : Outcomes (gflowPattern og lam g ord α)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ ψ : VState {a // a ∈ og.I},
      branchMap (gflowPattern og lam g ord α) s ψ = c • gflowMap og lam α ψ := by
  obtain ⟨c, hc, hrun⟩ := run_gblocks og α (outcomeMap _ s) hg hyz hord ord [] rfl
  refine ⟨c, hc, fun ψ => ?_⟩
  refine (branchMap_apply_eq (runCmds_gflowPattern og lam g ord α) s ψ).trans ?_
  show castReg (liveAfter (og.prepCmds ++ og.entCmds ++ ord.flatMap (gflowCmds og lam g α)) og.I)
    og.O (run (outcomeMap _ s) (og.prepCmds ++ og.entCmds ++ ord.flatMap (gflowCmds og lam g α))
      og.I ψ) = _
  have hUO : Finset.univ \ ord.toFinset = og.O := by
    ext a
    simp [hord.2.1 a]
  have hZ : Finset.univ \ ord.toFinset =
      liveAfter (ord.flatMap (gflowCmds og lam g α)) Finset.univ :=
    (liveAfter_gblocks og lam g α ord _).symm
  have hY : liveAfter (ord.flatMap (gflowCmds og lam g α)) (Finset.univ : Finset V) =
      liveAfter (ord.flatMap (gflowCmds og lam g α)) (liveAfter (og.prepCmds ++ og.entCmds) og.I) := by
    rw [← FLOW.univ_eq_liveAfter_prep_ent]
  have hX : liveAfter (ord.flatMap (gflowCmds og lam g α))
      (liveAfter (og.prepCmds ++ og.entCmds) og.I) =
      liveAfter (og.prepCmds ++ og.entCmds ++ ord.flatMap (gflowCmds og lam g α)) og.I :=
    (liveAfter_append _ _ _).symm
  have hO : liveAfter (og.prepCmds ++ og.entCmds ++ ord.flatMap (gflowCmds og lam g α)) og.I =
      og.O := by
    rw [← hX, ← hY, ← hZ, hUO]
  rw [run_append, FLOW.run_prep_ent og α _ ψ, ← braSt_univ (plusKets lam α) α,
    FLOW.run_castReg _ _ (FLOW.univ_eq_liveAfter_prep_ent og),
    hrun Finset.univ (by simp) ψ]
  simp only [map_smul]
  rw [FLOW.castReg_castReg hZ hY, FLOW.castReg_castReg (hZ.trans hY) hX,
    FLOW.castReg_castReg ((hZ.trans hY).trans hX) hO, castReg_braSt _ hUO, braSt_eq_gflowMap]

/-- The matrix of every branch map is that of `U_G`, up to a phase. -/
theorem branchMat_gflowPattern (og : OpenGraph V) [DecidableRel og.G.Adj]
    {lam : PlaneAssignment V} {g : V → Finset V} {gt : V → V → Prop} {ord : List V} (α : V → ℝ)
    (hg : IsGFlow og lam g gt) (hyz : AllYZ og lam) (hord : FLOW.IsMeasOrder og gt ord)
    (s : Outcomes (gflowPattern og lam g ord α)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ branchMat (gflowPattern og lam g ord α) s = c • gflowMat og lam α := by
  obtain ⟨c, hc, h⟩ := branchMap_gflowPattern og α hg hyz hord s
  refine ⟨c, hc, ?_⟩
  ext y x
  exact congrArg (fun v : VState {a // a ∈ og.O} => v y) (h (vket x))

end

end QCertBench.GFLOW
