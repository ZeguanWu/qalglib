import QCertBench.FLOW.Run

/-!
# FLOW: every branch map is `U`

`branchMap_flowPattern`: the run of DK06's pattern, along any outcome string, is
`U_{G,I,O,α⃗} = (∏_{i∈O^c} ⟨+_{α_i}|_i) E_G N_{I^c}` (no preparation at the start, since every
non-input has its `N` command). `withAngles_flowPattern`: changing the angles of the pattern gives
the pattern of the new angles, so "uniformly" is "for all `α⃗`".
-/

namespace QCertBench.FLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma mem_preparedIn_iff {l : List (Cmd V)} {a : V} : a ∈ preparedIn l ↔ Cmd.N a ∈ l := by
  simp only [preparedIn, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, hp⟩
    cases c <;> simp_all [Cmd.prepOf]
  · intro h
    exact ⟨Cmd.N a, h, rfl⟩

/-- No preparation at the start: every non-input has its `N` command. -/
lemma implicitPrep_flowPattern (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V)
    (ord : List V) (α : V → ℝ) : (flowPattern og f ord α).implicitPrep = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
  rw [Pattern.implicitPrep, Finset.mem_sdiff, Finset.mem_sdiff] at ha
  have haI : a ∉ og.I := ha.1.2
  refine ha.2 (mem_preparedIn_iff.2 ?_)
  simp [flowPattern, OpenGraph.toPattern, OpenGraph.prepCmds, haI]

lemma runCmds_flowPattern (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V)
    (ord : List V) (α : V → ℝ) :
    runCmds (flowPattern og f ord α) =
      og.prepCmds ++ og.entCmds ++ ord.flatMap (qubitCmds og f α) := by
  rw [runCmds, startCmds, implicitPrep_flowPattern, Finset.toList_empty, List.map_nil,
    List.nil_append]
  rfl

/-- **Every branch map of DK06's pattern is `U_{G,I,O,α⃗}`** (DK06 Theorem 1: "all branch maps are
equal"). -/
theorem branchMap_flowPattern (og : OpenGraph V) [DecidableRel og.G.Adj] {f : V → V}
    {gt : V → V → Prop} {ord : List V} (α : V → ℝ) (hflow : IsFlow og f gt)
    (hord : IsMeasOrder og gt ord) (s : Outcomes (flowPattern og f ord α))
    (ψ : VState {a // a ∈ og.I}) :
    branchMap (flowPattern og f ord α) s ψ = flowMap og α ψ := by
  refine (branchMap_apply_eq (runCmds_flowPattern og f ord α) s ψ).trans ?_
  show castReg (liveAfter (og.prepCmds ++ og.entCmds ++ ord.flatMap (qubitCmds og f α)) og.I) og.O
    (run (outcomeMap _ s) (og.prepCmds ++ og.entCmds ++ ord.flatMap (qubitCmds og f α)) og.I ψ) = _
  have hUO : Finset.univ \ ord.toFinset = og.O := by
    ext a
    simp [hord.2.1 a]
  have hZ : Finset.univ \ ord.toFinset =
      liveAfter (ord.flatMap (qubitCmds og f α)) Finset.univ :=
    (liveAfter_blocks og f α ord _).symm
  have hY : liveAfter (ord.flatMap (qubitCmds og f α)) (Finset.univ : Finset V) =
      liveAfter (ord.flatMap (qubitCmds og f α)) (liveAfter (og.prepCmds ++ og.entCmds) og.I) := by
    rw [← univ_eq_liveAfter_prep_ent]
  have hX : liveAfter (ord.flatMap (qubitCmds og f α)) (liveAfter (og.prepCmds ++ og.entCmds) og.I) =
      liveAfter (og.prepCmds ++ og.entCmds ++ ord.flatMap (qubitCmds og f α)) og.I :=
    (liveAfter_append _ _ _).symm
  have hO : liveAfter (og.prepCmds ++ og.entCmds ++ ord.flatMap (qubitCmds og f α)) og.I = og.O := by
    rw [← hX, ← hY, ← hZ, hUO]
  rw [run_append, run_prep_ent og α _ ψ, run_castReg _ _ (univ_eq_liveAfter_prep_ent og),
    run_blocks og α _ hflow hord ψ ord [] Finset.univ rfl (by simp),
    castReg_castReg hZ hY, castReg_castReg (hZ.trans hY) hX,
    castReg_castReg ((hZ.trans hY).trans hX) hO, castReg_Bst α hUO, Bst_eq_flowMap]

/-- Changing the angles of DK06's pattern gives the pattern of the new angles. -/
lemma withAngles_flowPattern (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V)
    (ord : List V) (α β : V → ℝ) :
    withAngles (flowPattern og f ord α) β = flowPattern og f ord β := by
  have hq : ∀ i, (qubitCmds og f α i).map (setAngle β) = qubitCmds og f β i := by
    intro i
    simp [qubitCmds, setAngle, List.map_map, Function.comp_def]
  simp only [withAngles, flowPattern, OpenGraph.toPattern, List.map_append, List.map_flatMap, hq]
  congr 2
  all_goals simp [OpenGraph.prepCmds, OpenGraph.entCmds, List.map_map, Function.comp_def, setAngle]

end

end QCertBench.FLOW
