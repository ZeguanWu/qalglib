import QCertBench.CIRCTOPATTERN.Invariant
import QCertBench.FLOW.Main

/-!
# CIRCTOPATTERN: the wires are a flow, and the flow theorem

BK09 proves the flow part of Proposition 7.3 with de Beaudrap's Theorem 10 (vertex-disjoint `I − O`
paths define the flow when `|I| = |O|`), which is not in the library. Here the flow condition of item
FLOW (DK06 Definition 2) is checked directly (reading choice R6):

* the order: a measured (dead) vertex `i` comes before `x` when `x` is an output, or `x` is measured
  and the successor of `i` is smaller than that of `x` (`key`, `flowGt`);
* (F0) the successor of `i` is joined to `i`; it is fresh, so not an input;
* (F1) the successor of `i` comes after `i`;
* (F2) a neighbour `k ≠ i` of the successor of `i` was joined to it while it was current, so `k` is an
  output or is measured later, with a larger successor (`Inv.edge_spec`, `Inv.succ_inj`).

Item FLOW's theorem then gives uniform strong determinism (`flowDeterminism`).
-/

namespace QCertBench.CIRCTOPATTERN

open QCertBench.CIRCUIT QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.JUNIV QCertBench.FLOW
  QCertBench.PATTERNSEM

noncomputable section

open Classical in
/-- The place of a vertex in the flow order: the successor of a measured vertex, `⊤` for an
output. -/
def key {n : ℕ} (C : Circuit JGate n) (a : GV C) : WithTop ℕ :=
  if (run C).Dead a.1 then ((run C).succ a.1 : WithTop ℕ) else ⊤

/-- The flow order: `flowGt C x i` reads "`x` comes after `i`". -/
def flowGt {n : ℕ} (C : Circuit JGate n) (x i : GV C) : Prop :=
  key C i < key C x

instance {n : ℕ} (C : Circuit JGate n) : IsStrictOrder (GV C) (flowGt C) where
  irrefl a := lt_irrefl (key C a)
  trans _ _ _ h1 h2 := lt_trans h2 h1

theorem dead_of_not_out {n : ℕ} {C : Circuit JGate n} (i : GV C) (hi : i ∉ (gcOpen C).O) :
    (run C).Dead i.1 := by
  refine ⟨Finset.mem_range.1 i.2, fun t ht => hi ?_⟩
  simp only [gcOpen, Finset.mem_subtype, gcOut, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨t, ht⟩

theorem key_dead {n : ℕ} {C : Circuit JGate n} {a : GV C} (h : (run C).Dead a.1) :
    key C a = ((run C).succ a.1 : WithTop ℕ) := by
  simp [key, h]

theorem key_alive {n : ℕ} {C : Circuit JGate n} {a : GV C} (h : ¬ (run C).Dead a.1) :
    key C a = ⊤ := by
  simp [key, h]

/-- **BK09 Proposition 7.3, second part**: the wires' successor is a flow of `G_C`. -/
theorem isFlow {n : ℕ} (C : Circuit JGate n) : IsFlow (gcOpen C) (gcSucc C) (flowGt C) := by
  have hs := inv_run C
  refine ⟨inferInstance, fun i hi => ?_⟩
  have hdead := dead_of_not_out i hi
  obtain ⟨h1, h2, h3, h4⟩ := hs.succ_spec _ hdead
  have hmem : (run C).succ i.1 ∈ gcVerts C := Finset.mem_range.2 h2
  have hsucc : gcSucc C i = ⟨(run C).succ i.1, hmem⟩ := by
    simp only [gcSucc, dite_eq_left hmem]
  rw [hsucc]
  refine ⟨?_, ⟨fun h => ?_, h4⟩, ?_, ?_⟩
  · simp only [gcOpen, Finset.mem_subtype, Finset.mem_range, not_lt]
    exact h3
  · exact absurd (congrArg Subtype.val h) h1.ne
  · show key C i < key C ⟨_, hmem⟩
    rw [key_dead hdead]
    by_cases hd : (run C).Dead ((run C).succ i.1)
    · rw [key_dead (a := ⟨_, hmem⟩) hd]
      exact WithTop.coe_lt_coe.2 (hs.succ_spec _ hd).1
    · rw [key_alive (a := ⟨_, hmem⟩) hd]
      exact WithTop.coe_lt_top _
  · intro k hk hki
    show key C i < key C k
    rw [key_dead hdead]
    by_cases hd : (run C).Dead k.1
    · rw [key_dead hd]
      have he : s(k.1, (run C).succ i.1) ∈ (run C).edges := by
        rw [Sym2.eq_swap]
        exact hk.2
      rcases (hs.edge_spec _ _ he).2.2.2 hd with heq | hlt
      · exact absurd (Subtype.ext (hs.succ_inj _ _ hd hdead heq)) hki
      · exact WithTop.coe_lt_coe.2 hlt
    · rw [key_alive hd]
      exact WithTop.coe_lt_top _

/-- **BK09 Proposition 7.3, second part.** -/
theorem wireFlow : WireFlow := fun _ C => ⟨flowGt C, isFlow C⟩

/-- **The flow theorem for the translated circuit** (item FLOW's `orderExists` and
`flowDeterministic`). -/
theorem flowDeterminism : FlowDeterminism := fun _ C =>
  ⟨flowGt C, isFlow C, FLOW.orderExists.{0} (GV C) (gcOpen C) (flowGt C) inferInstance,
    fun ord hord => (FLOW.flowDeterministic.{0} (GV C) (gcOpen C) (gcSucc C) (flowGt C) ord
      (gcAngle C) (isFlow C) hord).1⟩

end

end QCertBench.CIRCTOPATTERN
