import QCertBench.FLOW.Statement

/-!
# FLOW: sanity checks (not part of the proof)

* The hypotheses of the flow theorem hold together: the one-edge open graph with input `0` and
  output `1` (the pattern of `J(α)`) and the three-vertex line with input `0` and output `2` have
  flows, with product orders. On the line, (F2) is not vacuous: `2 > 0` is needed.
* `IsFlow` is not trivially true: DK06's Fig. 2 (p. 3), the open graph with edges `a–c`, `b–c`,
  input `a` and output `c`, has no flow ("`a` should be in future of `b` and `b` in future of `a`").
* On the one-edge open graph, the factor of qubit `0` is `M_0^{α_0}` followed by `X_1^{s_0}` (no `Z`:
  `1` has no other neighbour).
-/

namespace QCertBench.FLOW.Sanity

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM QCertBench.FLOW

noncomputable section

/-- `x > i` read as `i < x` on `Fin n`, a strict partial order. -/
theorem isStrictOrder_lt (n : ℕ) : IsStrictOrder (Fin n) fun x i => i < x where
  irrefl a := lt_irrefl a
  trans _ _ _ h₁ h₂ := lt_trans h₂ h₁

/-! ## The one-edge open graph, input `0`, output `1` -/

/-- Vertices `0, 1`, the edge `{0, 1}`, input `0`, output `1`. -/
def jGraph : OpenGraph (Fin 2) :=
  ⟨⊤, {0}, {1}⟩

instance : DecidableRel jGraph.G.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

/-- `f(0) = 1` with `0 < 1` is a flow. -/
theorem jGraph_isFlow : IsFlow jGraph (fun _ => 1) fun x i => i < x := by
  refine ⟨isStrictOrder_lt 2, fun i hi => ?_⟩
  have hi0 : i = 0 := by
    fin_cases i
    · rfl
    · exact absurd (Finset.mem_singleton_self _) hi
  subst hi0
  refine ⟨by decide, by simp [jGraph], by decide, fun k hk hk0 => ?_⟩
  fin_cases k
  · exact absurd rfl hk0
  · exact absurd hk (by simp [jGraph])

/-- `[0]` is a product order. -/
theorem jGraph_order : IsMeasOrder jGraph (fun x i => i < x) [0] := by
  refine ⟨List.nodup_singleton 0, fun i => ?_, List.pairwise_singleton _ _⟩
  fin_cases i <;> simp [jGraph]

/-- The factor of qubit `0` is `M_0^{α_0}` then `X_1^{s_0}`. -/
theorem jGraph_qubitCmds (α : Fin 2 → ℝ) :
    qubitCmds jGraph (fun _ => 1) α 0 =
      [Cmd.M 0 .XY (α 0) Signal.zero Signal.zero, Cmd.X 1 (Signal.out 0)] := by
  have h : (jGraph.G.neighborFinset 1).erase 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hk
    fin_cases k <;> simp_all [jGraph]
  simp [qubitCmds, h]

/-! ## The three-vertex line, input `0`, output `2` -/

/-- The line `0 – 1 – 2`. -/
def lineGraph : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> omega⟩

instance : DecidableRel lineGraph.Adj := fun a b => by
  unfold lineGraph
  infer_instance

/-- The open graph of the line, input `0`, output `2`. -/
def line : OpenGraph (Fin 3) :=
  ⟨lineGraph, {0}, {2}⟩

instance : DecidableRel line.G.Adj :=
  inferInstanceAs (DecidableRel lineGraph.Adj)

/-- `f(0) = 1`, `f(1) = 2` with `0 < 1 < 2` is a flow; (F2) at `0` needs `2 > 0`. -/
theorem line_isFlow : IsFlow line (fun i => i + 1) fun x i => i < x := by
  refine ⟨isStrictOrder_lt 3, fun i hi => ?_⟩
  fin_cases i
  · refine ⟨by decide, by decide, by decide, fun k hk hk0 => ?_⟩
    fin_cases k <;> simp_all [line, lineGraph]
  · refine ⟨by decide, by decide, by decide, fun k hk hk1 => ?_⟩
    fin_cases k <;> simp_all [line, lineGraph]
  · exact absurd (Finset.mem_singleton_self _) hi

/-- `[0, 1]` is a product order. -/
theorem line_order : IsMeasOrder line (fun x i => i < x) [0, 1] := by
  refine ⟨by decide, fun i => ?_, by decide⟩
  fin_cases i <;> simp [line]

/-! ## DK06's Fig. 2: no flow -/

/-- The graph of DK06's Fig. 2: `a = 0`, `b = 1`, `c = 2`, edges `a–c` and `b–c`. -/
def fig2Graph : SimpleGraph (Fin 3) where
  Adj a b := (a.val = 2 ∨ b.val = 2) ∧ a ≠ b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- DK06's Fig. 2: input `a`, output `c`. -/
def fig2 : OpenGraph (Fin 3) :=
  ⟨fig2Graph, {0}, {2}⟩

/-- **DK06's Fig. 2 has no flow**: both `f(a)` and `f(b)` must be `c`, and (F2) then asks for
`b > a` and `a > b`. -/
theorem fig2_noFlow : ¬ ∃ (f : Fin 3 → Fin 3) (gt : Fin 3 → Fin 3 → Prop), IsFlow fig2 f gt := by
  rintro ⟨f, gt, hs, hf⟩
  have h0 := hf 0 (by decide)
  have h1 := hf 1 (by decide)
  have hf0 : f 0 = 2 := by
    have := h0.2.1
    simp only [fig2, fig2Graph] at this
    omega
  have hf1 : f 1 = 2 := by
    have := h1.2.1
    simp only [fig2, fig2Graph] at this
    omega
  have hba : gt 1 0 := h0.2.2.2 1 (by rw [hf0]; simp [fig2, fig2Graph]) (by decide)
  have hab : gt 0 1 := h1.2.2.2 0 (by rw [hf1]; simp [fig2, fig2Graph]) (by decide)
  exact hs.irrefl 0 (hs.trans _ _ _ hab hba)

end

end QCertBench.FLOW.Sanity
