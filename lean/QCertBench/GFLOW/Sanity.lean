import QCertBench.GFLOW.Statement

/-!
# GFLOW: sanity checks (not part of the proof)

* The hypotheses of the claims hold together, with corrections of both kinds: on the three-vertex
  line `0 – 1 – 2` with no input, output `2` and both non-outputs in the `(Y, Z)` plane,
  `g(0) = {0, 2}`, `g(1) = {1}` with `1 ≺ 0 ≺ 2` is a gflow. Its pattern corrects `X_2^{s_0}`
  (`g(0) ∖ {0} = {2}`) and `Z_0^{s_1}`, `Z_2^{s_1}` (`Odd(g(1)) = {0, 2}`); (G2′) needs `0` in the
  future of `1`. `[1, 0]` is a product order.
* The single vertex with no input and no output, measured in the `(Y, Z)` plane, has the gflow
  `g = {0}` with the empty order.
* `IsGFlow` is not trivially true, and (G2′) is stronger than the printed (G2): on the one-edge graph
  with no inputs and no outputs, both vertices in the `(Y, Z)` plane, there is no gflow, although
  BKMP07's printed conditions (G1), (G2), (G5) hold with `g(a) = {a}`, `g(b) = {b}` and the empty
  order (issue FLOW-2, the example of Astra's audit MBQCBP B01).
* In the `(Y, Z)` case no measured qubit is an input: (G5) puts `i` in `g(i) ⊆ I^c`.
-/

namespace QCertBench.GFLOW.Sanity

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM QCertBench.FLOW
  QCertBench.GFLOW

noncomputable section

/-- The relation "`x` has a larger rank than `i`" is a strict partial order. -/
theorem isStrictOrder_rank {V : Type*} (r : V → ℕ) : IsStrictOrder V fun x i => r i < r x where
  irrefl a := lt_irrefl (r a)
  trans _ _ _ h₁ h₂ := lt_trans h₂ h₁

/-- The empty relation is a strict partial order. -/
theorem isStrictOrder_empty (V : Type*) : IsStrictOrder V fun _ _ => False where
  irrefl _ h := h
  trans _ _ _ h _ := h

/-! ## The three-vertex line, both non-outputs in the `(Y, Z)` plane -/

/-- The line `0 – 1 – 2`. -/
def lineGraph : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> omega⟩

instance : DecidableRel lineGraph.Adj := fun a b => by
  unfold lineGraph
  infer_instance

/-- The open graph of the line, no input, output `2`. -/
def line : OpenGraph (Fin 3) :=
  ⟨lineGraph, ∅, {2}⟩

instance : DecidableRel line.G.Adj :=
  inferInstanceAs (DecidableRel lineGraph.Adj)

/-- The correcting sets `g(0) = {0, 2}`, `g(1) = {1}` (`g(2)` is not used). -/
def lineG : Fin 3 → Finset (Fin 3) :=
  ![{0, 2}, {1}, ∅]

/-- The order `1 ≺ 0 ≺ 2`, by the ranks `1, 0, 2`. -/
def lineRank : Fin 3 → ℕ :=
  ![1, 0, 2]

theorem line_odd0 : oddNbhd line.G {0, 2} = ∅ := by decide

theorem line_odd1 : oddNbhd line.G {1} = {0, 2} := by decide

/-- `g(0) = {0, 2}`, `g(1) = {1}` with `1 ≺ 0 ≺ 2` is a gflow, every non-output in the `(Y, Z)` plane.
(G2′) at `1` needs `0` and `2` in the future of `1`. -/
theorem line_isGFlow :
    IsGFlow line (fun _ => .YZ) lineG fun x i => lineRank i < lineRank x := by
  refine ⟨isStrictOrder_rank lineRank, fun i hi => ?_⟩
  fin_cases i
  · refine ⟨by decide, by decide, ?_, by simp, by simp, fun _ => ⟨by decide, ?_⟩⟩
    · simp [lineG, line_odd0]
    · simp [lineG, line_odd0]
  · refine ⟨by decide, by decide, ?_, by simp, by simp, fun _ => ⟨by decide, ?_⟩⟩
    · simp only [lineG]
      decide
    · simp only [lineG]
      decide
  · exact absurd (Finset.mem_singleton_self _) hi

theorem line_allYZ : AllYZ line fun _ => .YZ :=
  fun _ _ => rfl

/-- `[1, 0]` is a product order. -/
theorem line_order : IsMeasOrder line (fun x i => lineRank i < lineRank x) [1, 0] := by
  refine ⟨by decide, fun i => ?_, by decide⟩
  fin_cases i <;> simp [line]

/-- The factor of qubit `1`: `M_1` in the `(Y, Z)` plane, then `Z_0^{s_1}` and `Z_2^{s_1}`, and no
`X` correction. -/
theorem line_gflowCmds_one (α : Fin 3 → ℝ) :
    gflowCmds line (fun _ => .YZ) lineG α 1 =
      Cmd.M 1 .YZ (α 1) Signal.zero Signal.zero ::
        (({0, 2} : Finset (Fin 3)).toList.map fun k => Cmd.Z k (Signal.out 1)) := by
  simp [gflowCmds, lineG, line_odd1]

/-! ## A single vertex -/

/-- One vertex, no edge, no input, no output. -/
def point : OpenGraph (Fin 1) :=
  ⟨⊥, ∅, ∅⟩

instance : DecidableRel point.G.Adj :=
  inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 1)).Adj)

/-- `g(0) = {0}` with the empty order is a gflow, the vertex in the `(Y, Z)` plane. -/
theorem point_isGFlow : IsGFlow point (fun _ => .YZ) (fun _ => {0}) fun _ _ => False := by
  refine ⟨isStrictOrder_empty _, fun i _ => ?_⟩
  fin_cases i
  refine ⟨by decide, by decide, by decide, by simp, by simp, fun _ => ⟨by decide, by decide⟩⟩

theorem point_order : IsMeasOrder point (fun _ _ => False) [0] := by
  refine ⟨List.nodup_singleton 0, fun i => ?_, List.pairwise_singleton _ _⟩
  fin_cases i
  simp [point]

/-! ## The one-edge graph: no gflow, although the printed conditions hold -/

/-- The edge `a – b` (`a = 0`, `b = 1`), no inputs, no outputs. -/
def edge : OpenGraph (Fin 2) :=
  ⟨⊤, ∅, ∅⟩

instance : DecidableRel edge.G.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

/-- **No gflow** on the edge with both vertices in the `(Y, Z)` plane: (G5) forces `g(a) = {a}` and
`g(b) = {b}`, and (G2′) then asks for `b` after `a` and `a` after `b`. -/
theorem edge_noGFlow :
    ¬ ∃ (g : Fin 2 → Finset (Fin 2)) (gt : Fin 2 → Fin 2 → Prop),
      IsGFlow edge (fun _ => .YZ) g gt := by
  rintro ⟨g, gt, hs, hg⟩
  -- (G5) with (G2′): for every set `K ∋ i` with `i ∉ Odd(K)`, the other vertex is in `Odd(K)`.
  have key : ∀ K : Finset (Fin 2), ∀ i : Fin 2, i ∈ K → i ∉ oddNbhd edge.G K →
      (1 - i) ∈ oddNbhd edge.G K := by decide
  have h0 := hg 0 (by decide)
  have h1 := hg 1 (by decide)
  obtain ⟨h0g, h0o⟩ := h0.2.2.2.2.2 rfl
  obtain ⟨h1g, h1o⟩ := h1.2.2.2.2.2 rfl
  have h10 : gt 1 0 := h0.2.2.1 1 (key _ 0 h0g h0o) (by decide)
  have h01 : gt 0 1 := h1.2.2.1 0 (key _ 1 h1g h1o) (by decide)
  exact hs.irrefl 0 (hs.trans _ _ _ h01 h10)

/-- **BKMP07's printed conditions hold** on the edge: `g(a) = {a}`, `g(b) = {b}` and the empty order
satisfy `g(i) ⊆ I^c`, (G1), the printed (G2) ("if `j ≤ i` and `i ≠ j` then `j ∉ Odd(g(i))`", with
`j ≤ i` read as `j` in the past of `i` or `j = i`) and (G5). -/
theorem edge_printed :
    let gt : Fin 2 → Fin 2 → Prop := fun _ _ => False
    let g : Fin 2 → Finset (Fin 2) := fun i => {i}
    IsStrictOrder (Fin 2) gt ∧
      ∀ i, i ∉ edge.O →
        (∀ j ∈ g i, j ∉ edge.I) ∧ (∀ j ∈ g i, j ≠ i → gt j i) ∧
        (∀ j, gt i j → j ≠ i → j ∉ oddNbhd edge.G (g i)) ∧
        (i ∈ g i ∧ i ∉ oddNbhd edge.G (g i)) := by
  refine ⟨isStrictOrder_empty _, fun i _ => ?_⟩
  refine ⟨by simp [edge], fun j hj hji => hji (Finset.mem_singleton.1 hj), fun _ h => h.elim, ?_⟩
  fin_cases i <;> decide

/-! ## Inputs are never measured in the `(Y, Z)` case -/

/-- With every non-output in the `(Y, Z)` plane, a gflow forces `I ⊆ O`: (G5) puts `i ∈ g(i)` and
`g(i) ⊆ I^c`. -/
theorem inputs_outputs {V : Type*} [Fintype V] [DecidableEq V] (og : OpenGraph V)
    [DecidableRel og.G.Adj] (lam : PlaneAssignment V) (g : V → Finset V) (gt : V → V → Prop)
    (h : IsGFlow og lam g gt) (hyz : AllYZ og lam) : og.I ⊆ og.O := by
  intro i hi
  by_contra hO
  have hg := h.2 i hO
  exact hg.1 i (hg.2.2.2.2.2 (hyz i hO)).1 hi

end

end QCertBench.GFLOW.Sanity
