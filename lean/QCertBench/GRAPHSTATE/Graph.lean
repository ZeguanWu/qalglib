import QCertBench.GRAPHSTATE.Conj

/-!
# GRAPHSTATE: graph states and the eigen-equations

The claim `GraphStates` and the eigen-equations `K_a |G⟩ = |G⟩`, by HDERVB06's route (proof of
Proposition 2): the empty graph's state `|+⟩^V` is fixed by the `σ_x^a`, and adding an edge
`{a, b}` applies `U_ab` to the state and conjugates the `K_c` by `U_ab` (Eqs. (25)–(26),
`QCertBench.GRAPHSTATE.Conj`). The induction is on the number of edges: removing one edge of `G`
gives a graph with one edge fewer.

Also the closed form `|G⟩ = 2^{-|V|/2} ∑_x (∏_{e∈E} s_e(x)) |x⟩` (`graphState_apply`), with
`s_{ab}(x) = -1` exactly when `x_a = x_b = 1`, for later items.
-/

namespace QCertBench.GRAPHSTATE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG VLocal

noncomputable section

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## The edge product -/

lemma czProd_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    czProd G = G.edgeFinset.noncommProd czEdge (czEdge_pairwise G.edgeFinset) :=
  rfl

lemma noncommProd_czEdge_congr {s t : Finset (Sym2 V)} (h : s = t) :
    s.noncommProd czEdge (czEdge_pairwise s) = t.noncommProd czEdge (czEdge_pairwise t) := by
  subst h
  rfl

lemma noncommProd_czEdge_insert {s : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ s) :
    (insert e s).noncommProd czEdge (czEdge_pairwise _) =
      czEdge e * s.noncommProd czEdge (czEdge_pairwise s) :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ he

lemma czProd_of_edgeFinset_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.edgeFinset = ∅) : czProd G = 1 := by
  rw [czProd_eq, noncommProd_czEdge_congr h]
  exact Finset.noncommProd_empty _ _

/-- The empty graph: `∏_E U_ab = 1`. -/
theorem czProd_empty_graph : czProd (⊥ : SimpleGraph V) = 1 :=
  czProd_of_edgeFinset_empty _ (by ext e; simp)

/-- The empty graph: `|G⟩ = |+⟩^V` (HDERVB06 p. 14). -/
theorem graphState_empty_graph : graphState (⊥ : SimpleGraph V) = prodState fun _ => plus := by
  rw [graphState, czProd_empty_graph, vact_one_apply]

/-! ## The closed form -/

/-- The sign of the edge `e = {a, b}` on the label `x`: `-1` when `x_a = x_b = 1`. -/
def edgeSign (e : Sym2 V) (x : VQubits V) : ℂ :=
  Sym2.lift ⟨fun a b => czSign a b x, fun a b => by simp only [czSign, and_comm]⟩ e

lemma czEdge_eq_diag (e : Sym2 V) : czEdge e = Matrix.diagonal (edgeSign e) := by
  induction e using Sym2.ind with
  | h a b => rfl

lemma norm_edgeSign (e : Sym2 V) (x : VQubits V) : ‖edgeSign e x‖ = 1 := by
  induction e using Sym2.ind with
  | h a b =>
    show ‖czSign a b x‖ = 1
    unfold czSign
    split_ifs <;> simp

lemma noncommProd_czEdge_eq_diag (s : Finset (Sym2 V)) :
    s.noncommProd czEdge (czEdge_pairwise s) =
      Matrix.diagonal fun x => ∏ e ∈ s, edgeSign e x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp only [Finset.prod_empty]
    exact Matrix.diagonal_one.symm
  | insert e s he ih =>
    rw [noncommProd_czEdge_insert he, ih, czEdge_eq_diag, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun x => (Finset.prod_insert he).symm)

/-- `∏_E U_ab` is the diagonal `∏_{e∈E} s_e(x)`. -/
theorem czProd_eq_diag (G : SimpleGraph V) [DecidableRel G.Adj] :
    czProd G = Matrix.diagonal fun x => ∏ e ∈ G.edgeFinset, edgeSign e x :=
  noncommProd_czEdge_eq_diag _

/-- **The closed form** `⟨x|G⟩ = 2^{-|V|/2} ∏_{e∈E} s_e(x)`. -/
theorem graphState_apply (G : SimpleGraph V) [DecidableRel G.Adj] (x : VQubits V) :
    graphState G x =
      (∏ e ∈ G.edgeFinset, edgeSign e x) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card V := by
  rw [graphState, czProd_eq_diag, vact_diagonal_apply, prodState_plus_apply]

/-- `|G⟩` is a unit vector. -/
theorem norm_graphState (G : SimpleGraph V) [DecidableRel G.Adj] : ‖graphState G‖ = 1 := by
  refine norm_eq_one_of_entries fun x => ?_
  rw [graphState, czProd_eq_diag, vact_diagonal_apply, norm_mul, norm_entry_plus, norm_prod,
    Finset.prod_eq_one fun e _ => norm_edgeSign e x, one_mul]

/-! ## `U_ab` adds or removes the edge `{a, b}` -/

lemma edgeFinset_toggle {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {a b : V} (h : G'.edgeSet = symmDiff G.edgeSet {s(a, b)}) :
    G'.edgeFinset = symmDiff G.edgeFinset {s(a, b)} := by
  rw [← Finset.coe_inj, Finset.coe_symmDiff, SimpleGraph.coe_edgeFinset,
    SimpleGraph.coe_edgeFinset, Finset.coe_singleton, h]

/-- **`U_ab` adds or removes the edge `{a, b}`** in the edge product. -/
theorem czProd_toggle (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj] {a b : V}
    (_hab : a ≠ b) (h : G'.edgeSet = symmDiff G.edgeSet {s(a, b)}) :
    czProd G' = cz a b * czProd G := by
  have hE := edgeFinset_toggle h
  by_cases hmem : s(a, b) ∈ G.edgeFinset
  · have h2 : s(a, b) ∉ G'.edgeFinset := by
      rw [hE, Finset.mem_symmDiff]
      simp [hmem]
    have h1 : G.edgeFinset = insert s(a, b) G'.edgeFinset := by
      rw [hE]
      ext f
      simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      constructor
      · intro hf
        by_cases hfe : f = s(a, b)
        · exact Or.inl hfe
        · exact Or.inr (Or.inl ⟨hf, hfe⟩)
      · rintro (rfl | ⟨hf, -⟩ | ⟨rfl, hn⟩)
        · exact hmem
        · exact hf
        · exact absurd hmem hn
    rw [czProd_eq G, noncommProd_czEdge_congr h1, noncommProd_czEdge_insert h2, ← mul_assoc]
    show _ = cz a b * cz a b * _
    rw [cz_mul_self, one_mul]
    rfl
  · have h1 : G'.edgeFinset = insert s(a, b) G.edgeFinset := by
      rw [hE]
      ext f
      simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      constructor
      · rintro (⟨hf, -⟩ | ⟨rfl, -⟩)
        · exact Or.inr hf
        · exact Or.inl rfl
      · rintro (rfl | hf)
        · exact Or.inr ⟨rfl, hmem⟩
        · exact Or.inl ⟨hf, fun hfe => hmem (hfe ▸ hf)⟩
    rw [czProd_eq G', noncommProd_czEdge_congr h1, noncommProd_czEdge_insert hmem]
    rfl

/-- **`U_ab |G⟩ = |G'⟩`** for `G'` the graph `G` with the edge `{a, b}` toggled. -/
theorem graphState_toggle (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {a b : V} (hab : a ≠ b) (h : G'.edgeSet = symmDiff G.edgeSet {s(a, b)}) :
    vact (cz a b) (graphState G) = graphState G' := by
  rw [graphState, graphState, czProd_toggle G G' hab h, vact_mul_apply]

theorem graphStates : GraphStates.{u} := by
  intro V _ _
  exact ⟨fun G _ => norm_graphState G, czProd_empty_graph, graphState_empty_graph,
    fun G G' _ _ a b hab h => ⟨czProd_toggle G G' hab h, graphState_toggle G G' hab h⟩⟩

/-! ## The eigen-equations, by induction over the edges -/

theorem corrOp_graphState_aux (k : ℕ) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    G.edgeFinset.card = k → ∀ a : V, vact (corrOp G a) (graphState G) = graphState G := by
  induction k with
  | zero =>
    intro G _ hk a
    have hE : G.edgeFinset = ∅ := Finset.card_eq_zero.1 hk
    rw [graphState, czProd_of_edgeFinset_empty G hE, vact_one_apply, corrOp]
    refine vPauli_prodState_plus fun c => ?_
    by_cases hca : c = a
    · subst hca
      exact Or.inr (corrLabel_self G c)
    · have hn : ¬ G.Adj a c := by
        intro hadj
        have hm : s(a, c) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
        rw [hE] at hm
        exact absurd hm (Finset.notMem_empty _)
      exact Or.inl (by rw [corrLabel_of_ne' G hca, ite_eq_right hn])
  | succ k ih =>
    intro G _ hk a
    obtain ⟨e, he⟩ : G.edgeFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨u, v, huv⟩ : ∃ u v, s(u, v) ∈ G.edgeFinset := by
      induction e using Sym2.ind with
      | h u v => exact ⟨u, v, he⟩
    have hadj : G.Adj u v := (SimpleGraph.mem_edgeSet G).1 (SimpleGraph.mem_edgeFinset.1 huv)
    have hne : u ≠ v := G.ne_of_adj hadj
    let G' := G.deleteEdges {s(u, v)}
    let _ : DecidableRel G'.Adj := Classical.decRel _
    have hG'set : G'.edgeSet = G.edgeSet \ {s(u, v)} := SimpleGraph.edgeSet_deleteEdges _
    have hG : G.edgeSet = symmDiff G'.edgeSet {s(u, v)} := by
      rw [hG'set]
      ext f
      simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hf
        by_cases hfe : f = s(u, v)
        · exact Or.inr ⟨hfe, fun h => h.2 hfe⟩
        · exact Or.inl ⟨⟨hf, hfe⟩, hfe⟩
      · rintro (⟨⟨hf, -⟩, -⟩ | ⟨rfl, -⟩)
        · exact hf
        · exact (SimpleGraph.mem_edgeSet G).2 hadj
    have hcard : G'.edgeFinset.card = k := by
      have hfin : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by
        ext f
        rw [SimpleGraph.mem_edgeFinset, hG'set, Finset.mem_erase, SimpleGraph.mem_edgeFinset]
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      rw [hfin, Finset.card_erase_of_mem huv, hk, Nat.add_sub_cancel]
    have hstate := graphState_toggle G' G hne hG
    have hconj := cz_conj_corrOp_toggle G' G hne hG a
    rw [← hconj, ← hstate, vact_mul_apply, vact_mul_apply,
      ← vact_mul_apply (cz u v)ᴴ (cz u v), cz_conjTranspose, cz_mul_self, vact_one_apply,
      ih G' hcard a]

/-- **HDERVB06 Proposition 2, the eigen-equations**: `K_a |G⟩ = |G⟩`. -/
theorem corrOp_graphState (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    vact (corrOp G a) (graphState G) = graphState G :=
  corrOp_graphState_aux _ G rfl a

end

end QCertBench.GRAPHSTATE
