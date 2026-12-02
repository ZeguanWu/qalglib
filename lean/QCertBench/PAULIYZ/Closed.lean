import QCertBench.PAULIYZ.Defs
import QCertBench.GRAPHSTATE.Main
import QCertBench.VREG.Main

/-!
# PAULIYZ: the closed form of `|G⟩` across a split of the vertices

GRAPHSTATE's `graphState_apply` gives `⟨x|G⟩ = (∏_{e∈E} (−1)^{x_u x_v}) 2^{−|V|/2}`. Here the sign is
written through `pairCount G x`, the number of ordered adjacent pairs labelled `1, 1` (twice the
number of such edges), and for any split `E : X ⊕ Y ≃ V` the entry factors as
`⟨x|G⟩ = ⟨x_X|G_X⟩ ⟨x_Y|G_Y⟩ (−1)^{#crossing edges labelled 1, 1}` (`graphState_split`), for any
graphs `G_X`, `G_Y` with the adjacency `G` induces. This is HDERVB06 Eq. (102)'s step and the
z-measurement step of HEB04 Eqs. (76)–(79) and HDERVB06 Eqs. (120)–(122); item SCHMIDTGRAPH reuses it.
-/

namespace QCertBench.PAULIYZ

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

universe u v w

section Count

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The number of ordered pairs `(u, v)` of adjacent vertices with `x_u = x_v = 1`. -/
def pairCount (G : SimpleGraph V) [DecidableRel G.Adj] (x : VQubits V) : ℕ :=
  ∑ u, ∑ v, if G.Adj u v ∧ x u = 1 ∧ x v = 1 then 1 else 0

/-- The subgraph of the edges labelled `1, 1`. -/
def labelGraph (G : SimpleGraph V) (x : VQubits V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ x u = 1 ∧ x v = 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (x : VQubits V) :
    DecidableRel (labelGraph G x).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u v ∧ x u = 1 ∧ x v = 1))

omit [DecidableEq V] in
lemma pairCount_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : VQubits V) :
    pairCount G x = 2 * (labelGraph G x).edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, pairCount]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma edgeSign_mk (u v : V) (x : VQubits V) :
    edgeSign s(u, v) x = if x u = 1 ∧ x v = 1 then -1 else 1 := rfl

lemma edgeSign_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : VQubits V) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) :
    edgeSign e x = if e ∈ (labelGraph G x).edgeFinset then -1 else 1 := by
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hm : s(u, v) ∈ (labelGraph G x).edgeFinset ↔ (x u = 1 ∧ x v = 1) := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩
    simp only [edgeSign_mk, hm]

omit [DecidableEq V] in
lemma labelGraph_le (G : SimpleGraph V) [DecidableRel G.Adj] (x : VQubits V) :
    (labelGraph G x).edgeFinset ⊆ G.edgeFinset :=
  SimpleGraph.edgeFinset_subset_edgeFinset.2 fun _ _ h => h.1

/-- **The sign of `|G⟩`'s entry** through `pairCount`: `∏_{e∈E} (−1)^{x_u x_v} = (−1)^{pairCount/2}`. -/
lemma prod_edgeSign (G : SimpleGraph V) [DecidableRel G.Adj] (x : VQubits V) :
    ∏ e ∈ G.edgeFinset, edgeSign e x = (-1) ^ (pairCount G x / 2) := by
  rw [Finset.prod_congr rfl fun e he => edgeSign_eq G x he, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, pairCount_eq, Nat.mul_div_cancel_left _ (by norm_num)]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (labelGraph_le G x)]

/-- `⟨x|G⟩` through `pairCount`. -/
lemma graphState_pairCount (G : SimpleGraph V) [DecidableRel G.Adj] (x : VQubits V) :
    graphState G x = (-1) ^ (pairCount G x / 2) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card V := by
  rw [graphState_apply, prod_edgeSign]

omit [DecidableEq V] in
lemma even_pairCount (G : SimpleGraph V) [DecidableRel G.Adj] (x : VQubits V) :
    Even (pairCount G x) := by
  rw [pairCount_eq]
  exact even_two_mul _

end Count

section Split

variable {X : Type v} {Y : Type w} {V : Type u} [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y] [Fintype V] [DecidableEq V]

/-- The number of crossing pairs `(p, q) ∈ X × Y` of adjacent vertices labelled `1, 1`, along `E`. -/
def crossCount (E : X ⊕ Y ≃ V) (G : SimpleGraph V) [DecidableRel G.Adj] (x : VQubits V) : ℕ :=
  ∑ p : X, ∑ q : Y,
    if G.Adj (E (Sum.inl p)) (E (Sum.inr q)) ∧ x (E (Sum.inl p)) = 1 ∧ x (E (Sum.inr q)) = 1
    then 1 else 0

omit [DecidableEq X] [DecidableEq Y] [DecidableEq V] in
lemma pairCount_split (E : X ⊕ Y ≃ V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (GX : SimpleGraph X) [DecidableRel GX.Adj] (GY : SimpleGraph Y) [DecidableRel GY.Adj]
    (hX : ∀ p p', GX.Adj p p' ↔ G.Adj (E (Sum.inl p)) (E (Sum.inl p')))
    (hY : ∀ q q', GY.Adj q q' ↔ G.Adj (E (Sum.inr q)) (E (Sum.inr q'))) (x : VQubits V) :
    pairCount G x = pairCount GX (fun p => x (E (Sum.inl p))) +
      pairCount GY (fun q => x (E (Sum.inr q))) + 2 * crossCount E G x := by
  have hsum : ∀ f : V → V → ℕ, ∑ u, ∑ v, f u v =
      ∑ p : X, ∑ p' : X, f (E (Sum.inl p)) (E (Sum.inl p')) +
        ∑ p : X, ∑ q : Y, f (E (Sum.inl p)) (E (Sum.inr q)) +
        (∑ q : Y, ∑ p : X, f (E (Sum.inr q)) (E (Sum.inl p)) +
          ∑ q : Y, ∑ q' : Y, f (E (Sum.inr q)) (E (Sum.inr q'))) := by
    intro f
    rw [← Fintype.sum_equiv E (fun z => ∑ v, f (E z) v) (fun u => ∑ v, f u v) (fun _ => rfl),
      Fintype.sum_sum_type]
    simp only [← Fintype.sum_equiv E (fun z => f _ (E z)) (fun v => f _ v) (fun _ => rfl),
      Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [pairCount, hsum, pairCount, pairCount, crossCount]
  have hc : (∑ q : Y, ∑ p : X, if G.Adj (E (Sum.inr q)) (E (Sum.inl p)) ∧
        x (E (Sum.inr q)) = 1 ∧ x (E (Sum.inl p)) = 1 then 1 else 0) =
      ∑ p : X, ∑ q : Y, if G.Adj (E (Sum.inl p)) (E (Sum.inr q)) ∧
        x (E (Sum.inl p)) = 1 ∧ x (E (Sum.inr q)) = 1 then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [G.adj_comm (E (Sum.inr q)), and_comm (a := x (E (Sum.inr q)) = 1)]
  rw [hc]
  simp only [hX, hY]
  ring

/-- **The closed form across a split** `E : X ⊕ Y ≃ V`: for any graphs `G_X`, `G_Y` with the
adjacency `G` induces, `⟨x|G⟩ = ⟨x_X|G_X⟩ ⟨x_Y|G_Y⟩ (−1)^{#crossing pairs labelled 1, 1}`. -/
theorem graphState_split (E : X ⊕ Y ≃ V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (GX : SimpleGraph X) [DecidableRel GX.Adj] (GY : SimpleGraph Y) [DecidableRel GY.Adj]
    (hX : ∀ p p', GX.Adj p p' ↔ G.Adj (E (Sum.inl p)) (E (Sum.inl p')))
    (hY : ∀ q q', GY.Adj q q' ↔ G.Adj (E (Sum.inr q)) (E (Sum.inr q'))) (x : VQubits V) :
    graphState G x = graphState GX (fun p => x (E (Sum.inl p))) *
      graphState GY (fun q => x (E (Sum.inr q))) * (-1) ^ crossCount E G x := by
  rw [graphState_pairCount, graphState_pairCount, graphState_pairCount,
    pairCount_split E G GX GY hX hY x]
  obtain ⟨k, hk⟩ := even_pairCount GX (fun p => x (E (Sum.inl p)))
  obtain ⟨l, hl⟩ := even_pairCount GY (fun q => x (E (Sum.inr q)))
  rw [hk, hl, show k + k + (l + l) + 2 * crossCount E G x = 2 * (k + l + crossCount E G x) by ring,
    Nat.mul_div_cancel_left _ (by norm_num), show (k + k) / 2 = k by omega,
    show (l + l) / 2 = l by omega, ← Fintype.card_congr E, Fintype.card_sum]
  ring

end Split

end

end QCertBench.PAULIYZ
