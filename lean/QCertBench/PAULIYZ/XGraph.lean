import QCertBench.PAULIYZ.Measure

/-!
# PAULIX: the graph after a `σ_x` measurement

* `localComp_adj_xor`: `τ_c(G)` toggles exactly the pairs of distinct neighbours of `c`.
* The adjacencies used by the `σ_x` rule: `a`'s neighbours in `τ_{b_0}(G)`, and `b_0`'s neighbours in
  `G″ = τ_a(τ_{b_0}(G)) − a` (HEB04 Eq. (74): `N″_{b_0} = N_a − {b_0}`).
* `xGraph_eq_heb37`: `τ_{b_0}(τ_a ∘ τ_{b_0}(G) − a)` is HEB04's Eq. (37) graph (claim `XGraphForm`).
-/

namespace QCertBench.PAULIYZ

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP

noncomputable section

universe u

variable {V : Type u}

/-- **Local complementation as a symmetric difference**: `τ_c(G)` toggles the pairs `{u, v}` of
distinct neighbours of `c` (HEB04 p. 10, `E Δ E(N_c, N_c)`). -/
lemma localComp_adj_xor (G : SimpleGraph V) (c u v : V) :
    (localComp G c).Adj u v ↔ Xor (G.Adj u v) (u ≠ v ∧ G.Adj c u ∧ G.Adj c v) := by
  rw [localComp_adj]
  unfold Xor
  by_cases huv : u = v
  · subst huv
    simp
  · tauto

variable [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma deleteVertex_adj (G : SimpleGraph V) (a : V) (u v : {b // b ≠ a}) :
    (deleteVertex G a).Adj u v ↔ G.Adj u.1 v.1 :=
  Iff.rfl

omit [Fintype V] [DecidableEq V] in
/-- `a`'s neighbours in `τ_{b_0}(G)` (`a ∈ N_{b_0}`): `N_a Δ (N_{b_0} − {a})`. -/
lemma adj_a_tau_b0 (G : SimpleGraph V) {a b0 : V} (h : G.Adj a b0) (b : V) :
    (localComp G b0).Adj a b ↔ Xor (G.Adj a b) (a ≠ b ∧ G.Adj b0 b) := by
  rw [localComp_adj_xor]
  simp [h.symm]

omit [Fintype V] in
/-- `b_0`'s neighbours in `G″ = τ_a(τ_{b_0}(G)) − a`: `N_a − {b_0}` (HEB04 Eq. (74)). -/
lemma adj_b0_xgraph (G : SimpleGraph V) {a b0 : V} (h : G.Adj a b0) (b : {b // b ≠ a}) :
    (deleteVertex (localComp (localComp G b0) a) a).Adj (keptVertex G h) b ↔
      (G.Adj a b.1 ∧ b.1 ≠ b0) := by
  rw [deleteVertex_adj, keptVertex, localComp_adj_xor, localComp_adj_xor, adj_a_tau_b0 G h,
    adj_a_tau_b0 G h]
  have hb := b.2
  have hab := h
  unfold Xor
  by_cases hb0 : b.1 = b0
  · simp [hb0]
  · by_cases h1 : G.Adj a b.1 <;> by_cases h2 : G.Adj b0 b.1 <;>
      simp_all [Ne.symm hb, Ne.symm hb0]

omit [Fintype V] in
/-- **HEB04 Eq. (37) = HDERVB06 Eq. (98)**: the two forms of the graph after a `σ_x` measurement agree. -/
theorem xGraph_eq_heb37 (G : SimpleGraph V) [DecidableRel G.Adj] {a b0 : V} (h : G.Adj a b0) :
    xGraph G h = heb37Graph G a b0 := by
  ext u v
  show (localComp (deleteVertex (localComp (localComp G b0) a) a) (keptVertex G h)).Adj u v ↔
    heb37Adj G a b0 u.1 v.1
  rw [localComp_adj_xor, adj_b0_xgraph G h, adj_b0_xgraph G h, deleteVertex_adj,
    localComp_adj_xor, adj_a_tau_b0 G h, adj_a_tau_b0 G h, localComp_adj_xor, heb37Adj]
  have hu := u.2
  have hv := v.2
  have hba : G.Adj b0 a := h.symm
  have hab0 : a ≠ b0 := G.ne_of_adj h
  have hne : (u ≠ v) ↔ (u.1 ≠ v.1) := ⟨fun h' h'' => h' (Subtype.ext h''), fun h' h'' => h' (h'' ▸ rfl)⟩
  rw [hne]
  unfold Xor
  by_cases huv : u.1 = v.1
  · simp [huv]
  · by_cases hu0 : u.1 = b0
    · have hv0 : v.1 ≠ b0 := fun h' => huv (hu0.trans h'.symm)
      rw [hu0] at huv ⊢
      by_cases h1 : G.Adj a v.1 <;> by_cases h2 : G.Adj b0 v.1 <;>
        simp_all [Ne.symm hab0, Ne.symm hv]
    · by_cases hv0 : v.1 = b0
      · rw [hv0] at huv ⊢
        by_cases h1 : G.Adj a u.1 <;> by_cases h2 : G.Adj b0 u.1 <;>
          simp_all [Ne.symm hab0, Ne.symm hu, G.adj_comm u.1 b0]
      · by_cases h1 : G.Adj a u.1 <;> by_cases h2 : G.Adj a v.1 <;> by_cases h3 : G.Adj b0 u.1 <;>
          by_cases h4 : G.Adj b0 v.1 <;> by_cases h5 : G.Adj u.1 v.1 <;>
          simp_all [Ne.symm hu, Ne.symm hv]

end

end QCertBench.PAULIYZ
