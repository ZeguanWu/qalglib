import QCertBench.CLUSTER.Statement
import QCertBench.GRAPHBASIS.Main

/-!
# CLUSTER: sanity checks

Direct computations, not part of the proof. They show that the definitions are the intended objects
on small clusters, that the eigenvalue bits are not trivial, and that the statement's hypotheses
(`ClusterEqs C κ φ` with a non-zero `φ`) can hold. The statement has no hypotheses beyond `d`, a
finite `C ⊆ ℤ^d`, bits `κ` and vectors.

* **The 1D cluster on 3 sites** `C_3 = {0, 1, 2} ⊆ ℤ`: its graph is the path `0 – 1 – 2`, it is
  connected, `S^{(C)} = S^{01} S^{12}`, and the cluster state has the entries of RBB03 Eq. (3),
  `|φ⟩_{C_3} = (|+⟩_1|0⟩_2|+⟩_3 + |−⟩_1|1⟩_2|−⟩_3)/√2` (the source labels the sites `1, 2, 3`).
* **A 2 × 2 patch of the 2D lattice** `{0, 1}²`: the four lattice edges (no diagonals), the four
  pairs of Eq. (5), connected, and `K^{(0,0)} = σ_x` at `(0,0)`, `σ_z` at `(1,0)` and `(0,1)`.
* **One `κ` shift** on `C_3`: flipping the middle site (`Δκ = (0, 1, 0)`) gives `σ_z^{(1)}`, and the
  flipped state obeys (1) with `κ = (0, 1, 0)`: `K^{(1)}` has the eigenvalue `-1`, `K^{(0)}` and
  `K^{(2)}` the eigenvalue `+1`.
* **`IsCluster` is not trivial**: `{0, 2} ⊆ ℤ` has no edges and is not connected.
-/

namespace QCertBench.CLUSTER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS

noncomputable section

/-! ## The 1D cluster on 3 sites -/

/-- `C_3 = {0, 1, 2} ⊆ ℤ¹`. -/
def chain3 : Finset (Site 1) := {![0], ![1], ![2]}

/-- The sites of `C_3` (RBB03's qubits `1, 2, 3`). -/
def c0 : chain3 := ⟨![0], by decide⟩
def c1 : chain3 := ⟨![1], by decide⟩
def c2 : chain3 := ⟨![2], by decide⟩

lemma chain3_cases (a : chain3) : a = c0 ∨ a = c1 ∨ a = c2 := by
  obtain ⟨v, hv⟩ := a
  simp only [chain3, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The graph of `C_3` is the path `0 – 1 – 2`. -/
lemma chain3_adj :
    (clusterGraph chain3).Adj c0 c1 ∧ (clusterGraph chain3).Adj c1 c2 ∧
      ¬ (clusterGraph chain3).Adj c0 c2 := by
  decide

lemma chain3_edgeFinset : (clusterGraph chain3).edgeFinset = {s(c0, c1), s(c1, c2)} := by
  decide

/-- The pairs of Eq. (5) on `C_3`: `(0, 1)` and `(1, 2)`. -/
lemma chain3_latticePairs : latticePairs chain3 = {(c0, c1), (c1, c2)} := by
  decide

/-- `C_3` is a cluster: its graph is connected. -/
lemma isCluster_chain3 : IsCluster chain3 := by
  have h : ∀ u : chain3, (clusterGraph chain3).Reachable c1 u := by
    intro u
    rcases chain3_cases u with rfl | rfl | rfl
    · exact chain3_adj.1.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact chain3_adj.2.1.reachable
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (h u).symm.trans (h v), ⟨c0⟩⟩

/-- `noncommProd` over equal `Finset`s. -/
lemma noncommProd_of_eq {α β : Type*} [Monoid β] {s t : Finset α} (h : s = t) (f : α → β)
    (hs : (s : Set α).Pairwise (Function.onFun Commute f)) :
    s.noncommProd f hs = t.noncommProd f (h ▸ hs) := by
  subst h
  rfl

/-- `S^{(C_3)} = S^{01} S^{12}`. -/
lemma entangler_chain3 : entangler chain3 = cz c0 c1 * cz c1 c2 := by
  unfold entangler
  rw [noncommProd_of_eq chain3_latticePairs, Finset.noncommProd_insert_of_notMem _ _ _ _
    (by decide), Finset.noncommProd_singleton]

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- **RBB03 Eq. (3) for `C_3`**: `⟨x|φ⟩_{C_3} = 2^{-3/2} (-1)^{x_0 x_1 + x_1 x_2}`, which is
`(|+⟩|0⟩|+⟩ + |−⟩|1⟩|−⟩)/√2`: the entry is `2^{-3/2}` when `x_1 = 0` (the term `|+⟩|0⟩|+⟩/√2`) and
`2^{-3/2} (-1)^{x_0} (-1)^{x_2}` when `x_1 = 1` (the term `|−⟩|1⟩|−⟩/√2`). -/
lemma clusterState_chain3 (x : VQubits chain3) :
    clusterState chain3 x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 3 *
      (if x c1 = 1 then (-1) ^ (x c0 : ℕ) * (-1) ^ (x c2 : ℕ) else 1) := by
  rw [clusterState, graphState_apply, chain3_edgeFinset, Finset.prod_pair (by decide)]
  have hcard : Fintype.card chain3 = 3 := by decide
  rw [hcard, mul_comm]
  congr 1
  show czSign c0 c1 x * czSign c1 c2 x = _
  unfold czSign
  rcases fin2_cases (x c0) with h0 | h0 <;> rcases fin2_cases (x c1) with h1 | h1 <;>
    rcases fin2_cases (x c2) with h2 | h2 <;> simp [h0, h1, h2]

/-! ## One `κ` shift on `C_3` -/

/-- Flip the middle site: `Δκ = (0, 1, 0)`. -/
def flip1 : chain3 → Fin 2 := fun a => if a = c1 then 1 else 0

/-- `⊗_a (σ_z^{(a)})^{Δκ_a} = σ_z^{(1)}` for `Δκ = (0, 1, 0)`. -/
lemma zFlip_flip1 : zFlip flip1 = onSet {c1} pauliZMat := by
  rw [zFlip, onSet]
  refine siteProd_congr fun a => ?_
  by_cases h : a = c1 <;> simp [flip1, h]

lemma kSign_flip1 (a : chain3) : kSign flip1 a = wSign {c1} a := by
  by_cases h : a = c1 <;> simp [kSign, wSign, flip1, h]

/-- **The flipped state obeys (1) with `κ = (0, 1, 0)`.** -/
lemma clusterEqs_flip1 : ClusterEqs chain3 flip1 (vact (zFlip flip1) (clusterState chain3)) := by
  intro a
  rw [zFlip_flip1, kSign_flip1]
  exact (eigenvalues chain3 (clusterGraph chain3)).2.1 {c1} a

/-- The eigenvalue bits are not trivial: `K^{(1)}` has the eigenvalue `-1` here, the others `+1`. -/
lemma kSign_flip1_values : kSign flip1 c1 = -1 ∧ kSign flip1 c0 = 1 ∧ kSign flip1 c2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [kSign, flip1, c0, c1, c2]

/-- The flipped state is not zero (so the hypothesis `ClusterEqs C κ φ` holds for a non-zero `φ`):
its entry at `x = 0` is `2^{-3/2}`. -/
lemma flip1_state_ne_zero : vact (zFlip flip1) (clusterState chain3) ≠ 0 := by
  rw [zFlip_flip1]
  intro h
  have hn := (graphStateBasis chain3 (clusterGraph chain3)).2.1 {c1} {c1}
  simp only [↓reduceIte] at hn
  have : graphBasis (clusterGraph chain3) {c1} = 0 := h
  rw [this, inner_zero_left] at hn
  exact zero_ne_one hn

/-! ## A 2 × 2 patch of the 2D lattice -/

/-- `{0, 1}² ⊆ ℤ²`. -/
def patch : Finset (Site 2) := {![0, 0], ![1, 0], ![0, 1], ![1, 1]}

def q00 : patch := ⟨![0, 0], by decide⟩
def q10 : patch := ⟨![1, 0], by decide⟩
def q01 : patch := ⟨![0, 1], by decide⟩
def q11 : patch := ⟨![1, 1], by decide⟩

lemma patch_cases (a : patch) : a = q00 ∨ a = q10 ∨ a = q01 ∨ a = q11 := by
  obtain ⟨v, hv⟩ := a
  simp only [patch, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The four lattice edges of the patch, and no diagonals. -/
lemma patch_adj :
    (clusterGraph patch).Adj q00 q10 ∧ (clusterGraph patch).Adj q00 q01 ∧
      (clusterGraph patch).Adj q10 q11 ∧ (clusterGraph patch).Adj q01 q11 ∧
      ¬ (clusterGraph patch).Adj q00 q11 ∧ ¬ (clusterGraph patch).Adj q10 q01 := by
  decide

lemma patch_edgeFinset :
    (clusterGraph patch).edgeFinset = {s(q00, q10), s(q00, q01), s(q10, q11), s(q01, q11)} := by
  decide

/-- The pairs of Eq. (5) on the patch: one per edge, oriented along `γ_2`. -/
lemma patch_latticePairs :
    latticePairs patch = {(q00, q10), (q00, q01), (q10, q11), (q01, q11)} := by
  decide

/-- The patch is a cluster: its graph is connected. -/
lemma isCluster_patch : IsCluster patch := by
  have h : ∀ u : patch, (clusterGraph patch).Reachable q00 u := by
    intro u
    rcases patch_cases u with rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact patch_adj.1.reachable
    · exact patch_adj.2.1.reachable
    · exact patch_adj.1.reachable.trans patch_adj.2.2.1.reachable
  exact (SimpleGraph.connected_iff _).2 ⟨fun u v => (h u).symm.trans (h v), ⟨q00⟩⟩

/-- `K^{(0,0)}` on the patch: `σ_x` at `(0,0)`, `σ_z` at `(1,0)` and `(0,1)`, `1` at `(1,1)`
(PAULI's labels `1 = X`, `3 = Z`, `0 = I`). -/
lemma corrLabel_patch_q00 :
    corrLabel (clusterGraph patch) q00 q00 = 1 ∧ corrLabel (clusterGraph patch) q00 q10 = 3 ∧
      corrLabel (clusterGraph patch) q00 q01 = 3 ∧ corrLabel (clusterGraph patch) q00 q11 = 0 := by
  decide

/-! ## `IsCluster` is not trivial -/

/-- `{0, 2} ⊆ ℤ¹`: two sites that are not lattice neighbours. -/
def gap : Finset (Site 1) := {![0], ![2]}

def g0 : gap := ⟨![0], by decide⟩
def g2 : gap := ⟨![2], by decide⟩

lemma gap_bot : clusterGraph gap = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  revert u v
  decide

/-- `{0, 2}` is not a cluster. -/
lemma not_isCluster_gap : ¬ IsCluster gap := by
  intro h
  have hr := h.preconnected g0 g2
  rw [gap_bot, SimpleGraph.reachable_bot] at hr
  exact absurd hr (by decide)

end

end QCertBench.CLUSTER
