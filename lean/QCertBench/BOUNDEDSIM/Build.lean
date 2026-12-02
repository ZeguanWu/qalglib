import QCertBench.BOUNDEDSIM.Schmidt

/-!
# BOUNDEDSIM: the network of VDVB07's proof

For a vector `ψ` and a rooted full binary tree `t` (part of a subcubic tree), with `A_t` the qubits below `t`:
* `wfam ψ t`: the vectors on `A_t` that the network below `t` should produce: the basis `|i⟩_a` at a leaf `a`, and the
  Schmidt vectors `u_k` of `ψ` across `(A_t, V ∖ A_t)` at an inner vertex (VDVB07's `|ψ^k_{X₁∪X₂}⟩`, (29)).
* `expand_two` (VDVB07 (24)–(27)): `ψ = Σ_{i,j} w^l_i w^r_j G_{ij}` with `G_{ij} = ⟨w^l_i w^r_j|ψ⟩`, a vector on the qubits
  off `A_l ∪ A_r`.
* `pip_node`: a contraction `⟨h|ψ⟩_{V∖A_t}` with `h` on `V ∖ A_t` is `Σ_{i,j} B_{ij} w^l_i w^r_j` with constant
  coefficients `B_{ij} = ⟨h|G_{ij}⟩` (VDVB07's tensor `B^{ijk}`, (28)).
* `netBelow ψ t`: the network below `t`, with these coefficients for the targets `u_k = ⟨λ_k⁻¹ ξ_k|ψ⟩` (`su_eq_pip`);
  `vec_netBelow`: its vectors are `wfam ψ t`.
-/

namespace QCertBench.BOUNDEDSIM

open Matrix QCertBench.ENTWIDTH QCertBench.VREG

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (ψ : VState V)

/-- The qubits below a vertex. -/
abbrev lv (t : BTree V) : Finset V := t.leaves.toFinset

/-- The range of the index above a vertex in the network of the proof: `2` at a leaf, the Schmidt rank across the edge
above an inner vertex. -/
def dimOf : BTree V → ℕ
  | .leaf _ => 2
  | .node l r => cutRank (lv (.node l r)) ψ

/-- The vectors the network below a vertex produces: `|i⟩_a` at a leaf `a`, the Schmidt vectors `u_k` across the edge
above an inner vertex. -/
def wfam : (t : BTree V) → Fin (dimOf ψ t) → VQubits V → ℂ
  | .leaf a => ket a
  | .node l r => su (lv (.node l r)) ψ

lemma dependsOn_wfam (t : BTree V) (i : Fin (dimOf ψ t)) : DependsOn (lv t : Set V) (wfam ψ t i) := by
  cases t with
  | leaf a =>
    have hset : (lv (BTree.leaf a) : Set V) = {a} := by simp [lv, BTree.leaves]
    rw [hset]
    exact dependsOn_ket a i
  | node l r => exact dependsOn_su _ ψ i

/-- `ψ` expands in `wfam ψ t` on the qubits below `t`. -/
lemma expand_wfam (t : BTree V) (x : VQubits V) :
    ψ x = ∑ i, wfam ψ t i x * pip (· ∈ lv t) (wfam ψ t i) (fun y => ψ y) x := by
  cases t with
  | leaf a => exact expand_one a (fun b => by simp [lv, BTree.leaves]) (fun y => ψ y) x
  | node l r => exact expand_schmidt (lv (.node l r)) ψ x

omit [Fintype V] in
lemma lv_node (l r : BTree V) : lv (.node l r) = lv l ∪ lv r := by
  simp [lv, BTree.leaves, List.toFinset_append]

omit [Fintype V] in
lemma disjoint_lv {l r : BTree V} (hnd : (BTree.node l r).leaves.Nodup) : Disjoint (lv l) (lv r) := by
  rw [Finset.disjoint_left]
  intro a hal har
  simp only [BTree.leaves] at hnd
  exact (List.nodup_append.1 hnd).2.2 a (List.mem_toFinset.1 hal) a (List.mem_toFinset.1 har) rfl

/-! ## Two children -/

/-- `G_{ij} = ⟨w^l_i|⟨w^r_j|ψ⟩⟩`, a vector on the qubits off `A_l ∪ A_r`. -/
def gco (l r : BTree V) (i : Fin (dimOf ψ l)) (j : Fin (dimOf ψ r)) : VQubits V → ℂ :=
  pip (· ∈ lv l) (wfam ψ l i) (pip (· ∈ lv r) (wfam ψ r j) fun y => ψ y)

lemma dependsOn_gco (l r : BTree V) (i : Fin (dimOf ψ l)) (j : Fin (dimOf ψ r)) :
    DependsOn (lv (.node l r) : Set V)ᶜ (gco ψ l r i j) := by
  have h1 := dependsOn_pip (p := (· ∈ lv r)) (dependsOn_wfam ψ r j) (dependsOn_univ fun y => ψ y)
  have h2 := dependsOn_pip (p := (· ∈ lv l)) (dependsOn_wfam ψ l i) h1
  refine h2.mono fun a ha => ?_
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_univ] at ha
  simp only [Set.mem_compl_iff, Finset.mem_coe, lv_node, Finset.mem_union, not_or]
  rcases ha with ⟨h | h, hl⟩
  · exact absurd h hl
  · exact ⟨hl, h.2⟩

/-- **VDVB07 (24)–(27)**: `ψ = Σ_{i,j} w^l_i w^r_j G_{ij}`. -/
lemma expand_two (l r : BTree V) (hd : Disjoint (lv l) (lv r)) (x : VQubits V) :
    ψ x = ∑ i, ∑ j, wfam ψ l i x * wfam ψ r j x * gco ψ l r i j x := by
  rw [expand_wfam ψ l x]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : (fun y => ψ y) = fun y => ∑ j, wfam ψ r j y * pip (· ∈ lv r) (wfam ψ r j) (fun y => ψ y) y :=
    funext (expand_wfam ψ r)
  have hdisj : ∀ a ∈ (lv r : Set V), ¬ a ∈ lv l := fun a ha hl =>
    Finset.disjoint_left.1 hd hl (Finset.mem_coe.1 ha)
  rw [hr, pip_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pip_mul_left (dependsOn_wfam ψ r j) hdisj, ← mul_assoc]
  rfl

/-- **The coefficients of VDVB07's tensor** (28): `B_{ijk} = ⟨h_k|G_{ij}⟩` (a constant), for target vectors `h_k` on the
qubits off `A_l ∪ A_r`. -/
def coef (l r : BTree V) {d : ℕ} (h : Fin d → VQubits V → ℂ) (i : Fin (dimOf ψ l)) (j : Fin (dimOf ψ r))
    (k : Fin d) : ℂ :=
  pip (· ∉ lv (.node l r)) (h k) (gco ψ l r i j) fun _ => 0

/-- **A contraction of `ψ` over the qubits off `A_l ∪ A_r` is a combination of the `w^l_i w^r_j`** with the coefficients
`coef`. -/
lemma pip_node (l r : BTree V) (hnd : (BTree.node l r).leaves.Nodup) {d : ℕ} (h : Fin d → VQubits V → ℂ)
    (hh : ∀ k, DependsOn (lv (.node l r) : Set V)ᶜ (h k)) (k : Fin d) (x : VQubits V) :
    pip (· ∉ lv (.node l r)) (h k) (fun y => ψ y) x =
      ∑ i, ∑ j, coef ψ l r h i j k * wfam ψ l i x * wfam ψ r j x := by
  have hd := disjoint_lv hnd
  have he : (fun y => ψ y) = fun y => ∑ i, ∑ j, wfam ψ l i y * wfam ψ r j y * gco ψ l r i j y :=
    funext (expand_two ψ l r hd)
  have hout : ∀ a ∈ (lv (.node l r) : Set V), ¬ a ∉ lv (.node l r) := fun a ha h => h (Finset.mem_coe.1 ha)
  rw [he, pip_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pip_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hφ : DependsOn (lv (.node l r) : Set V) fun y => wfam ψ l i y * wfam ψ r j y := by
    have := (dependsOn_wfam ψ l i).mul (dependsOn_wfam ψ r j)
    refine this.mono fun a ha => ?_
    rw [Finset.mem_coe, lv_node, Finset.mem_union]
    exact ha
  rw [pip_mul_left hφ hout]
  have hconst : DependsOn ∅ (pip (· ∉ lv (.node l r)) (h k) (gco ψ l r i j)) := by
    have := dependsOn_pip (p := (· ∉ lv (.node l r))) (hh k) (dependsOn_gco ψ l r i j)
    refine this.mono fun a ha => ?_
    simp only [Set.mem_sdiff, Set.mem_union, or_self, Set.mem_compl_iff, Finset.mem_coe, Set.mem_ofPred_eq] at ha
    exact absurd ha.1 ha.2
  rw [coef, hconst.const x fun _ => 0]
  ring

/-! ## The network below a vertex -/

/-- The targets `λ_k⁻¹ ξ_k` across a cut, whose contractions with `ψ` are the Schmidt vectors `u_k`. -/
def hxi (A : Finset V) (k : Fin (cutRank A ψ)) : VQubits V → ℂ :=
  fun y => ((lam A ψ k : ℂ))⁻¹ * sxi A ψ k y

lemma dependsOn_hxi (A : Finset V) (k : Fin (cutRank A ψ)) : DependsOn (A : Set V)ᶜ (hxi ψ A k) := by
  intro x y h
  simp only [hxi]
  rw [dependsOn_sxi A ψ k x y h]

/-- **The network below a vertex in VDVB07's proof**: at an inner vertex with children `l`, `r`, the tensor
`B_{ijk} = ⟨λ_k⁻¹ ξ_k|G_{ij}⟩`, whose upper index ranges over the Schmidt rank. -/
def netBelow : (t : BTree V) → Net t (dimOf ψ t)
  | .leaf a => .leaf a
  | .node l r => .node (dimOf ψ (.node l r)) (netBelow l) (netBelow r) (coef ψ l r (hxi ψ (lv (.node l r))))

/-- **The vectors of the network below a vertex are `wfam`**: the basis at a leaf, the Schmidt vectors at an inner
vertex (VDVB07 (29)). -/
theorem vec_netBelow : ∀ (t : BTree V), t.leaves.Nodup → ∀ i x, (netBelow ψ t).vec i x = wfam ψ t i x
  | .leaf _, _, _, _ => rfl
  | .node l r, hnd, k, x => by
    have hnd' := hnd
    simp only [BTree.leaves] at hnd'
    have hl := vec_netBelow l (List.nodup_append.1 hnd').1
    have hr := vec_netBelow r (List.nodup_append.1 hnd').2.1
    simp only [netBelow, Net.vec, hl, hr]
    exact (pip_node ψ l r hnd (hxi ψ (lv (.node l r))) (dependsOn_hxi ψ _) k x).symm.trans
      (su_eq_pip (lv (.node l r)) ψ k x).symm

end

end QCertBench.BOUNDEDSIM
