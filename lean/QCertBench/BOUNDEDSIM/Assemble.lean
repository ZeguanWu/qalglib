import QCertBench.BOUNDEDSIM.Build
import QCertBench.BOUNDEDSIM.Statement

/-!
# BOUNDEDSIM: Theorem 3

* `topNet`: the network below a root that is an inner vertex, for given targets on its upper index `e₀`; its vectors are
  the contractions `⟨h_k|ψ⟩` (`vec_topNet`).
* `normalBelow_netBelow`, `bondsBelow_netBelow` (and for `topNet`): across the edge above every inner vertex, the
  network's vectors are the Schmidt vectors `u_k` (with `ξ_k` on the other side), and the index has range `χ`.
* `dim_netBelow`, `dim_topNet`: the largest index range is `max(2, χ's of the inner edges)`.
* `theorem3`: the root case analysis. Both roots inner: `e₀` carries the Schmidt vectors of `left` against the `ξ_k`
  (VDVB07 (34)–(35)). A root leaf `a`: `e₀` carries the physical index of `a`, and the other root's vectors are
  `⟨i|_a ψ⟩` (VDVB07 case (B), (30)–(33)). Two root leaves would mean two qubits.
-/

namespace QCertBench.BOUNDEDSIM

open Matrix QCertBench.ENTWIDTH QCertBench.VREG

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (ψ : VState V)

/-! ## The roots -/

/-- **The network below a root that is an inner vertex**, with the coefficients for the targets `h_k` on `e₀`. -/
def topNet : (t : BTree V) → isInner t = true → (d : ℕ) → (Fin d → VQubits V → ℂ) → Net t d
  | .leaf _, ht, _, _ => absurd ht (by simp [isInner])
  | .node l r, _, d, h => .node d (netBelow ψ l) (netBelow ψ r) (coef ψ l r h)

lemma vec_topNet (l r : BTree V) (hnd : (BTree.node l r).leaves.Nodup) {d : ℕ} (h : Fin d → VQubits V → ℂ)
    (hh : ∀ k, DependsOn (lv (.node l r) : Set V)ᶜ (h k)) (k : Fin d) (x : VQubits V) :
    (topNet ψ (.node l r) rfl d h).vec k x = pip (· ∉ lv (.node l r)) (h k) (fun y => ψ y) x := by
  have hnd' := hnd
  simp only [BTree.leaves] at hnd'
  simp only [topNet, Net.vec, vec_netBelow ψ l (List.nodup_append.1 hnd').1,
    vec_netBelow ψ r (List.nodup_append.1 hnd').2.1]
  exact (pip_node ψ l r hnd h hh k x).symm

/-! ## Normal form and bonds -/

lemma schmidtForm_su (A : Finset V) : SchmidtForm A ψ (su A ψ) :=
  ⟨dependsOn_su A ψ, orth_su A ψ, sxi A ψ, dependsOn_sxi A ψ, orth_sxi A ψ, expand_schmidt A ψ⟩

lemma vec_netBelow_node (l r : BTree V) (hnd : (BTree.node l r).leaves.Nodup) :
    (netBelow ψ (.node l r)).vec = su (lv (.node l r)) ψ := by
  funext k x
  exact vec_netBelow ψ _ hnd k x

lemma schmidtForm_child (t : BTree V) (hnd : t.leaves.Nodup) (ht : isInner t = true) :
    SchmidtForm t.leaves.toFinset ψ (netBelow ψ t).vec := by
  cases t with
  | leaf _ => simp [isInner] at ht
  | node l r =>
    rw [vec_netBelow_node ψ l r hnd]
    exact schmidtForm_su ψ _

lemma dimOf_inner (t : BTree V) (ht : isInner t = true) : dimOf ψ t = cutRank t.leaves.toFinset ψ := by
  cases t with
  | leaf _ => simp [isInner] at ht
  | node l r => rfl

theorem normalBelow_netBelow : ∀ t : BTree V, t.leaves.Nodup → (netBelow ψ t).NormalBelow ψ
  | .leaf _, _ => trivial
  | .node l r, hnd => by
    have hnd' := hnd
    simp only [BTree.leaves] at hnd'
    have hl := (List.nodup_append.1 hnd').1
    have hr := (List.nodup_append.1 hnd').2.1
    exact ⟨schmidtForm_child ψ l hl, schmidtForm_child ψ r hr, normalBelow_netBelow l hl, normalBelow_netBelow r hr⟩

theorem bondsBelow_netBelow : ∀ t : BTree V, (netBelow ψ t).BondsBelow ψ
  | .leaf _ => trivial
  | .node l r => ⟨dimOf_inner ψ l, dimOf_inner ψ r, bondsBelow_netBelow l, bondsBelow_netBelow r⟩

lemma normalBelow_topNet (l r : BTree V) (hnd : (BTree.node l r).leaves.Nodup) {d : ℕ}
    (h : Fin d → VQubits V → ℂ) : (topNet ψ (.node l r) rfl d h).NormalBelow ψ := by
  have hnd' := hnd
  simp only [BTree.leaves] at hnd'
  have hl := (List.nodup_append.1 hnd').1
  have hr := (List.nodup_append.1 hnd').2.1
  exact ⟨schmidtForm_child ψ l hl, schmidtForm_child ψ r hr, normalBelow_netBelow ψ l hl, normalBelow_netBelow ψ r hr⟩

lemma bondsBelow_topNet (l r : BTree V) {d : ℕ} (h : Fin d → VQubits V → ℂ) :
    (topNet ψ (.node l r) rfl d h).BondsBelow ψ :=
  ⟨dimOf_inner ψ l, dimOf_inner ψ r, bondsBelow_netBelow ψ l, bondsBelow_netBelow ψ r⟩

/-! ## The dimension -/

/-- The largest Schmidt rank across an inner edge strictly below `t`. -/
def lowSup (t : BTree V) : ℕ :=
  (((t.lower.filter fun s => isInner s).map fun s => s.leaves.toFinset).toFinset).sup fun A => cutRank A ψ

/-- The largest Schmidt rank across an inner edge at or below the edge above `t`. -/
def contrib (t : BTree V) : ℕ :=
  if isInner t = true then max (cutRank t.leaves.toFinset ψ) (lowSup ψ t) else 0

lemma lowSup_leaf (a : V) : lowSup ψ (.leaf a) = 0 := by
  simp [lowSup, BTree.lower]

lemma lowSup_node (l r : BTree V) : lowSup ψ (.node l r) = max (contrib ψ l) (contrib ψ r) := by
  have key : ∀ c : BTree V, (((c :: c.lower).filter fun s => isInner s).map fun s => s.leaves.toFinset).toFinset.sup
      (fun A => cutRank A ψ) = contrib ψ c := by
    intro c
    cases c with
    | leaf a => simp [contrib, isInner, BTree.lower]
    | node l' r' =>
      simp only [List.filter_cons, isInner, ↓reduceIte, List.map_cons, List.toFinset_cons, Finset.sup_insert,
        contrib]
      rfl
  simp only [lowSup, BTree.lower, List.filter_append, List.map_append, List.toFinset_append, Finset.sup_union]
  rw [key l, key r]

lemma dim_child (c : BTree V)
    (ih : (netBelow ψ c).dim = if isInner c = true then max 2 (max (cutRank c.leaves.toFinset ψ) (lowSup ψ c)) else 0) :
    max (dimOf ψ c) (netBelow ψ c).dim = max 2 (contrib ψ c) := by
  cases c with
  | leaf a =>
    simp [dimOf, contrib, isInner] at ih ⊢
    omega
  | node l r =>
    simp only [isInner, ↓reduceIte] at ih
    simp only [contrib, isInner, ↓reduceIte]
    have hd : dimOf ψ (BTree.node l r) = cutRank (BTree.node l r).leaves.toFinset ψ := rfl
    omega

theorem dim_netBelow : ∀ t : BTree V,
    (netBelow ψ t).dim = if isInner t = true then max 2 (max (cutRank t.leaves.toFinset ψ) (lowSup ψ t)) else 0
  | .leaf _ => rfl
  | .node l r => by
    have hl := dim_child ψ l (dim_netBelow l)
    have hr := dim_child ψ r (dim_netBelow r)
    simp only [netBelow, Net.dim, isInner, ↓reduceIte, lowSup_node]
    simp only [dimOf, lv] at hl hr ⊢
    omega

lemma dim_topNet (l r : BTree V) {d : ℕ} (h : Fin d → VQubits V → ℂ) :
    (topNet ψ (.node l r) rfl d h).dim = max d (max 2 (lowSup ψ (.node l r))) := by
  have hl := dim_child ψ l (dim_netBelow ψ l)
  have hr := dim_child ψ r (dim_netBelow ψ r)
  simp only [topNet, Net.dim, lowSup_node]
  simp only [dimOf, lv] at hl hr ⊢
  omega

/-! ## Theorem 3 -/

omit [Fintype V] in
lemma not_mem_iff {L R : BTree V} (hnd : (L.leaves ++ R.leaves).Nodup) (hcomp : ∀ v, v ∈ L.leaves ++ R.leaves)
    (a : V) : a ∉ R.leaves.toFinset ↔ a ∈ L.leaves.toFinset := by
  simp only [List.mem_toFinset]
  constructor
  · intro h
    rcases List.mem_append.1 (hcomp a) with h' | h'
    · exact h'
    · exact absurd h' h
  · intro h h'
    exact (List.nodup_append.1 hnd).2.2 a h a h' rfl

lemma maxInner_eq (L R : BTree V) (hnd : (L.leaves ++ R.leaves).Nodup) (hcomp : ∀ v, v ∈ L.leaves ++ R.leaves) :
    maxInner ⟨L, R, hnd, hcomp⟩ ψ =
      max (if isInner L = true ∧ isInner R = true then cutRank L.leaves.toFinset ψ else 0)
        (max (lowSup ψ L) (lowSup ψ R)) := by
  simp only [maxInner, innerCuts, List.filter_append, List.map_append, List.toFinset_append, Finset.sup_union]
  split_ifs <;> simp [lowSup]

/-- **VDVB07 Theorem 3** (with Eq. (19) as its proof supports it). -/
theorem theorem3 : Theorem3 := by
  intro V _ _ T ψ hcard _
  obtain ⟨L, R, hnd, hcomp⟩ := T
  have hiff := not_mem_iff hnd hcomp
  have hiff' : ∀ a, a ∉ L.leaves.toFinset ↔ a ∈ R.leaves.toFinset := by
    have hnd2 : (R.leaves ++ L.leaves).Nodup := List.nodup_append_comm.1 hnd
    exact not_mem_iff hnd2 fun v => List.mem_append.2 ((List.mem_append.1 (hcomp v)).symm)
  have hndL : L.leaves.Nodup := (List.nodup_append.1 hnd).1
  have hndR : R.leaves.Nodup := (List.nodup_append.1 hnd).2.1
  rw [maxInner_eq ψ L R hnd hcomp]
  cases L with
  | leaf a =>
    cases R with
    | leaf b =>
      exfalso
      have hsub : (Finset.univ : Finset V) ⊆ {a, b} := fun v _ => by
        rcases List.mem_append.1 (hcomp v) with h | h <;> simp_all [BTree.leaves]
      have := (Finset.card_le_card hsub).trans (Finset.card_le_two (a := a) (b := b))
      rw [Finset.card_univ] at this
      omega
    | node rl rr =>
      refine ⟨⟨2, .leaf a, topNet ψ (.node rl rr) rfl 2 (ket a)⟩, ?_, ?_, ?_, ?_⟩
      · intro x
        simp only [TTN.state, Net.vec]
        rw [expand_one (p := (· ∉ (BTree.node rl rr).leaves.toFinset)) a
          (fun b => by rw [hiff]; simp [BTree.leaves]) (fun y => ψ y) x]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [vec_topNet ψ rl rr hndR (ket a) (fun i => ?_) i x]
        · rfl
        · refine (dependsOn_ket a i).mono fun b hb => ?_
          rw [Set.mem_singleton_iff] at hb
          subst hb
          simp only [Set.mem_compl_iff, Finset.mem_coe]
          rw [← hiff']
          simp [BTree.leaves]
      · exact ⟨trivial, normalBelow_topNet ψ rl rr hndR _, fun h => by simp [isInner] at h⟩
      · exact ⟨trivial, bondsBelow_topNet ψ rl rr _, fun h => by simp [isInner] at h⟩
      · simp only [TTN.dim, Net.dim, dim_topNet, lowSup_leaf, isInner]
        simp
  | node ll lr =>
    cases R with
    | leaf b =>
      refine ⟨⟨2, topNet ψ (.node ll lr) rfl 2 (ket b), .leaf b⟩, ?_, ?_, ?_, ?_⟩
      · intro x
        simp only [TTN.state, Net.vec]
        rw [expand_one (p := (· ∉ (BTree.node ll lr).leaves.toFinset)) b
          (fun c => by rw [hiff']; simp [BTree.leaves]) (fun y => ψ y) x]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [vec_topNet ψ ll lr hndL (ket b) (fun i => ?_) i x]
        · simp only [ket]
          ring
        · refine (dependsOn_ket b i).mono fun c hc => ?_
          rw [Set.mem_singleton_iff] at hc
          subst hc
          simp only [Set.mem_compl_iff, Finset.mem_coe]
          rw [← hiff]
          simp [BTree.leaves]
      · exact ⟨normalBelow_topNet ψ ll lr hndL _, trivial, fun _ h => by simp [isInner] at h⟩
      · exact ⟨bondsBelow_topNet ψ ll lr _, trivial, fun _ h => by simp [isInner] at h⟩
      · simp only [TTN.dim, Net.dim, dim_topNet, lowSup_leaf, isInner]
        simp
    | node rl rr =>
      set A := (BTree.node ll lr).leaves.toFinset
      refine ⟨⟨dimOf ψ (.node ll lr), netBelow ψ (.node ll lr),
        topNet ψ (.node rl rr) rfl (dimOf ψ (.node ll lr)) (su A ψ)⟩, ?_, ?_, ?_, ?_⟩
      · intro x
        simp only [TTN.state]
        rw [expand_schmidt A ψ x]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [vec_netBelow ψ _ hndL k x]
        rw [vec_topNet ψ rl rr hndR (d := dimOf ψ (.node ll lr)) (su A ψ) (fun k => ?_) k x]
        · simp only [sxi]
          rw [pip_congr (fun a => (hiff a).symm)]
          rfl
        · refine (dependsOn_su A ψ k).mono fun a ha => ?_
          simp only [Set.mem_compl_iff, Finset.mem_coe]
          rw [hiff]
          exact ha
      · refine ⟨normalBelow_netBelow ψ _ hndL, normalBelow_topNet ψ rl rr hndR _, fun _ _ => ⟨?_, ?_⟩⟩
        · rw [vec_netBelow_node ψ ll lr hndL]
          exact orth_su A ψ
        · have : (topNet ψ (.node rl rr) rfl (dimOf ψ (.node ll lr)) (su A ψ)).vec = sxi A ψ := by
            funext k x
            rw [vec_topNet ψ rl rr hndR (d := dimOf ψ (.node ll lr)) (su A ψ) (fun k => ?_) k x]
            · simp only [sxi]
              rw [pip_congr (fun a => (hiff a).symm)]
            · refine (dependsOn_su A ψ k).mono fun a ha => ?_
              simp only [Set.mem_compl_iff, Finset.mem_coe]
              rw [hiff]
              exact ha
          rw [this]
          exact orth_sxi A ψ
      · exact ⟨bondsBelow_netBelow ψ _, bondsBelow_topNet ψ rl rr _, fun _ _ => rfl⟩
      · have h1 := dim_netBelow ψ (.node ll lr)
        have h2 := dim_topNet ψ rl rr (d := dimOf ψ (.node ll lr)) (su A ψ)
        simp only [isInner, ↓reduceIte] at h1
        simp only [TTN.dim, isInner, and_self, ↓reduceIte]
        rw [h1, h2]
        simp only [A, dimOf, lv]
        omega

end

end QCertBench.BOUNDEDSIM
