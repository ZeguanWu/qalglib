import QCertBench.BACKTRACK.Basic

/-!
# BACKTRACK: the path from the root to a vertex

`IsAnc z x0`: `z` lies on the path from the root to `x0` (`z ⇝ x0` in `Mon18` (1), `x0` included): `z` is
`parent^[k] x0` for some `k ≤ ℓ(x0)`. The facts the proof of Lemma 6 uses: an ancestor that is not `x0`
has exactly one child on the path; a vertex off the path has no child on it; the root is on every path;
at most `ℓ(x0)` vertices other than the root are on it.
-/

namespace QCertBench.BACKTRACK

open scoped Classical

universe u

set_option linter.unusedSectionVars false

variable {V : Type u} [Fintype V] {root : V} {parent : V → V} {depth : V → ℕ}

variable (parent depth) in
/-- `z` is on the path from the root to `x0`, `x0` included. -/
def IsAnc (z x0 : V) : Prop := ∃ k ≤ depth x0, parent^[k] x0 = z

namespace IsRootedTree

variable (ht : IsRootedTree root parent depth)
include ht

lemma depth_iterate (x0 : V) {k : ℕ} (hk : k ≤ depth x0) :
    depth (parent^[k] x0) = depth x0 - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hne : parent^[k] x0 ≠ root := fun h => by
      rw [h, ht.depth_root] at h1
      omega
    have h2 := ht.depth_parent _ hne
    omega

lemma anc_depth {z x0 : V} (h : IsAnc parent depth z x0) :
    ∃ k ≤ depth x0, parent^[k] x0 = z ∧ depth z = depth x0 - k := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, hk, rfl, ht.depth_iterate x0 hk⟩

lemma anc_eq_of_depth {x0 z z' : V} (hz : IsAnc parent depth z x0)
    (hz' : IsAnc parent depth z' x0) (h : depth z = depth z') : z = z' := by
  obtain ⟨k, hk, rfl, hd⟩ := ht.anc_depth hz
  obtain ⟨k', hk', rfl, hd'⟩ := ht.anc_depth hz'
  have : k = k' := by omega
  rw [this]

lemma anc_self (x0 : V) : IsAnc parent depth x0 x0 := ⟨0, Nat.zero_le _, rfl⟩

lemma anc_root (x0 : V) : IsAnc parent depth root x0 := by
  refine ⟨depth x0, le_rfl, ht.eq_root_of_depth_eq_zero ?_⟩
  rw [ht.depth_iterate x0 le_rfl, Nat.sub_self]

lemma anc_parent {x0 z : V} (hz : IsAnc parent depth z x0) (hzr : z ≠ root) :
    IsAnc parent depth (parent z) x0 := by
  obtain ⟨k, hk, rfl, hd⟩ := ht.anc_depth hz
  have h0 : depth (parent^[k] x0) ≠ 0 := fun h => hzr (ht.eq_root_of_depth_eq_zero h)
  exact ⟨k + 1, by omega, Function.iterate_succ_apply' parent k x0⟩

/-- An ancestor of `x0` other than `x0` has a child on the path. -/
lemma anc_child_exists {x0 x : V} (hx : IsAnc parent depth x x0) (hne : x ≠ x0) :
    ∃ y ∈ children root parent x, IsAnc parent depth y x0 := by
  obtain ⟨k, hk, rfl, hd⟩ := ht.anc_depth hx
  cases k with
  | zero => exact (hne rfl).elim
  | succ k =>
    refine ⟨parent^[k] x0, mem_children.2 ⟨fun h => ?_, ?_⟩, k, by omega, rfl⟩
    · have := ht.depth_iterate x0 (k := k) (by omega)
      rw [h, ht.depth_root] at this
      omega
    · exact (Function.iterate_succ_apply' parent k x0).symm

/-- Two children of one vertex on the same path are equal. -/
lemma anc_child_unique {x0 x y y' : V} (hy : y ∈ children root parent x)
    (hy' : y' ∈ children root parent x) (ha : IsAnc parent depth y x0)
    (ha' : IsAnc parent depth y' x0) : y = y' :=
  ht.anc_eq_of_depth ha ha' (by rw [ht.depth_child hy, ht.depth_child hy'])

/-- A vertex off the path has no child on it. -/
lemma not_anc_child {x0 x y : V} (hx : ¬ IsAnc parent depth x x0) (hy : y ∈ children root parent x) :
    ¬ IsAnc parent depth y x0 := fun ha => by
  rw [mem_children] at hy
  have := ht.anc_parent ha hy.1
  rw [hy.2] at this
  exact hx this

/-- At most `ℓ(x0)` vertices other than the root are on the path. -/
lemma card_anc_le (x0 : V) :
    (Finset.univ.filter fun z => z ≠ root ∧ IsAnc parent depth z x0).card ≤ depth x0 := by
  classical
  have hsub : (Finset.univ.filter fun z => z ≠ root ∧ IsAnc parent depth z x0) ⊆
      (Finset.range (depth x0)).image fun k => parent^[k] x0 := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨k, hk, rfl, hd⟩ := ht.anc_depth hz.2
    refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 ?_, rfl⟩
    rcases Nat.lt_or_eq_of_le hk with h | h
    · exact h
    · exfalso
      apply hz.1
      apply ht.eq_root_of_depth_eq_zero
      rw [hd, h, Nat.sub_self]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

end IsRootedTree

end QCertBench.BACKTRACK
