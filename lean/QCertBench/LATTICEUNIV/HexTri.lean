import QCertBench.LATTICEUNIV.Coords

/-!
# LATTICEUNIV: Fig. 2 (a) → (b), hexagonal to triangular

`σ_y` on every `A` site of the hexagonal patch of side `d` (the squares of Fig. 2(a)), in any order: the `A` sites are
pairwise non-adjacent, so the `B` sites `p ≠ q` end adjacent iff they have an odd number of common `A` neighbours.
`A(r)` is adjacent to `B(p)` iff `p − r ∈ {(0, 0), (1, 0), (0, 1)}`, so `B(p)` and `B(q)` have the one common `A`
neighbour `A(min p q)` (componentwise) when `p` and `q` are neighbours in the triangular lattice, and none otherwise;
`A(min p q)` lies in the patch with `p` and `q` (`hex_common`). So the `B` sites carry the triangular patch of side
`d`, and the `A` sites are reset to `|0⟩`.
-/

namespace QCertBench.LATTICEUNIV

open QCertBench.CIRCUIT QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.UNIVRESOURCE

noncomputable section

/-- The `A` sites of the hexagonal patch of side `d`. -/
def hexA (d : ℕ) : Finset (Fin (2 * (d * d))) := Finset.univ.filter fun k => (hexCoord d k).1 = 0

/-- The `B` sites, the output set of (a) → (b): `B(i, j)` holds the site `(i, j)` of the triangular patch. -/
def hexB (d : ℕ) : Fin (d * d) ↪ Fin (2 * (d * d)) := ⟨hexIdx d 1, hexIdx_injective d 1⟩

lemma hexCoord_hexB (d : ℕ) (k : Fin (d * d)) : hexCoord d (hexB d k) = (1, blockCoord d k) :=
  hexCoord_hexIdx d 1 k

/-- **The common `A` neighbours** of `B(p)` and `B(q)`, `p ≠ q`: `A(r)` with `p − r, q − r ∈ {(0, 0), (1, 0), (0, 1)}`
iff `p ~ q` in the triangular lattice and `r = min p q`. -/
lemma hex_common (p q r : ℤ × ℤ) (hpq : p ≠ q) :
    (((p.1 - r.1 = 0 ∧ p.2 - r.2 = 0) ∨ (p.1 - r.1 = 1 ∧ p.2 - r.2 = 0) ∨ (p.1 - r.1 = 0 ∧ p.2 - r.2 = 1)) ∧
      ((q.1 - r.1 = 0 ∧ q.2 - r.2 = 0) ∨ (q.1 - r.1 = 1 ∧ q.2 - r.2 = 0) ∨ (q.1 - r.1 = 0 ∧ q.2 - r.2 = 1))) ↔
      triLattice.Adj p q ∧ r = (min p.1 q.1, min p.2 q.2) := by
  rw [triAdj_iff, Prod.ext_iff]
  have : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext h.1 h.2)
  simp only
  omega

lemma hexA_indep (d : ℕ) : ∀ s ∈ (hexA d).toList, ∀ t ∈ (hexA d).toList, ¬ (hexPatch d).Adj s t := by
  intro s hs t ht h
  rw [Finset.mem_toList, hexA, Finset.mem_filter] at hs ht
  have h' : hexLattice.Adj (hexCoord d s) (hexCoord d t) := h
  rw [hexAdj_iff, hs.2, ht.2] at h'
  rcases h' with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> exact absurd h1 (by decide)

lemma hexB_not_mem (d : ℕ) (k : Fin (d * d)) : hexB d k ∉ (hexA d).toList := by
  rw [Finset.mem_toList, hexA, Finset.mem_filter, hexCoord_hexB]
  simp

/-- The number of common `A` neighbours of two `B` sites. -/
lemma hex_count (d : ℕ) (i i' : Fin (d * d)) (hii : i ≠ i') :
    ((hexA d).filter fun s => (hexPatch d).Adj s (hexB d i) ∧ (hexPatch d).Adj s (hexB d i')).card =
      if triLattice.Adj (blockCoord d i) (blockCoord d i') then 1 else 0 := by
  set p := blockCoord d i
  set q := blockCoord d i'
  have hpq : p ≠ q := fun h => hii (blockCoord_injective d h)
  have hmem : ∀ s, s ∈ (hexA d).filter (fun s => (hexPatch d).Adj s (hexB d i) ∧ (hexPatch d).Adj s (hexB d i')) ↔
      (hexCoord d s).1 = 0 ∧ triLattice.Adj p q ∧ (hexCoord d s).2 = (min p.1 q.1, min p.2 q.2) := by
    intro s
    rw [hexA, Finset.filter_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change (hexCoord d s).1 = 0 ∧ hexLattice.Adj (hexCoord d s) (hexCoord d (hexB d i)) ∧
      hexLattice.Adj (hexCoord d s) (hexCoord d (hexB d i')) ↔ _
    rw [hexCoord_hexB, hexCoord_hexB, hexAdj_iff, hexAdj_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩
      have h1' := h1.resolve_right fun h => by simp at h
      have h2' := h2.resolve_right fun h => by simp at h
      exact ⟨h0, (hex_common p q _ hpq).1 ⟨h1'.2.2, h2'.2.2⟩⟩
    · rintro ⟨h0, h⟩
      have hc := (hex_common p q _ hpq).2 h
      exact ⟨h0, Or.inl ⟨h0, rfl, hc.1⟩, Or.inl ⟨h0, rfl, hc.2⟩⟩
  by_cases hadj : triLattice.Adj p q
  · rw [ite_eq_left hadj, Finset.card_eq_one]
    have hp1 : 0 ≤ p.1 ∧ p.1 < d := blockCoord_fst_bounds d i
    have hp2 : 0 ≤ p.2 ∧ p.2 < d := blockCoord_snd_bounds d i
    have hq1 : 0 ≤ q.1 ∧ q.1 < d := blockCoord_fst_bounds d i'
    have hq2 : 0 ≤ q.2 ∧ q.2 < d := blockCoord_snd_bounds d i'
    have hb1 : 0 ≤ min p.1 q.1 ∧ min p.1 q.1 < d := by omega
    have hb2 : 0 ≤ min p.2 q.2 ∧ min p.2 q.2 < d := by omega
    refine ⟨hexIdx d 0 (blockIdx d _ _ hb1 hb2), Finset.ext fun s => ?_⟩
    rw [hmem, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, -, h2⟩
      refine hexCoord_injective d ?_
      rw [hexCoord_hexIdx, blockCoord_blockIdx]
      exact Prod.ext h0 h2
    · rintro rfl
      rw [hexCoord_hexIdx, blockCoord_blockIdx]
      exact ⟨rfl, hadj, rfl⟩
  · rw [ite_eq_right hadj, Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem fun s hs => hadj ((hmem s).1 hs).2.1

/-- The measured sites of (a) → (b) are the `A` sites, the complement of the output set. -/
lemma hexA_sites (d : ℕ) (j : Fin (2 * (d * d))) : j ∈ (hexA d).toList ↔ ∀ i, hexB d i ≠ j := by
  rw [Finset.mem_toList, hexA, Finset.mem_filter]
  constructor
  · rintro ⟨-, h0⟩ i rfl
    rw [hexCoord_hexB] at h0
    simp at h0
  · intro h
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [eq_hexIdx d j, hexCoord_hexIdx]
    by_contra hne
    have h1 : (finProdFinEquiv.symm j).1 = 1 := by
      have h2 := (finProdFinEquiv.symm j).1.isLt
      have h3 : ((finProdFinEquiv.symm j).1 : ℕ) ≠ 0 := fun h0 => hne (Fin.ext h0)
      exact Fin.ext (by rw [Fin.val_one]; omega)
    apply h (finProdFinEquiv.symm j).2
    show hexIdx d 1 (finProdFinEquiv.symm j).2 = j
    conv_rhs => rw [eq_hexIdx d j]
    rw [h1]

/-- After `σ_y` on the `A` sites, the `B` sites carry the triangular patch. -/
lemma hexA_graph (d : ℕ) (i i' : Fin (d * d)) :
    ((hexA d).toList.foldl LOCALCOMP.localComp (hexPatch d)).Adj (hexB d i) (hexB d i') ↔ (triPatch d).Adj i i' := by
  by_cases hii : i = i'
  · subst hii
    exact ⟨fun h => absurd h (SimpleGraph.irrefl _), fun h => absurd h (SimpleGraph.irrefl _)⟩
  · rw [foldl_lc_adj (hexPatch d) _ (Finset.nodup_toList _) (hexA_indep d) _ _ (hexB_not_mem d i)
      (hexB_not_mem d i') ((hexB d).injective.ne hii), countP_toList, hex_count d i i' hii]
    have hBB : ¬ (hexPatch d).Adj (hexB d i) (hexB d i') := by
      intro h
      have h' : hexLattice.Adj (hexCoord d (hexB d i)) (hexCoord d (hexB d i')) := h
      rw [hexCoord_hexB, hexCoord_hexB, hexAdj_iff] at h'
      rcases h' with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp at h1
    show _ ↔ triLattice.Adj (blockCoord d i) (blockCoord d i')
    by_cases hadj : triLattice.Adj (blockCoord d i) (blockCoord d i')
    · rw [ite_eq_left hadj]
      unfold Xor
      simp [hBB, hadj]
    · rw [ite_eq_right hadj]
      unfold Xor
      simp [hBB, hadj]

/-- **Fig. 2 (a) → (b)** for the patch of side `d`: `σ_y` on the `A` sites. -/
theorem hexToTri_protocol (d : ℕ) :
    ∃ P : Protocol (Fin (2 * (d * d))), P.Valid ∧ IsPauliYZ P ∧
      P.Ends (hexState d) (pad (hexB d) (triState d)) ∧
        pdepth P ≤ (2 * (d * d)) * (2 * (d * d) + 2) := by
  have hL : (ySteps (hexA d).toList).map Prod.snd = (hexA d).toList := map_snd_ySteps _
  have hnd : ((ySteps (hexA d).toList).map Prod.snd).Nodup := by
    rw [hL]
    exact Finset.nodup_toList _
  have hsites : ∀ j, j ∈ (ySteps (hexA d).toList).map Prod.snd ↔ ∀ i, hexB d i ≠ j := fun j => by
    rw [hL]
    exact hexA_sites d j
  have hG : ∀ i i', (finalG (hexPatch d) (ySteps (hexA d).toList)).Adj (hexB d i) (hexB d i') ↔
      (triPatch d).Adj i i' := fun i i' => by
    rw [finalG_ySteps]
    exact hexA_graph d i i'
  obtain ⟨P, hV, hY, hE, hD⟩ :=
    pauliLOCC_of_run (hexPatch d) (ySteps (hexA d).toList) (hexB d) (triPatch d) hnd hsites hG
  refine ⟨P, hV, hY, hE, hD.trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [length_ySteps, Finset.length_toList]
  exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])

end

end QCertBench.LATTICEUNIV
