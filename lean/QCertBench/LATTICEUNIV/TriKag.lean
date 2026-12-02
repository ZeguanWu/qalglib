import QCertBench.LATTICEUNIV.HexTri

/-!
# LATTICEUNIV: Fig. 2 (b) → (c), triangular to Kagome

`σ_z` on the sites of the triangular patch of side `2d` with both coordinates odd (the diamonds of Fig. 2(b)): a
`σ_z` measurement deletes the vertex, so the other sites carry the triangular lattice induced on them, the Kagome
patch of side `d`.
-/

namespace QCertBench.LATTICEUNIV

open QCertBench.CIRCUIT QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.UNIVRESOURCE

noncomputable section

/-- The sites of the triangular patch of side `2d` with both coordinates odd. -/
def triD (d : ℕ) : Finset (Fin (2 * d * (2 * d))) :=
  Finset.univ.filter fun j => (blockCoord (2 * d) j).1 % 2 = 1 ∧ (blockCoord (2 * d) j).2 % 2 = 1

lemma kag_in_block (d : ℕ) (k : Fin (3 * (d * d))) :
    (0 ≤ (kagCoord d k).1 ∧ (kagCoord d k).1 < ((2 * d : ℕ) : ℤ)) ∧
      (0 ≤ (kagCoord d k).2 ∧ (kagCoord d k).2 < ((2 * d : ℕ) : ℤ)) := by
  have h := kagCoord_bounds d k
  push_cast
  exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩

/-- The output set of (b) → (c): the Kagome site `k` on its site of the triangular patch of side `2d`. -/
def kagInTri (d : ℕ) : Fin (3 * (d * d)) ↪ Fin (2 * d * (2 * d)) :=
  ⟨fun k => blockIdx (2 * d) (kagCoord d k).1 (kagCoord d k).2 (kag_in_block d k).1 (kag_in_block d k).2,
    fun k k' h => kagCoord_injective d (by
      have := congrArg (blockCoord (2 * d)) h
      rwa [blockCoord_blockIdx, blockCoord_blockIdx, Prod.mk.injEq, ← Prod.ext_iff] at this)⟩

lemma blockCoord_kagInTri (d : ℕ) (k : Fin (3 * (d * d))) :
    blockCoord (2 * d) (kagInTri d k) = kagCoord d k :=
  blockCoord_blockIdx _ _ _ (kag_in_block d k).1 (kag_in_block d k).2

lemma triD_sites (d : ℕ) (j : Fin (2 * d * (2 * d))) : j ∈ (triD d).toList ↔ ∀ k, kagInTri d k ≠ j := by
  rw [Finset.mem_toList, triD, Finset.mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩ k rfl
    rw [blockCoord_kagInTri] at h1 h2
    exact (kagCoord_bounds d k).2.2.2.2 ⟨Int.odd_iff.2 h1, Int.odd_iff.2 h2⟩
  · intro h
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hne
    have b1 := blockCoord_fst_bounds (2 * d) j
    have b2 := blockCoord_snd_bounds (2 * d) j
    push_cast at b1 b2
    obtain ⟨k, hk⟩ := exists_kagCoord d (blockCoord (2 * d) j) b1 b2
      (fun ⟨h1, h2⟩ => hne ⟨Int.odd_iff.1 h1, Int.odd_iff.1 h2⟩)
    exact h k (blockCoord_injective _ (by rw [blockCoord_kagInTri, hk]))

/-- **Fig. 2 (b) → (c)**: `σ_z` on the sites with both coordinates odd. -/
theorem triToKag_protocol (d : ℕ) :
    ∃ P : Protocol (Fin (2 * d * (2 * d))), P.Valid ∧ IsPauliYZ P ∧
      P.Ends (triState (2 * d)) (pad (kagInTri d) (kagState d)) ∧
        pdepth P ≤ (2 * d * (2 * d)) * (2 * d * (2 * d) + 2) := by
  have hL : (zSteps (triD d).toList).map Prod.snd = (triD d).toList := map_snd_zSteps _
  have hnd : ((zSteps (triD d).toList).map Prod.snd).Nodup := by
    rw [hL]
    exact Finset.nodup_toList _
  have hsites : ∀ j, j ∈ (zSteps (triD d).toList).map Prod.snd ↔ ∀ k, kagInTri d k ≠ j := fun j => by
    rw [hL]
    exact triD_sites d j
  have hG : ∀ k k', (finalG (triPatch (2 * d)) (zSteps (triD d).toList)).Adj (kagInTri d k) (kagInTri d k') ↔
      (kagPatch d).Adj k k' := fun k k' => by
    rw [finalG_zSteps]
    show triLattice.Adj (blockCoord (2 * d) (kagInTri d k)) (blockCoord (2 * d) (kagInTri d k')) ↔
      triLattice.Adj (kagCoord d k) (kagCoord d k')
    rw [blockCoord_kagInTri, blockCoord_kagInTri]
  obtain ⟨P, hV, hY, hE, hD⟩ :=
    pauliLOCC_of_run (triPatch (2 * d)) (zSteps (triD d).toList) (kagInTri d) (kagPatch d) hnd hsites hG
  refine ⟨P, hV, hY, hE, hD.trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [length_zSteps, Finset.length_toList]
  exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])

end

end QCertBench.LATTICEUNIV
