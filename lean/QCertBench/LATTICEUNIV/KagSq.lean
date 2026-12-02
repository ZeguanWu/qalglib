import QCertBench.LATTICEUNIV.KagCoords

/-!
# LATTICEUNIV: Fig. 2 (c) → (d), Kagome to square

The `d × d` cluster on the output sites `outSite m n` (`0 ≤ m, n < d`), from the Kagome patch of side `2d + 2`:
* the sites the target needs (`keepC`): the output sites (`outC`), their four green neighbours after the first step
  (`greenC`), and the red neighbours of both (`redC`); they lie in the patch (`keepC_in_patch`);
* the protocol (`kagSteps`), in the order of Fig. 2(c): `σ_y` on the red sites (label 1), `σ_y` on the green sites
  (label 2), and `σ_z` on every other site (label 3, the cyan sites, and the sites the target does not need: the
  figure shows the infinite lattice, the patch boundary is ours);
* after the red layer, a needed site `x` and any other site `y` are adjacent iff `step1 (x) (y)` (`layer1_adj`), since
  every red neighbour of `x` is measured; after the green layer, two output sites are adjacent iff they have an odd
  number of common green neighbours (`layer2_adj`), i.e. iff they are neighbours of the square lattice.
-/

namespace QCertBench.LATTICEUNIV

open QCertBench.CIRCUIT QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.UNIVRESOURCE QCertBench.LOCALCOMP

noncomputable section

variable (d : ℕ)

/-! ## The sites the target needs -/

/-- The output sites `outSite m n`, `0 ≤ m, n < d`. -/
def outC : Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (Fin (d * d))).image fun k => outSite (blockCoord d k).1 (blockCoord d k).2

/-- Their green neighbours after the first step. -/
def greenC : Finset (ℤ × ℤ) := (outC d).biUnion greens4

/-- The red neighbours of the output and green sites. -/
def redC : Finset (ℤ × ℤ) := (outC d ∪ greenC d).biUnion reds2

/-- All the sites the target needs. -/
def keepC : Finset (ℤ × ℤ) := outC d ∪ greenC d ∪ redC d

variable {d}

lemma mem_outC {x : ℤ × ℤ} :
    x ∈ outC d ↔ ∃ m n : ℤ, 0 ≤ m ∧ m < d ∧ 0 ≤ n ∧ n < d ∧ x = outSite m n := by
  rw [outC, Finset.mem_image]
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨_, _, (blockCoord_fst_bounds d k).1, (blockCoord_fst_bounds d k).2, (blockCoord_snd_bounds d k).1,
      (blockCoord_snd_bounds d k).2, rfl⟩
  · rintro ⟨m, n, h1, h2, h3, h4, rfl⟩
    exact ⟨blockIdx d m n ⟨h1, h2⟩ ⟨h3, h4⟩, Finset.mem_univ _, by rw [blockCoord_blockIdx]⟩

lemma outC_kept {x : ℤ × ℤ} (hx : x ∈ outC d) : isKept x := by
  obtain ⟨m, n, -, -, -, -, rfl⟩ := mem_outC.1 hx
  exact outSite_isKept m n

lemma greenC_green {x : ℤ × ℤ} (hx : x ∈ greenC d) : isGreen x := by
  obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.1 hx
  exact greens4_isGreen u x (outC_kept hu) hxu

lemma odd_sum_of_mem {x : ℤ × ℤ} (hx : x ∈ outC d ∪ greenC d) : (x.1 + x.2) % 2 = 1 := by
  rcases Finset.mem_union.1 hx with h | h
  · exact (outC_kept h).1
  · exact (greenC_green h).1

lemma redC_red {x : ℤ × ℤ} (hx : x ∈ redC d) : isRed x := by
  obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 hx
  exact reds2_isRed y x (odd_sum_of_mem hy) hxy

/-- **The needed sites lie in the Kagome patch of side `2d + 2`.** -/
lemma keepC_in_patch {x : ℤ × ℤ} (hx : x ∈ keepC d) :
    (0 ≤ x.1 ∧ x.1 < 2 * (2 * d + 2 : ℕ)) ∧ (0 ≤ x.2 ∧ x.2 < 2 * (2 * d + 2 : ℕ)) ∧ ¬ (Odd x.1 ∧ Odd x.2) := by
  push_cast
  have hout : ∀ u ∈ outC d, 3 ≤ u.1 ∧ u.1 ≤ 4 * d - 1 ∧ 2 ≤ u.2 ∧ u.2 ≤ 4 * d - 2 := fun u hu => by
    obtain ⟨m, n, h1, h2, h3, h4, rfl⟩ := mem_outC.1 hu
    simp only [outSite]
    omega
  have hgreen : ∀ g ∈ greenC d, 1 ≤ g.1 ∧ g.1 ≤ 4 * d + 1 ∧ 0 ≤ g.2 ∧ g.2 ≤ 4 * d := fun g hg => by
    obtain ⟨u, hu, hgu⟩ := Finset.mem_biUnion.1 hg
    have := hout u hu
    unfold greens4 at hgu
    split_ifs at hgu <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hgu <;>
      rcases hgu with rfl | rfl | rfl | rfl <;> simp only <;> omega
  have hred : ∀ r ∈ redC d, 0 ≤ r.1 ∧ r.1 ≤ 4 * d + 2 ∧ 0 ≤ r.2 ∧ r.2 ≤ 4 * d + 1 := fun r hr => by
    obtain ⟨y, hy, hry⟩ := Finset.mem_biUnion.1 hr
    have hy' : 1 ≤ y.1 ∧ y.1 ≤ 4 * d + 1 ∧ 0 ≤ y.2 ∧ y.2 ≤ 4 * d := by
      rcases Finset.mem_union.1 hy with h | h
      · have := hout y h; omega
      · exact hgreen y h
    have hodd := odd_sum_of_mem hy
    unfold reds2 at hry
    split_ifs at hry <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hry <;>
      rcases hry with rfl | rfl <;> simp only <;> omega
  have hnot : ¬ (Odd x.1 ∧ Odd x.2) := by
    rintro ⟨h1, h2⟩
    rw [Int.odd_iff] at h1 h2
    rcases Finset.mem_union.1 hx with h | h
    · have := odd_sum_of_mem h
      omega
    · have := redC_red h
      unfold isRed at this
      omega
  refine ⟨?_, ?_, hnot⟩ <;> rcases Finset.mem_union.1 hx with h | h
  · rcases Finset.mem_union.1 h with h' | h'
    · have := hout x h'; omega
    · have := hgreen x h'; omega
  · have := hred x h; omega
  · rcases Finset.mem_union.1 h with h' | h'
    · have := hout x h'; omega
    · have := hgreen x h'; omega
  · have := hred x h; omega

lemma exists_site {x : ℤ × ℤ} (hx : x ∈ keepC d) : ∃ s, kagCoord (2 * d + 2) s = x := by
  obtain ⟨h1, h2, h3⟩ := keepC_in_patch hx
  exact exists_kagCoord _ x h1 h2 h3

/-! ## The sites of the patch -/

/-- The patch's sites (Kagome patch of side `2d + 2`). -/
abbrev KV (d : ℕ) := Fin (3 * ((2 * d + 2) * (2 * d + 2)))

/-- The red sites measured in step 1. -/
def redIdx (d : ℕ) : Finset (KV d) := Finset.univ.filter fun s => kagCoord (2 * d + 2) s ∈ redC d

/-- The green sites measured in step 2. -/
def greenIdx (d : ℕ) : Finset (KV d) := Finset.univ.filter fun s => kagCoord (2 * d + 2) s ∈ greenC d

/-- The sites measured by `σ_z` in step 3: all sites the target does not need. -/
def trimIdx (d : ℕ) : Finset (KV d) := Finset.univ.filter fun s => kagCoord (2 * d + 2) s ∉ keepC d

lemma outSite_mem (k : Fin (d * d)) : outSite (blockCoord d k).1 (blockCoord d k).2 ∈ keepC d :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))

/-- **The output set**: cluster site `k = (m, n)` on the Kagome site at `outSite m n`. -/
def kagOut (d : ℕ) : Fin (d * d) ↪ KV d :=
  ⟨fun k => Classical.choose (exists_site (outSite_mem k)), fun k k' h => by
    have hk := Classical.choose_spec (exists_site (outSite_mem k))
    have hk' := Classical.choose_spec (exists_site (outSite_mem k'))
    have h2 : outSite (blockCoord d k).1 (blockCoord d k).2 = outSite (blockCoord d k').1 (blockCoord d k').2 := by
      rw [← hk, ← hk']
      exact congrArg (kagCoord (2 * d + 2)) h
    simp only [outSite, Prod.mk.injEq] at h2
    exact blockCoord_injective d (Prod.ext (by omega) (by omega))⟩

lemma kagCoord_kagOut (k : Fin (d * d)) :
    kagCoord (2 * d + 2) (kagOut d k) = outSite (blockCoord d k).1 (blockCoord d k).2 :=
  Classical.choose_spec (exists_site (outSite_mem k))

lemma mem_outC_iff_out (s : KV d) : kagCoord (2 * d + 2) s ∈ outC d ↔ ∃ k, kagOut d k = s := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
    exact ⟨k, kagCoord_injective _ (by rw [kagCoord_kagOut, hk])⟩
  · rintro ⟨k, rfl⟩
    rw [kagCoord_kagOut]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

/-! ## Step 1: `σ_y` on the red sites -/

/-- Two red sites are never neighbours of the triangular lattice. -/
lemma red_not_adj {r r' : ℤ × ℤ} (hr : isRed r) (hr' : isRed r') : ¬ triLattice.Adj r r' := by
  rw [triAdj_iff]
  unfold isRed at hr hr'
  omega

lemma redIdx_indep : ∀ s ∈ (redIdx d).toList, ∀ t ∈ (redIdx d).toList, ¬ (kagPatch (2 * d + 2)).Adj s t := by
  intro s hs t ht
  rw [Finset.mem_toList, redIdx, Finset.mem_filter] at hs ht
  exact red_not_adj (redC_red hs.2) (redC_red ht.2)

lemma not_red_of_odd {x : ℤ × ℤ} (hx : (x.1 + x.2) % 2 = 1) : x ∉ redC d := fun h => by
  have := redC_red h
  unfold isRed at this
  omega

/-- The graph after step 1. -/
abbrev G1 (d : ℕ) : SimpleGraph (KV d) := (redIdx d).toList.foldl localComp (kagPatch (2 * d + 2))

/-- **After step 1**: a needed output or green site `x` and a site `y` that is not red are adjacent iff
`step1 x y`. -/
lemma layer1_adj (x y : KV d) (hx : kagCoord (2 * d + 2) x ∈ outC d ∪ greenC d)
    (hy : kagCoord (2 * d + 2) y ∉ redC d) (hxy : x ≠ y) :
    (G1 d).Adj x y ↔ step1 (kagCoord (2 * d + 2) x) (kagCoord (2 * d + 2) y) := by
  set c := kagCoord (2 * d + 2)
  have hxodd := odd_sum_of_mem hx
  have hxr : x ∉ (redIdx d).toList := by
    rw [Finset.mem_toList, redIdx, Finset.mem_filter]
    exact fun h => not_red_of_odd hxodd h.2
  have hyr : y ∉ (redIdx d).toList := by
    rw [Finset.mem_toList, redIdx, Finset.mem_filter]
    exact fun h => hy h.2
  rw [G1, foldl_lc_adj _ _ (Finset.nodup_toList _) redIdx_indep x y hxr hyr hxy, countP_toList, step1]
  have hcard : ((redIdx d).filter fun s => (kagPatch (2 * d + 2)).Adj s x ∧ (kagPatch (2 * d + 2)).Adj s y).card =
      ((reds2 (c x)).filter fun r => triLattice.Adj r (c y)).card := by
    rw [← Finset.card_map ⟨c, kagCoord_injective _⟩]
    congr 1
    ext r
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk, redIdx, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, ⟨hs, h1, h2⟩, rfl⟩
      exact ⟨(red_adj_iff (c x) (c s) hxodd).1 ⟨redC_red hs, h1⟩, h2⟩
    · rintro ⟨hr, h2⟩
      have hrC : r ∈ redC d := Finset.mem_biUnion.2 ⟨c x, hx, hr⟩
      obtain ⟨s, rfl⟩ := exists_site (Finset.mem_union_right _ hrC)
      exact ⟨s, ⟨hrC, ((red_adj_iff (c x) (c s) hxodd).2 hr).2, h2⟩, rfl⟩
  rw [hcard]
  rfl

/-! ## Step 2: `σ_y` on the green sites -/

lemma greenIdx_indep :
    ∀ s ∈ (greenIdx d).toList, ∀ t ∈ (greenIdx d).toList, ¬ (G1 d).Adj s t := by
  intro s hs t ht h
  rw [Finset.mem_toList, greenIdx, Finset.mem_filter] at hs ht
  have hst : s ≠ t := fun e => (G1 d).irrefl (e ▸ h)
  have htr : kagCoord (2 * d + 2) t ∉ redC d := not_red_of_odd (greenC_green ht.2).1
  rw [layer1_adj s t (Finset.mem_union_right _ hs.2) htr hst] at h
  exact greens_indep _ _ (greenC_green hs.2) (greenC_green ht.2)
    (fun e => hst (kagCoord_injective _ e)) h

/-- A green site is not an output site. -/
lemma green_not_out {x : ℤ × ℤ} (hg : x ∈ greenC d) (ho : x ∈ outC d) : False := by
  have h1 := (greenC_green hg).2
  have h2 := (outC_kept ho).2
  omega

/-- After step 1, a needed green site and an output site are adjacent iff the green site is one of the output
site's four green neighbours. -/
lemma layer1_green_out (s w : KV d) (hs : kagCoord (2 * d + 2) s ∈ greenC d) (hw : kagCoord (2 * d + 2) w ∈ outC d) :
    (G1 d).Adj s w ↔ kagCoord (2 * d + 2) s ∈ greens4 (kagCoord (2 * d + 2) w) := by
  have hsw : s ≠ w := fun e => green_not_out hs (e ▸ hw)
  rw [layer1_adj s w (Finset.mem_union_right _ hs) (not_red_of_odd (outC_kept hw).1) hsw]
  exact green_step1_iff _ _ (greenC_green hs) (outC_kept hw)

/-- The count of step 2 for two output sites `u, v`. -/
lemma layer2_count [DecidableRel (G1 d).Adj] (u v : KV d) (hu : kagCoord (2 * d + 2) u ∈ outC d) (hv : kagCoord (2 * d + 2) v ∈ outC d) :
    ((greenIdx d).filter fun s => (G1 d).Adj s u ∧ (G1 d).Adj s v).card =
      ((greens4 (kagCoord (2 * d + 2) u)).filter fun g => g ∈ greens4 (kagCoord (2 * d + 2) v)).card := by
  rw [← Finset.card_map ⟨kagCoord (2 * d + 2), kagCoord_injective _⟩]
  congr 1
  ext g
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk, greenIdx, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, ⟨hs, h1, h2⟩, rfl⟩
    exact ⟨(layer1_green_out s u hs hu).1 h1, (layer1_green_out s v hs hv).1 h2⟩
  · rintro ⟨h1, h2⟩
    have hgC : g ∈ greenC d := Finset.mem_biUnion.2 ⟨_, hu, h1⟩
    obtain ⟨s, rfl⟩ := exists_site (Finset.mem_union_left _ (Finset.mem_union_right _ hgC))
    exact ⟨s, ⟨hgC, (layer1_green_out s u hgC hu).2 h1, (layer1_green_out s v hgC hv).2 h2⟩, rfl⟩

lemma out_not_green (w : KV d) (hw : kagCoord (2 * d + 2) w ∈ outC d) : w ∉ (greenIdx d).toList := fun h => by
  rw [Finset.mem_toList, greenIdx, Finset.mem_filter] at h
  exact green_not_out h.2 hw

/-- **After step 2**: two output sites are adjacent iff they are neighbours of the square lattice of Fig. 2(d). -/
lemma layer2_adj (k k' : Fin (d * d)) (hkk : k ≠ k') :
    (@List.foldl _ _ localComp (G1 d) (greenIdx d).toList).Adj (kagOut d k) (kagOut d k') ↔
      sqOff (kagCoord (2 * d + 2) (kagOut d k)) (kagCoord (2 * d + 2) (kagOut d k')) := by
  have huv : kagOut d k ≠ kagOut d k' := (kagOut d).injective.ne hkk
  have hu : kagCoord (2 * d + 2) (kagOut d k) ∈ outC d := (mem_outC_iff_out _).2 ⟨k, rfl⟩
  have hv : kagCoord (2 * d + 2) (kagOut d k') ∈ outC d := (mem_outC_iff_out _).2 ⟨k', rfl⟩
  have hc : kagCoord (2 * d + 2) (kagOut d k) ≠ kagCoord (2 * d + 2) (kagOut d k') :=
    fun e => huv (kagCoord_injective _ e)
  classical
  rw [foldl_lc_adj (G1 d) _ (Finset.nodup_toList _) greenIdx_indep _ _ (out_not_green _ hu) (out_not_green _ hv)
    huv, countP_toList, layer2_count _ _ hu hv,
    layer1_adj _ _ (Finset.mem_union_left _ hu) (not_red_of_odd (outC_kept hv).1) huv,
    odd_common_greens_iff _ _ (outC_kept hu) (outC_kept hv) hc]
  have hnot := kept_not_step1 _ _ (outC_kept hu) (outC_kept hv) hc
  unfold Xor
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact absurd h hnot
    · exact h
  · intro h
    exact Or.inr ⟨h, hnot⟩

/-! ## The protocol -/

/-- The steps of (c) → (d), in the order of Fig. 2(c): red, green, then the rest. -/
def kagSteps (d : ℕ) : List (Kind × KV d) :=
  ySteps (redIdx d).toList ++ ySteps (greenIdx d).toList ++ zSteps (trimIdx d).toList

lemma kagSteps_sites :
    (kagSteps d).map Prod.snd = (redIdx d).toList ++ (greenIdx d).toList ++ (trimIdx d).toList := by
  simp only [kagSteps, List.map_append, map_snd_ySteps, map_snd_zSteps]

lemma kagSteps_nodup : ((kagSteps d).map Prod.snd).Nodup := by
  rw [kagSteps_sites]
  refine List.Nodup.append (List.Nodup.append (Finset.nodup_toList _) (Finset.nodup_toList _) ?_)
    (Finset.nodup_toList _) ?_
  · intro s hs ht
    rw [Finset.mem_toList, redIdx, Finset.mem_filter] at hs
    rw [Finset.mem_toList, greenIdx, Finset.mem_filter] at ht
    have h1 := redC_red hs.2
    have h2 := (greenC_green ht.2).1
    unfold isRed at h1
    omega
  · intro s hs ht
    rw [Finset.mem_toList, trimIdx, Finset.mem_filter] at ht
    rcases List.mem_append.1 hs with h | h
    · rw [Finset.mem_toList, redIdx, Finset.mem_filter] at h
      exact ht.2 (Finset.mem_union_right _ h.2)
    · rw [Finset.mem_toList, greenIdx, Finset.mem_filter] at h
      exact ht.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h.2))

lemma kagSteps_mem (j : KV d) : j ∈ (kagSteps d).map Prod.snd ↔ ∀ k, kagOut d k ≠ j := by
  rw [kagSteps_sites]
  simp only [List.mem_append, Finset.mem_toList, redIdx, greenIdx, trimIdx, Finset.mem_filter, Finset.mem_univ,
    true_and]
  have hout := mem_outC_iff_out j
  constructor
  · rintro ((h | h) | h) k rfl
    · exact not_red_of_odd (outC_kept ((mem_outC_iff_out _).2 ⟨k, rfl⟩)).1 h
    · have h1 := (greenC_green h).2
      have h2 := (outC_kept ((mem_outC_iff_out _).2 ⟨k, rfl⟩)).2
      omega
    · exact h (Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_outC_iff_out _).2 ⟨k, rfl⟩)))
  · intro h
    have hno : kagCoord (2 * d + 2) j ∉ outC d := fun hj => by
      obtain ⟨k, hk⟩ := hout.1 hj
      exact h k hk
    by_cases hk : kagCoord (2 * d + 2) j ∈ keepC d
    · rcases Finset.mem_union.1 hk with h' | h'
      · rcases Finset.mem_union.1 h' with h'' | h''
        · exact absurd h'' hno
        · exact Or.inl (Or.inr h'')
      · exact Or.inl (Or.inl h')
    · exact Or.inr hk

lemma kagSteps_graph (k k' : Fin (d * d)) :
    (finalG (kagPatch (2 * d + 2)) (kagSteps d)).Adj (kagOut d k) (kagOut d k') ↔ (sqPatch d).Adj k k' := by
  classical
  by_cases hkk : k = k'
  · subst hkk
    exact ⟨fun h => absurd h (SimpleGraph.irrefl _), fun h => absurd h (SimpleGraph.irrefl _)⟩
  rw [kagSteps, finalG_append, finalG_append, finalG_zSteps, finalG_ySteps, finalG_ySteps]
  have h2 := layer2_adj k k' hkk
  rw [kagCoord_kagOut, kagCoord_kagOut, sqOff_outSite] at h2
  refine h2.trans ?_
  show _ ↔ (CLUSTER.lattice 2).Adj ![(blockCoord d k).1, (blockCoord d k).2] ![(blockCoord d k').1, (blockCoord d k').2]
  rw [sqAdj_iff]

/-- **Fig. 2 (c) → (d)**: the Kagome patch of side `2d + 2` to the `d × d` cluster on the output sites. -/
theorem kagToSq_protocol (d : ℕ) :
    ∃ P : Protocol (KV d), P.Valid ∧ IsPauliYZ P ∧
      P.Ends (kagState (2 * d + 2)) (pad (kagOut d) (sqState d)) ∧
        pdepth P ≤ (3 * ((2 * d + 2) * (2 * d + 2))) * (3 * ((2 * d + 2) * (2 * d + 2)) + 2) := by
  obtain ⟨P, hV, hY, hE, hD⟩ := pauliLOCC_of_run (kagPatch (2 * d + 2)) (kagSteps d) (kagOut d) (sqPatch d)
    kagSteps_nodup kagSteps_mem kagSteps_graph
  refine ⟨P, hV, hY, hE, hD.trans (Nat.mul_le_mul_right _ ?_)⟩
  have hlen : (kagSteps d).length = ((kagSteps d).map Prod.snd).length := (List.length_map _).symm
  rw [hlen]
  have := kagSteps_nodup (d := d)
  calc ((kagSteps d).map Prod.snd).length = ((kagSteps d).map Prod.snd).toFinset.card :=
        (List.toFinset_card_of_nodup this).symm
    _ ≤ Fintype.card (KV d) := Finset.card_le_univ _
    _ = _ := Fintype.card_fin _

end

end QCertBench.LATTICEUNIV
