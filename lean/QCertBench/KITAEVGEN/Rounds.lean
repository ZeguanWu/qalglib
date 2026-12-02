import QCertBench.KITAEVGEN.Place

/-!
# KITAEVGEN: the measurement rounds (the claim `Adaptive`)

The direction of the qubit `(m, j, p)` reads the outcomes of panel `(m, j)` at sites of lower local
round (item KITAEVMBQC's `localRank`), those of panel `(m, j − 1)` (`j ≥ 2`), and the byproduct of the
first `m` steps, which reads the outcomes of the earlier steps (`stepOutN_congr`, `kExps_congr`). Every
qubit read is placed by an earlier or the same panel, at a round no later than its site's
(`rank_place`), so it is measured in an earlier round.
-/

namespace QCertBench.KITAEVGEN

open QCertBench.CLUSTER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN

noncomputable section

/-! ## The round of a placed site -/

lemma localRank_vals : localRank (sq 9 1) = 8 ∧ localRank (sq 5 1) = 5 ∧ localRank (sq 1 1) = 1 ∧
    localRank (sq 1 3) = 1 ∧ localRank (sq 13 3) = 12 ∧ localRank (sq 13 1) = 12 := by
  decide

lemma localRank_le : ∀ q ∈ coreSites ∪ headSites ∪ tailSites, localRank q ≤ 12 := by
  decide

lemma mul_pred (m N : ℕ) (hm : 1 ≤ m) : (m - 1) * N + N = m * N := by
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]

/-- **The round of the qubit `kPlace N m j q`** is at most that of the site `q` in panel `(m, j)`. -/
lemma rank_place (N m j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N - 1) (q : Site 2) :
    chainRank N (kPlace N m j q) ≤ 13 * (m * (N - 1) + (j - 1)) + localRank q := by
  obtain ⟨l91, l51, l11, l13, l133, l131⟩ := localRank_vals
  unfold kPlace
  by_cases h1 : 2 ≤ j ∧ q = sq 5 1
  · rw [ite_eq_left h1, h1.2]
    simp only [chainRank]
    rw [l91, l51]
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : 1 ≤ m ∧ j = 1 ∧ q = sq 1 1
    · obtain ⟨hm, rfl, rfl⟩ := h2
      rw [ite_eq_left ⟨hm, rfl, rfl⟩]
      simp only [chainRank]
      rw [l133, l11]
      have := mul_pred m (N - 1) hm
      omega
    · rw [ite_eq_right h2]
      by_cases h3 : 1 ≤ m ∧ q = sq 1 3
      · obtain ⟨hm, rfl⟩ := h3
        rw [ite_eq_left ⟨hm, rfl⟩]
        have := mul_pred m (N - 1) hm
        split_ifs with h4
        · simp only [chainRank]
          rw [l133, l13]
          omega
        · simp only [chainRank]
          rw [l131, l13]
          omega
      · rw [ite_eq_right h3]
        rfl

/-! ## What a direction reads -/

section Congr

variable (N : ℕ) (e : ExpsN) (t t' tp tp' : Site 2 → Fin 2)

/-- The byproduct a panel passes on depends only on its outcomes and those of the panel before. -/
lemma sums_congr (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N - 1)
    (hc : ∀ q ∈ coreSites, t q = t' q) (hh : j = 1 → ∀ q ∈ headSites, t q = t' q)
    (ht : j = N - 1 → ∀ q ∈ tailSites, t q = t' q) (hp : 2 ≤ j → ∀ q ∈ coreSites, tp q = tp' q) :
    sZUp N j e t tp = sZUp N j e t' tp' ∧ sXUp N j e t tp = sXUp N j e t' tp' ∧
      sZLo N j e t = sZLo N j e t' ∧ sXLo N j e t = sXLo N j e t' := by
  have hj1' : j - 1 ≠ N - 1 := by omega
  by_cases hj1 : j = 1 <;> by_cases hjt : j = N - 1
  · have hh' := hh hj1
    have ht' := ht hjt
    simp (config := { decide := true }) only [sZUp, sXUp, sZLo, sXLo, sUp1, sUp3, sUpPhi, sUpM1, sUp2,
      sUpM2, sLo1, sLo3, sLoPhi, sLoM1, sLo2, sLoM2, eq_true hj1, eq_true hjt, ↓reduceIte, hc, hh', ht',
      show ¬ (2 ≤ j) by omega, and_self]
  · have hh' := hh hj1
    simp (config := { decide := true }) only [sZUp, sXUp, sZLo, sXLo, sUp1, sUp3, sUpPhi, sUpM1, sUp2,
      sUpM2, sLo1, sLo3, sLoPhi, sLoM1, sLo2, sLoM2, eq_true hj1, eq_false hjt, ↓reduceIte, hc, hh',
      show ¬ (2 ≤ j) by omega, and_self]
  · have ht' := ht hjt
    have hp' := hp (by omega)
    simp (config := { decide := true }) only [sZUp, sXUp, sZLo, sXLo, sUp1, sUp3, sUpPhi, sUpM1, sUp2,
      sUpM2, sLo1, sLo3, sLoPhi, sLoM1, sLo2, sLoM2, eq_false hj1, eq_true hjt, ↓reduceIte, hc, ht',
      hp', show 2 ≤ j by omega, eq_false hj1', and_self]
  · have hp' := hp (by omega)
    simp (config := { decide := true }) only [sZUp, sXUp, sZLo, sXLo, sUp1, sUp3, sUpPhi, sUpM1, sUp2,
      sUpM2, sLo1, sLo3, sLoPhi, sLoM1, sLo2, sLoM2, eq_false hj1, eq_false hjt, ↓reduceIte, hc, hp',
      show 2 ≤ j by omega, eq_false hj1', and_self]

/-- The angle at a site depends only on the outcomes of the panel's sites in earlier rounds, those of
the panel before, and the incoming byproduct. -/
lemma gAngle_congr (φ g : ℝ) (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N - 1) (u : Site 2)
    (hu : u ∈ coreSymbols ∪ headSymbols ∪ tailSymbols)
    (hc : ∀ q ∈ coreSites, localRank q < localRank u → t q = t' q)
    (hh : j = 1 → ∀ q ∈ headSites, localRank q < localRank u → t q = t' q)
    (ht : j = N - 1 → ∀ q ∈ tailSites, localRank q < localRank u → t q = t' q)
    (hp : 2 ≤ j → ∀ q ∈ coreSites, tp q = tp' q) :
    gAngle N φ g j e t tp u = gAngle N φ g j e t' tp' u := by
  have hj1' : j - 1 ≠ N - 1 := by omega
  simp only [coreSymbols, headSymbols, tailSymbols, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hu
  by_cases hj1 : j = 1 <;> by_cases hjt : j = N - 1
  · have hh' := hh hj1
    have ht' := ht hjt
    rcases hu with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl) <;>
    simp (config := { decide := true }) only [gAngle, sUp1, sUp3, sUpPhi, sUpM1, sUp2,
      sUpM2, sLo1, sLo3, sLoPhi, sLoM1, sLo2, sLoM2, sPhiJ, eq_true hj1, eq_true hjt, ↓reduceIte, hc,
      hh', ht', show ¬ (2 ≤ j) by omega]
  · have hh' := hh hj1
    rcases hu with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl) <;>
    simp (config := { decide := true }) only [gAngle, sUp1, sUp3, sUpPhi, sUpM1, sUp2,
      sUpM2, sLo1, sLo3, sLoPhi, sLoM1, sLo2, sLoM2, sPhiJ, eq_true hj1, eq_false hjt, ↓reduceIte, hc,
      hh', show ¬ (2 ≤ j) by omega]
  · have ht' := ht hjt
    have hp' := hp (by omega)
    rcases hu with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl) <;>
    simp (config := { decide := true }) only [gAngle, sZLo, sXLo, sUp1, sUp3, sUpPhi, sUpM1, sUp2,
      sUpM2, sLo1, sLo3, sLoPhi, sLoM1, sLo2, sLoM2, sPhiJ, eq_false hj1, eq_true hjt, ↓reduceIte, hc,
      ht', hp', show 2 ≤ j by omega, eq_false hj1']
  · have hp' := hp (by omega)
    rcases hu with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl) <;>
    simp (config := { decide := true }) only [gAngle, sZLo, sXLo, sUp1, sUp3, sUpPhi, sUpM1, sUp2,
      sUpM2, sLo1, sLo3, sLoPhi, sLoM1, sLo2, sLoM2, sPhiJ, eq_false hj1, eq_false hjt, ↓reduceIte, hc,
      hp', show 2 ≤ j by omega, eq_false hj1']

end Congr

/-! ## The byproduct of the earlier steps -/

lemma core_sub (N j : ℕ) : coreSites ⊆ panelSites N j := fun _ hq =>
  Finset.mem_union_left _ (Finset.mem_union_left _ hq)

lemma head_sub (N j : ℕ) (hj : j = 1) : headSites ⊆ panelSites N j := fun _ hq => by
  rw [panelSites, ite_eq_left hj]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)

lemma tail_sub (N j : ℕ) (hj : j = N - 1) : tailSites ⊆ panelSites N j := fun _ hq => by
  rw [panelSites, ite_eq_left hj]
  exact Finset.mem_union_right _ hq

lemma panel_sub (N j : ℕ) : panelSites N j ⊆ coreSites ∪ headSites ∪ tailSites := by
  intro q hq
  rw [panelSites] at hq
  split_ifs at hq <;> simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hq ⊢ <;> tauto

lemma stepOutN_congr (N : ℕ) (hN : 2 ≤ N) (e : ExpsN) (sl sl' : ℕ → Site 2 → Fin 2)
    (h : ∀ j, 1 ≤ j → j ≤ N - 1 → ∀ q ∈ panelSites N j, sl j q = sl' j q) :
    stepOutN N e sl = stepOutN N e sl' := by
  have hc : ∀ j, 1 ≤ j → j ≤ N - 1 → ∀ q ∈ coreSites, sl j q = sl' j q := fun j h1 h2 q hq =>
    h j h1 h2 q (core_sub N j hq)
  have hh : ∀ j, j = 1 → ∀ q ∈ headSites, sl j q = sl' j q := fun j hj q hq =>
    h j (by omega) (by omega) q (head_sub N j hj hq)
  have ht : ∀ j, j = N - 1 → ∀ q ∈ tailSites, sl j q = sl' j q := fun j hj q hq =>
    h j (by omega) (by omega) q (tail_sub N j hj hq)
  have hU : ∀ k, k + 1 < N → sZUp N (k + 1) e (sl (k + 1)) (sl k) = sZUp N (k + 1) e (sl' (k + 1)) (sl' k) ∧
      sXUp N (k + 1) e (sl (k + 1)) (sl k) = sXUp N (k + 1) e (sl' (k + 1)) (sl' k) := fun k hk =>
    let H := sums_congr N e _ _ _ _ (k + 1) (by omega) (by omega) (hc _ (by omega) (by omega)) (hh _) (ht _)
      (fun h2 => hc k (by omega) (by omega))
    ⟨H.1, H.2.1⟩
  have hL := sums_congr N e (sl (N - 1)) (sl' (N - 1)) (sl 0) (sl 0) (N - 1) (by omega) le_rfl
    (hc _ (by omega) le_rfl) (hh _) (ht _) (fun _ _ _ => rfl)
  refine ExpsN.ext (funext fun k => ?_) (funext fun k => ?_)
  · simp only [stepOutN]
    split_ifs with hk
    · exact (hU k hk).1
    · exact hL.2.2.1
  · simp only [stepOutN]
    split_ifs with hk
    · exact (hU k hk).2
    · exact hL.2.2.2

lemma kExps_congr (N : ℕ) (hN : 2 ≤ N) (s s' : KQ → Fin 2) (m : ℕ)
    (h : ∀ m' < m, ∀ j, 1 ≤ j → j ≤ N - 1 → ∀ q ∈ panelSites N j,
      s (kPlace N m' j q) = s' (kPlace N m' j q)) :
    kExpsN N s m = kExpsN N s' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [kExpsN, kExpsN, ih (fun m' hm' => h m' (by omega))]
    exact stepOutN_congr N hN _ _ _ (fun j h1 h2 q hq => h m (by omega) j h1 h2 q hq)

/-! ## The claim -/

lemma sym_ne : ∀ p ∈ coreSymbols ∪ headSymbols ∪ tailSymbols, p ≠ sq 5 1 ∧ p ≠ sq 1 1 ∧ p ≠ sq 1 3 := by
  decide

/-- **The claim `Adaptive`**: every direction depends only on outcomes of qubits measured in earlier
rounds. -/
theorem adaptive : Adaptive := by
  intro N M φ g s s' a ha h
  obtain ⟨⟨m, j⟩, hmj, hpa⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hpa
  change p ∈ panelSites N j at hp
  simp only [kIdx, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmj
  obtain ⟨hm, hj1, hjN⟩ := hmj
  have hN : 2 ≤ N := by omega
  change ∀ b ∈ kVerts N M, chainRank N b < chainRank N (kPlace N m j p) → s b = s' b at h
  change chainDir N φ g s (kPlace N m j p) = chainDir N φ g s' (kPlace N m j p)
  rw [chainDir_place, chainDir_place]
  by_cases hsym : p ∈ panelSymbols N j
  · rw [gDir_sym _ _ _ _ _ _ _ hsym, gDir_sym _ _ _ _ _ _ _ hsym]
    congr 1
    have hu : p ∈ coreSymbols ∪ headSymbols ∪ tailSymbols := by
      by_contra hc
      exact not_sym N j hc hsym
    obtain ⟨h5, h11, h13⟩ := sym_ne p hu
    have hra : chainRank N (kPlace N m j p) = 13 * (m * (N - 1) + (j - 1)) + localRank p := by
      rw [kPlace_own N m j p h5 h11 h13]
      rfl
    rw [hra] at h
    have hE : kExpsN N s m = kExpsN N s' m := by
      refine kExps_congr N hN s s' m (fun m' hm' j' hj1' hjN' q hq =>
        h _ (mem_kVerts (by omega) hj1' hjN' hq) ?_)
      have h1 := rank_place N m' j' hj1' hjN' q
      have h2 := localRank_le q (panel_sub N j' hq)
      have h3 := Nat.mul_le_mul_right (N - 1) (show m' + 1 ≤ m by omega)
      rw [Nat.succ_mul] at h3
      omega
    rw [hE]
    refine gAngle_congr N _ _ _ _ _ φ g j hj1 hjN p hu (fun q hq hlt => ?_) (fun hj q hq hlt => ?_)
      (fun hj q hq hlt => ?_) (fun hj q hq => ?_)
    · exact h _ (mem_kVerts hm hj1 hjN (core_sub N j hq)) (by have := rank_place N m j hj1 hjN q; omega)
    · exact h _ (mem_kVerts hm hj1 hjN (head_sub N j hj hq)) (by have := rank_place N m j hj1 hjN q; omega)
    · exact h _ (mem_kVerts hm hj1 hjN (tail_sub N j hj hq)) (by have := rank_place N m j hj1 hjN q; omega)
    · refine h _ (mem_kVerts hm (by omega) (by omega) (core_sub N (j - 1) hq)) ?_
      have h1 := rank_place N m (j - 1) (by omega) (by omega) q
      have h2 := localRank_le q (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
      omega
  · rw [gDir_x _ _ _ _ _ _ _ hsym, gDir_x _ _ _ _ _ _ _ hsym]


end

end QCertBench.KITAEVGEN
