import QCertBench.HUBBARDGEN.Chain

/-!
# HUBBARDGEN: the measurement rounds (the claim `Adaptive`)

The direction of the qubit `(m, j, q)` reads the outcomes of panel `(m, j)` at drawn sites of lower round
(`hAngle_congr`: every sum used at a box with a symbol reads only drawn sites of earlier columns, the six
centres three columns later), the byproduct entering the panel, which reads the outcomes of the earlier
panels of the step (`hEnter_congr`), and the byproduct of the earlier steps (`hExps_congr`). Every qubit
read is placed by an earlier or the same panel, at a round no later than its site's (`rank_place`), so it
is measured in an earlier round.
-/

namespace QCertBench.HUBBARDGEN

open QCertBench.CLUSTER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN
  QCertBench.HUBBARDMBQC
open QCertBench.KITAEVGEN (ExpsN sq_eq_sq)
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

/-! ## Membership in a drawn panel, by coordinates -/

lemma mem_seg' {c r r' a b : ℤ} : sq c r ∈ seg r' a b ↔ r = r' ∧ a ≤ c ∧ c ≤ b := by
  unfold seg
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c', hc', he⟩
    obtain ⟨rfl, rfl⟩ := sq_eq_sq.1 he
    exact ⟨rfl, Finset.mem_Icc.1 hc'⟩
  · rintro ⟨rfl, h⟩
    exact ⟨c, Finset.mem_Icc.2 h, rfl⟩

/-- The round of a site, by its coordinates. -/
lemma hRank_sq (c r : ℤ) : hRank (sq c r) =
    if (c = 7 ∧ r = 3) ∨ (c = 17 ∧ r = 3) ∨ (c = 25 ∧ r = 5) ∨ (c = 35 ∧ r = 5) ∨ (c = 44 ∧ r = 2) ∨
      (c = 44 ∧ r = 6) then c.toNat + 3 else c.toNat := by
  unfold hRank
  by_cases hc : (c = 7 ∧ r = 3) ∨ (c = 17 ∧ r = 3) ∨ (c = 25 ∧ r = 5) ∨ (c = 35 ∧ r = 5) ∨
      (c = 44 ∧ r = 2) ∨ (c = 44 ∧ r = 6)
  · rw [ite_eq_left (by simpa only [sq_eq_sq] using hc), ite_eq_left hc]
    rfl
  · rw [ite_eq_right (by simpa only [sq_eq_sq] using hc), ite_eq_right hc]
    rfl

/-! ## What an angle reads -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **The angle at a box with a symbol reads only drawn sites of earlier rounds** (and the entering
byproduct): checked symbol by symbol on the frozen sums (S61)–(S73), (S88)–(S90). -/
lemma hAngle_congr (last : Bool) (φ g : ℝ) (f : ExpsN) (t t' : Site 2 → Fin 2) (u : Site 2)
    (hu : u ∈ hSymbols last) (h : ∀ p ∈ hSites last, hRank p < hRank u → t p = t' p) :
    hAngle last φ g f t u = hAngle last φ g f t' u := by
  cases last
  · simp only [hSymbols, vSymbols, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    simp only [hAngle, sq_eq_sq, Int.reduceEq, ↓reduceIte, Bool.false_eq_true, and_false, and_true,
      and_self] <;>
    simp only [hRank_sq, Bool.false_eq_true, ↓reduceIte, sPhiM012, sPhiP012, sPhiM123, sPhiP123, sPhi01,
      sPsiM1a, sPsiM3a, sPsi3a, sChiPa, sPsiM4a, sPsiM2a, sPsi2a, sPhiMa, sPsi4b, sChiMb, sPsiM3b, sPhiPb,
      sPsi1b, sPsiM2b, sPsi2b, sPsiM1c, sPsiM3c, sPsi3c, sChiPc, sPsiM4c, sPsiM2c, sPsi2c, sPsi4d, sChiMd,
      sPsiM3d, sPsi3d, sPsi1d, sPsiM2d, sPsi2d, h, hSites, vSites, Finset.mem_union, mem_seg', and_true,
      or_true, and_false, or_false, and_self, Int.reduceEq, Int.reduceLE, Int.reduceToNat, Nat.reduceLT,
      Nat.reduceAdd]
  · simp only [hSymbols, wSymbols, vSymbols, ↓reduceIte, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hu
    rcases hu with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl) | rfl | rfl <;>
    simp only [hAngle, sq_eq_sq, Int.reduceEq, ↓reduceIte, and_false, and_true, and_self] <;>
    simp only [hRank_sq, ↓reduceIte, sPhiM012, sPhiP012, sPhiM123, sPhiP123, sPhi01, sPsiM1a, sPsiM3a,
      sPsi3a, sChiPa, sPsiM4a, sPsiM2a, sPsi2a, sPhiMa, sPsi4b, sChiMb, sPsiM3b, sPhiPb, sPsi1b, sPsiM2b,
      sPsi2b, sPsiM1c, sPsiM3c, sPsi3c, sChiPc, sPsiM4c, sPsiM2c, sPsi2c, sPsi4d, sChiMd, sPsiM3d, sPsi3d,
      sPsi1d, sPsiM2d, sPsi2d, sXc, sPhiMc, sPhiPd, sPhi23, h, hSites, wSites, vSites, Finset.mem_union,
      mem_seg', and_true, or_true, and_false, or_false, and_self, Int.reduceEq, Int.reduceLE,
      Int.reduceToNat, Nat.reduceLT, Nat.reduceAdd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **The byproduct after a panel reads only its drawn sites.** -/
lemma panelOut_congr (last : Bool) (f : ExpsN) (t t' : Site 2 → Fin 2)
    (h : ∀ p ∈ hSites last, t p = t' p) : panelOut last f t = panelOut last f t' := by
  cases last <;>
  simp only [panelOut, Bool.false_eq_true, ↓reduceIte,
    sZa, sXa, sZb, sXb, sZc, sXc, sZd, sXd, sZcW, sXcW, sZdW, sXdW, sPsiM4a, sChiPa, sPsi3a, sPsiM3a,
    sPsiM1a, sPhiMa, sPsi2a, sPsiM2a, sPsi1b, sPhiPb, sPsiM3b, sChiMb, sPsi4b, sPsi2b, sPsiM2b, sPsiM4c,
    sChiPc, sPsi3c, sPsiM3c, sPsiM1c, sPsi2c, sPsiM2c, sPsi1d, sPsi3d, sPsiM3d, sChiMd, sPsi4d, sPsi2d,
    sPsiM2d, h, hSites, wSites, vSites, Finset.mem_union, mem_seg', and_true, or_true, and_false, or_false,
    and_self, Int.reduceEq, Int.reduceLE]

lemma hEnter_congr (N : ℕ) (e : ExpsN) (sl sl' : ℕ → Site 2 → Fin 2) :
    ∀ j, (∀ i, 1 ≤ i → i < j → ∀ p ∈ hSites (isW N i), sl i p = sl' i p) →
      hEnter N e sl j = hEnter N e sl' j
  | 0, _ => rfl
  | j + 1, h => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hEnter]
    · have ih := hEnter_congr N e sl sl' j fun i h1 h2 => h i h1 (by omega)
      have hp := panelOut_congr (isW N j) (hEnter N e sl' j) (sl j) (sl' j) (h j hj (by omega))
      rw [hEnter, hEnter, ih, hp]

lemma hPOut_congr (N : ℕ) (e : ExpsN) (sl sl' : ℕ → Site 2 → Fin 2) (i : ℕ) (hi : 1 ≤ i)
    (h : ∀ i', 1 ≤ i' → i' ≤ i → ∀ p ∈ hSites (isW N i'), sl i' p = sl' i' p) :
    hPOut N e sl i = hPOut N e sl' i := by
  unfold hPOut
  rw [hEnter_congr N e sl sl' i (fun i' h1 h2 => h i' h1 (by omega)), panelOut_congr _ _ _ _ (h i hi le_rfl)]

lemma hStepOut_congr (N : ℕ) (hN : 2 ≤ N) (e : ExpsN) (sl sl' : ℕ → Site 2 → Fin 2)
    (h : ∀ i, 1 ≤ i → i ≤ N - 1 → ∀ p ∈ hSites (isW N i), sl i p = sl' i p) :
    hStepOut N e sl = hStepOut N e sl' := by
  have hP : ∀ i, 1 ≤ i → i ≤ N - 1 → hPOut N e sl i = hPOut N e sl' i := fun i h1 h2 =>
    hPOut_congr N e sl sl' i h1 fun i' h1' h2' => h i' h1' (by omega)
  refine KITAEVGEN.ExpsN.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp only [hStepOut] <;>
    split_ifs with hk
  · rw [hP _ (by omega) (by omega)]
  · rw [hP _ (by omega) le_rfl]
  · rw [hP _ (by omega) (by omega)]
  · rw [hP _ (by omega) le_rfl]

lemma hExps_congr (N : ℕ) (hN : 2 ≤ N) (s s' : HQ → Fin 2) (m : ℕ)
    (h : ∀ m' < m, ∀ j, 1 ≤ j → j ≤ N - 1 → ∀ p ∈ hSites (isW N j),
      s (hPlace N m' j p) = s' (hPlace N m' j p)) :
    hExps N s m = hExps N s' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hExps, hExps, ih (fun m' hm' => h m' (by omega))]
    exact hStepOut_congr N hN _ _ _ fun j h1 h2 p hp => h m (by omega) j h1 h2 p hp

/-! ## The round of a placed site -/

lemma hRank_le : ∀ p ∈ wSites, hRank p ≤ 47 := by
  decide +kernel

lemma hSites_sub (last : Bool) : hSites last ⊆ wSites := by
  cases last
  · exact vSites_sub_wSites
  · exact subset_rfl

lemma hRank_hMerge (p : Site 2) : hRank (hMerge p) ≤ hRank p := by
  unfold hMerge
  split_ifs with h1 h2 h3
  · subst h1; decide
  · subst h2; decide
  · subst h3; decide
  · exact le_rfl

lemma mul_pred' (m n : ℕ) (hm : 1 ≤ m) : (m - 1) * n + n = m * n := by
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]

/-- **The round of the qubit `hPlace N m j p`** is at most that of the site `p` in panel `(m, j)`. -/
lemma rank_place (N m j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N - 1) (p : Site 2) :
    hChainRank N (hPlace N m j p) ≤ 48 * (m * (N - 1) + (j - 1)) + hRank p := by
  have hM := hRank_hMerge p
  have v : hRank (sq 39 5) = 39 ∧ hRank (sq 43 7) = 43 ∧ hRank (sq 47 3) = 47 ∧ hRank (sq 47 1) = 47 ∧
      hRank (sq 47 7) = 47 ∧ hRank (sq 47 5) = 47 := by decide
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := v
  unfold hPlace hQubit
  generalize hMerge p = q at hM ⊢
  by_cases h1 : 2 ≤ j ∧ q = sq 1 1
  · rw [ite_eq_left h1]
    simp only [hChainRank]
    rw [v1]
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : 2 ≤ j ∧ q = sq 5 3
    · rw [ite_eq_left h2]
      simp only [hChainRank]
      rw [v2]
      omega
    · rw [ite_eq_right h2]
      by_cases h3 : 1 ≤ m ∧ j = 1 ∧ q = sq 1 1
      · rw [ite_eq_left h3]
        simp only [hChainRank]
        rw [v3]
        have := mul_pred' m (N - 1) h3.1
        omega
      · rw [ite_eq_right h3]
        by_cases h4 : 1 ≤ m ∧ j = 1 ∧ q = sq 5 3
        · rw [ite_eq_left h4]
          simp only [hChainRank]
          rw [v4]
          have := mul_pred' m (N - 1) h4.1
          omega
        · rw [ite_eq_right h4]
          by_cases h5 : 1 ≤ m ∧ q = sq 1 5
          · rw [ite_eq_left h5]
            have := mul_pred' m (N - 1) h5.1
            split_ifs with h6
            · simp only [hChainRank]
              rw [v3]
              omega
            · simp only [hChainRank]
              rw [v5]
              omega
          · rw [ite_eq_right h5]
            by_cases h6 : 1 ≤ m ∧ q = sq 21 7
            · rw [ite_eq_left h6]
              have := mul_pred' m (N - 1) h6.1
              split_ifs with h7
              · simp only [hChainRank]
                rw [v4]
                omega
              · simp only [hChainRank]
                rw [v6]
                omega
            · rw [ite_eq_right h6]
              simp only [hChainRank]
              omega

/-! ## The claim -/

lemma hDir_sym {last : Bool} {φ g : ℝ} {f : ExpsN} {t : Site 2 → Fin 2} {p : Site 2}
    (hp : p ∈ hSymbols last) : hDir last φ g f t p = xyDir (hAngle last φ g f t p) := by
  rw [hDir, ite_eq_left hp]

lemma hIn_not_sym (last : Bool) (i : Fin 4) : hIn i ∉ hSymbols last := by
  obtain ⟨h1, h2, h3, h4, -⟩ := shared_not_sym last
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- **The claim `Adaptive`**: every direction depends only on outcomes of qubits measured in earlier
rounds. -/
theorem adaptive : Adaptive := by
  intro N M φ g s s' a ha h
  obtain ⟨⟨m, j⟩, hmj, hpa⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hpa
  change p ∈ hSites (isW N j) at hp
  simp only [hIdx, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmj
  obtain ⟨hm, hj1, hjN⟩ := hmj
  have hN : 2 ≤ N := by omega
  change ∀ b ∈ hVerts N M, hChainRank N b < hChainRank N (hPlace N m j p) → s b = s' b at h
  change hChainDir N φ g s (hQubit N m j (hMerge p)) = hChainDir N φ g s' (hQubit N m j (hMerge p))
  rw [chainDir_place, chainDir_place]
  by_cases hsym : hMerge p ∈ hSymbols (isW N j)
  · rw [hDir_sym hsym, hDir_sym hsym]
    refine congrArg xyDir ?_
    have hq : ∀ i, hMerge p ≠ hIn i := fun i hi => hIn_not_sym (isW N j) i (hi ▸ hsym)
    have hra : hChainRank N (hPlace N m j p) = 48 * (m * (N - 1) + (j - 1)) + hRank (hMerge p) := by
      show hChainRank N (hQubit N m j (hMerge p)) = _
      rw [hQubit_own' N m j _ hq]
      rfl
    rw [hra] at h
    have hE : hExps N s m = hExps N s' m := by
      refine hExps_congr N hN s s' m fun m' hm' j' hj1' hjN' q hq' =>
        h _ (mem_hVerts (by omega) hj1' hjN' hq') ?_
      have h1 := rank_place N m' j' hj1' hjN' q
      have h2 := hRank_le q (hSites_sub _ hq')
      have h3 := Nat.mul_le_mul_right (N - 1) (show m' + 1 ≤ m by omega)
      rw [Nat.succ_mul] at h3
      omega
    have hF : hEnter N (hExps N s m) (hOutcomes N m s) j = hEnter N (hExps N s' m) (hOutcomes N m s') j := by
      rw [hE]
      refine hEnter_congr N _ _ _ j fun i hi1 hi2 q hq' => h _ (mem_hVerts hm hi1 (by omega) hq') ?_
      have h1 := rank_place N m i hi1 (by omega) q
      have h2 := hRank_le q (hSites_sub _ hq')
      omega
    rw [hF]
    refine hAngle_congr _ φ g _ _ _ _ hsym fun q hq' hlt => h _ (mem_hVerts hm hj1 hjN hq') ?_
    have := rank_place N m j hj1 hjN q
    omega
  · rw [hDir_x hsym, hDir_x hsym]

end

end QCertBench.HUBBARDGEN
