import QCertBench.KITAEVMBQC.Ladder

/-!
# KITAEVMBQC: the measurement rounds (the claim `Adaptive`)

The direction of a site of step `m` reads the byproduct of the earlier steps (`kExps`, which reads
columns `1`–`12` of those steps, `kExps_congr`) and the outcomes of its own step at sites of lower round
(`kAngle_congr`, checked for each box with a symbol). The round of a site of step `j` at column `≤ 12`
is at most `13j +` its local round (`measRank_le`), and exactly that from column `2` on
(`measRank_stepMap`), so all these sites come earlier.
-/

namespace QCertBench.KITAEVMBQC

open Matrix QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.ZZPATTERN QCertBench.CLUSTERLAYOUT
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

/-! ## What a step reads -/

lemma stepOut_congr (e : Exps) (s s' : Site 2 → Fin 2)
    (h : ∀ q ∈ kSites, q 0 ≤ 12 → s q = s' q) : stepOut e s = stepOut e s' := by
  ext q <;> fin_cases q <;>
    simp (config := { decide := true }) only [stepOut, sPsi1, sPsi3, sPhi, sPsiM1, sPsi2, sPsiM2,
      rowA, rowB, h, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue]

lemma kExps_congr (s s' : Site 2 → Fin 2) (m : ℕ)
    (h : ∀ j < m, ∀ q ∈ kSites, q 0 ≤ 12 → s (stepMap j q) = s' (stepMap j q)) :
    kExps s m = kExps s' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [kExps, kExps, ih (fun j hj => h j (by omega))]
    exact stepOut_congr _ _ _ (fun q hq hq12 => h m (by omega) q hq hq12)

lemma kAngle_congr (φ g : ℝ) (e : Exps) (s s' : Site 2 → Fin 2) (u : Site 2) (hu : u ∈ kSymbols)
    (h : ∀ q ∈ kSites, localRank q < localRank u → s q = s' q) :
    kAngle φ g e s u = kAngle φ g e s' u := by
  simp only [kSymbols, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [kAngle, ↓reduceIte, sPsi1, sPsi3, sPhi, sPsiM1, sPsi2,
      sPsiM2, sPhi12, rowA, rowB, h, Fin.isValue]

/-! ## Rounds of the read sites -/

lemma kSites_rank : ∀ q ∈ kSites, (q 0 ≤ 12 → localRank q ≤ 11) ∧ (2 ≤ q 0 → 2 ≤ localRank q) ∧
    (q 0 = 1 → localRank q = 1) := by
  decide

lemma kSymbols_col2 : ∀ p ∈ kSymbols, 2 ≤ p 0 ∧ p 0 ≤ 12 ∧ p ∈ kSites := by
  decide

lemma measRank_stepMap (j : ℕ) (q : Site 2) (h2 : 2 ≤ q 0) (h13 : q 0 ≤ 13) :
    measRank (stepMap j q) = 13 * j + localRank q := by
  rw [measRank, stepIdx_stepMap j q h2 h13, stepUnmap_stepMap]

lemma stepMap_succ_col1 (j : ℕ) (r : ℤ) : stepMap (j + 1) (sq 1 r) = stepMap j (sq 13 (4 - r)) := by
  refine site2_ext ?_ ?_
  · simp only [stepMap_zero', ZZPATTERN.sq, Matrix.cons_val_zero]
    push_cast
    ring
  · simp only [stepMap_one', ZZPATTERN.sq, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs <;> omega

lemma localRank_col13 (r : ℤ) : localRank (sq 13 r) = 12 := by
  simp [localRank, ZZPATTERN.sq]

/-- The round of a site of step `j` at column `≤ 12` is at most `13j` plus its local round. -/
lemma measRank_le (j : ℕ) (q : Site 2) (hq : q ∈ kSites) (h12 : q 0 ≤ 12) :
    measRank (stepMap j q) ≤ 13 * j + localRank q := by
  obtain ⟨h1, -, hp1, -⟩ := kSites_col q hq
  by_cases h2 : 2 ≤ q 0
  · rw [measRank_stepMap j q h2 (by omega)]
  · have hq1 : q 0 = 1 := by omega
    rw [(kSites_rank q hq).2.2 hq1]
    rcases hp1 hq1 with rfl | rfl <;>
    · cases j with
      | zero =>
        rw [measRank]
        decide
      | succ j =>
        rw [stepMap_succ_col1, measRank_stepMap j _ (by simp [ZZPATTERN.sq]) (by simp [ZZPATTERN.sq]),
          localRank_col13]
        omega

/-- `ladderDir` at the first column of a step is `x̂`. -/
lemma ladderDir_col1 (φ g : ℝ) (s : Site 2 → Fin 2) (j : ℕ) (r : ℤ) :
    ladderDir φ g s (stepMap j (sq 1 r)) = xDir := by
  cases j with
  | zero =>
    have hi : stepIdx (stepMap 0 (sq 1 r)) = 0 := by
      simp [stepIdx, stepMap, ZZPATTERN.sq]
    rw [ladderDir, hi, stepUnmap_stepMap, kDir, ite_eq_right]
    intro h
    have := (kSymbols_col2 _ h).1
    simp [ZZPATTERN.sq] at this
  | succ j =>
    rw [stepMap_succ_col1, ladderDir_stepMap φ g s j _ (by simp [ZZPATTERN.sq])
      (by simp [ZZPATTERN.sq]), kDir, ite_eq_right]
    intro h
    have := (kSymbols_col2 _ h).2.1
    simp [ZZPATTERN.sq] at this

/-! ## The claim -/

theorem adaptive : Adaptive := by
  intro M φ g s s' a ha h
  obtain ⟨j, hj, p, hp, rfl⟩ := mem_ladder.1 ha
  obtain ⟨h1, h13, hp1, -⟩ := kSites_col p hp
  by_cases hp2 : 2 ≤ p 0
  · rw [ladderDir_stepMap φ g s j p hp2 h13, ladderDir_stepMap φ g s' j p hp2 h13]
    by_cases hsym : p ∈ kSymbols
    · rw [kDir_sym _ _ _ _ hsym, kDir_sym _ _ _ _ hsym]
      have hrank := measRank_stepMap j p hp2 h13
      have hlp : 2 ≤ localRank p := (kSites_rank p hp).2.1 hp2
      have hE : kExps s j = kExps s' j := by
        refine kExps_congr s s' j (fun i hi q hq hq12 => h _ (stepMap_mem_ladder (by omega) hq) ?_)
        have := measRank_le i q hq hq12
        have := (kSites_rank q hq).1 hq12
        nlinarith
      rw [hE, kAngle_congr φ g (kExps s' j) _ _ p hsym (fun q hq hlt => ?_)]
      have hq12 : q 0 ≤ 12 := by
        by_contra hc
        have hq13 : q 0 = 13 := by have := (kSites_col q hq).2.1; omega
        rcases (kSites_col q hq).2.2.2 hq13 with rfl | rfl <;> rw [localRank_col13] at hlt <;>
          have := (kSites_rank p hp).1 (kSymbols_col2 p hsym).2.1 <;> omega
      refine h _ (stepMap_mem_ladder hj hq) ?_
      have := measRank_le j q hq hq12
      omega
    · rw [kDir_x _ _ _ _ hsym, kDir_x _ _ _ _ hsym]
  · rcases hp1 (by omega) with rfl | rfl
    · rw [ladderDir_col1 φ g s j 1, ladderDir_col1 φ g s' j 1]
    · rw [ladderDir_col1 φ g s j 3, ladderDir_col1 φ g s' j 3]

end

end QCertBench.KITAEVMBQC
