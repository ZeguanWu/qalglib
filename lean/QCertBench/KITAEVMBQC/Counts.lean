import QCertBench.KITAEVMBQC.Rounds

/-!
# KITAEVMBQC: the measurement counts (the claim `Counts`)

The sites of `M` steps at columns `1`–`12` of each step are the injective image of
`{0, …, M − 1} × K` for the sites `K` of Fig. S3(a) at columns `1`–`12` (`card_img`); the last column of
each step is the first column of the next, except for the two outputs (`ladder_eq`). So the measured
sites are the image of the 26 sites of `K12`, the measured sites that are not inputs of a step the image
of the 24 sites of `K212`, and the measurements off `x̂` the image of the 13 boxes with symbols.
-/

namespace QCertBench.KITAEVMBQC

open Matrix QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.ZZPATTERN QCertBench.CLUSTERLAYOUT

noncomputable section

/-! ## Images of the step coordinates -/

lemma stepMap_inj2 {m m' : ℕ} {p p' : Site 2} (hp : 1 ≤ p 0 ∧ p 0 ≤ 12) (hp' : 1 ≤ p' 0 ∧ p' 0 ≤ 12)
    (h : stepMap m p = stepMap m' p') : m = m' ∧ p = p' := by
  have h0 := congrFun h 0
  rw [stepMap_zero', stepMap_zero'] at h0
  have hm : m = m' := by omega
  subst hm
  exact ⟨rfl, stepMap_injective m h⟩

/-- `{stepMap m p | m < M, p ∈ T}`. -/
def img (T : Finset (Site 2)) (M : ℕ) : Finset (Site 2) :=
  ((Finset.range M) ×ˢ T).image fun x => stepMap x.1 x.2

lemma mem_img {T : Finset (Site 2)} {M : ℕ} {a : Site 2} :
    a ∈ img T M ↔ ∃ m < M, ∃ p ∈ T, stepMap m p = a := by
  simp only [img, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨m, p, ⟨hm, hp⟩, h⟩
    exact ⟨m, hm, p, hp, h⟩
  · rintro ⟨m, hm, p, hp, h⟩
    exact ⟨m, p, ⟨hm, hp⟩, h⟩

lemma card_img (T : Finset (Site 2)) (hT : ∀ p ∈ T, 1 ≤ p 0 ∧ p 0 ≤ 12) (M : ℕ) :
    (img T M).card = M * T.card := by
  rw [img, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨m, p⟩ hx ⟨m', p'⟩ hx' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hx hx'
  obtain ⟨rfl, rfl⟩ := stepMap_inj2 (hT p hx.2) (hT p' hx'.2) h
  rfl

/-- The sites of Fig. S3(a) at columns `1`–`12`. -/
def K12 : Finset (Site 2) :=
  kSites.filter fun p => p 0 ≤ 12

/-- The sites of Fig. S3(a) at columns `2`–`12`. -/
def K212 : Finset (Site 2) :=
  kSites.filter fun p => 2 ≤ p 0 ∧ p 0 ≤ 12

lemma K_facts : K12.card = 26 ∧ K212.card = 24 ∧ kSymbols.card = 13 ∧
    (∀ p ∈ K12, 1 ≤ p 0 ∧ p 0 ≤ 12) ∧ (∀ p ∈ K212, 1 ≤ p 0 ∧ p 0 ≤ 12) ∧
    (∀ p ∈ kSymbols, 1 ≤ p 0 ∧ p 0 ≤ 12) ∧ kSymbols ⊆ K212 ∧ K212 ⊆ K12 ∧
    (∀ p ∈ K12, p ∉ K212 → p = sq 1 1 ∨ p = sq 1 3) ∧ sq 1 1 ∈ K12 ∧ sq 1 3 ∈ K12 ∧
    sq 1 1 ∉ K212 ∧ sq 1 3 ∉ K212 := by
  decide

lemma ladderOut_eq' (M : ℕ) :
    ladderOut M 0 = stepMap (M - 1) (sq 13 3) ∧ ladderOut M 1 = stepMap (M - 1) (sq 13 1) := by
  constructor <;> simp [ladderOut]

/-- **The sites of `M` steps**: the image of `K12` and the two outputs. -/
lemma ladder_eq (M : ℕ) (hM : 1 ≤ M) : ladder M = img K12 M ∪ {ladderOut M 0, ladderOut M 1} := by
  obtain ⟨o0, o1⟩ := ladderOut_eq' M
  ext a
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_ladder, mem_img]
  constructor
  · rintro ⟨j, hj, p, hp, rfl⟩
    obtain ⟨-, h13, -, hp13⟩ := kSites_col p hp
    by_cases h12 : p 0 ≤ 12
    · exact Or.inl ⟨j, hj, p, Finset.mem_filter.2 ⟨hp, h12⟩, rfl⟩
    · rcases hp13 (by omega) with rfl | rfl
      · by_cases hjM : j + 1 < M
        · refine Or.inl ⟨j + 1, hjM, sq 1 3, K_facts.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
          rw [stepMap_succ_col1]
          norm_num
        · right; right
          rw [o1, show j = M - 1 by omega]
      · by_cases hjM : j + 1 < M
        · refine Or.inl ⟨j + 1, hjM, sq 1 1, K_facts.2.2.2.2.2.2.2.2.2.1, ?_⟩
          rw [stepMap_succ_col1]
          norm_num
        · right; left
          rw [o0, show j = M - 1 by omega]
  · rintro (⟨j, hj, p, hp, rfl⟩ | rfl | rfl)
    · exact ⟨j, hj, p, (Finset.mem_filter.1 hp).1, rfl⟩
    · exact ⟨M - 1, by omega, sq 13 3, by decide, o0.symm⟩
    · exact ⟨M - 1, by omega, sq 13 1, by decide, o1.symm⟩

lemma img_not_out (M : ℕ) (hM : 1 ≤ M) (a : Site 2) (ha : a ∈ img K12 M) :
    a ≠ ladderOut M 0 ∧ a ≠ ladderOut M 1 := by
  obtain ⟨o0, o1⟩ := ladderOut_eq' M
  obtain ⟨j, hj, p, hp, rfl⟩ := mem_img.1 ha
  have hc := (K_facts.2.2.2.1 p hp).2
  constructor <;> intro h <;> [rw [o0] at h; rw [o1] at h] <;>
  · have := congrFun h 0
    rw [stepMap_zero', stepMap_zero'] at this
    simp only [ZZPATTERN.sq, Matrix.cons_val_zero] at this
    omega

lemma mem_CO_iff (M : ℕ) (hM : 1 ≤ M) (b : ladder M) :
    b ∈ (ladderGate M hM).CO ↔ (b : Site 2) = ladderOut M 0 ∨ (b : Site 2) = ladderOut M 1 := by
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_two]
  constructor
  · rintro (h | h) <;> [left; right] <;> rw [← h] <;> rfl
  · rintro (h | h) <;> [left; right] <;> exact Subtype.ext h.symm

lemma mem_meas_iff {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (g : GateCluster V n) (b : V) :
    b ∈ g.CI ∪ g.CM ↔ b ∉ g.CO := by
  simp only [GateCluster.CM, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h)
    · intro hc
      simp only [GateCluster.CI, GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and] at h hc
      obtain ⟨i, rfl⟩ := h
      obtain ⟨j, hj⟩ := hc
      exact g.disj i j hj.symm
    · exact fun hc => h (Or.inr hc)
  · intro h
    by_cases hi : b ∈ g.CI
    · exact Or.inl hi
    · exact Or.inr fun hc => hc.elim hi h

/-- **The measured sites** of `M` steps, filtered by `Q`, counted as sites of `ℤ²`. -/
lemma card_meas (M : ℕ) (hM : 1 ≤ M) (Q : ladder M → Prop) [DecidablePred Q] (P : Site 2 → Prop)
    [DecidablePred P] (hQ : ∀ b, Q b ↔ P b) :
    (((ladderGate M hM).CI ∪ (ladderGate M hM).CM).filter Q).card = ((img K12 M).filter P).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype, mem_meas_iff,
    mem_CO_iff, hQ]
  constructor
  · rintro ⟨b, ⟨hb, hP⟩, rfl⟩
    refine ⟨?_, hP⟩
    have hb2 : (b : Site 2) ∈ img K12 M ∪ {ladderOut M 0, ladderOut M 1} := by
      rw [← ladder_eq M hM]
      exact b.2
    rcases Finset.mem_union.1 hb2 with h | h
    · exact h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact absurd h hb
  · rintro ⟨ha, hP⟩
    have hl : a ∈ ladder M := by
      rw [ladder_eq M hM]
      exact Finset.mem_union_left _ ha
    obtain ⟨h0, h1⟩ := img_not_out M hM a ha
    exact ⟨⟨a, hl⟩, ⟨by rintro (h | h) <;> [exact h0 h; exact h1 h], hP⟩, rfl⟩

/-! ## The counts -/

lemma stepInputs_eq (M : ℕ) : stepInputs M = img {sq 1 1, sq 1 3} M := by
  ext a
  simp only [stepInputs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton, mem_img]
  constructor
  · rintro ⟨m, hm, rfl | rfl⟩
    · exact ⟨m, hm, sq 1 1, by simp, rfl⟩
    · exact ⟨m, hm, sq 1 3, by simp, rfl⟩
  · rintro ⟨m, hm, p, hp, rfl⟩
    rcases hp with rfl | rfl
    · exact ⟨m, hm, Or.inl rfl⟩
    · exact ⟨m, hm, Or.inr rfl⟩

lemma notAdaptive_col1 (j : ℕ) (r : ℤ) : ¬ ladderAdaptive (stepMap j (sq 1 r)) := by
  intro h
  cases j with
  | zero =>
    have hi : stepIdx (stepMap 0 (sq 1 r)) = 0 := by
      simp [stepIdx, stepMap, ZZPATTERN.sq]
    rw [ladderAdaptive, hi, stepUnmap_stepMap] at h
    have := (kSymbols_col2 _ h).1
    simp [ZZPATTERN.sq] at this
  | succ j =>
    rw [ladderAdaptive, stepMap_succ_col1, stepIdx_stepMap j _ (by simp [ZZPATTERN.sq])
      (by simp [ZZPATTERN.sq]), stepUnmap_stepMap] at h
    have := (kSymbols_col2 _ h).2.1
    simp [ZZPATTERN.sq] at this

theorem counts : Counts := by
  intro M hM
  obtain ⟨c26, c24, c13, h12, h212, hsym, hsub, hsub', hrest, h11, h13, n11, n13⟩ := K_facts
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the sites
    have hne : ladderOut M 0 ≠ ladderOut M 1 := by
      intro h
      have := congrFun h 1
      simp only [ladderOut, stepMap_one', ZZPATTERN.sq, Matrix.cons_val_one, Matrix.cons_val_zero] at this
      split_ifs at this <;> simp at this
    have hdisj : Disjoint (img K12 M) {ladderOut M 0, ladderOut M 1} := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨h0, h1⟩ := img_not_out M hM a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h <;> [exact h0 h; exact h1 h]
    rw [ladder_eq M hM, Finset.card_union_of_disjoint hdisj, card_img K12 h12, c26,
      Finset.card_pair hne]
    ring
  · -- the measured sites
    have h := card_meas M hM (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial),
      card_img K12 h12, c26] at h
    rw [h]
    ring
  · -- the SLCS count
    rw [slcsCount, card_meas M hM _ (fun a => ¬ a ∈ stepInputs M) (fun _ => Iff.rfl)]
    have he : (img K12 M).filter (fun a => ¬ a ∈ stepInputs M) = img K212 M := by
      ext a
      rw [Finset.mem_filter, stepInputs_eq, mem_img, mem_img, mem_img]
      constructor
      · rintro ⟨⟨m, hm, p, hp, rfl⟩, hn⟩
        refine ⟨m, hm, p, ?_, rfl⟩
        by_contra hc
        rcases hrest p hp hc with rfl | rfl
        · exact hn ⟨m, hm, sq 1 1, by simp, rfl⟩
        · exact hn ⟨m, hm, sq 1 3, by simp, rfl⟩
      · rintro ⟨m, hm, p, hp, rfl⟩
        refine ⟨⟨m, hm, p, hsub' hp, rfl⟩, ?_⟩
        rintro ⟨m', hm', p', hp', h⟩
        have hp'c : 1 ≤ p' 0 ∧ p' 0 ≤ 12 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
          rcases hp' with rfl | rfl <;> simp [ZZPATTERN.sq]
        obtain ⟨-, rfl⟩ := stepMap_inj2 hp'c (h212 p hp) h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
        rcases hp' with rfl | rfl
        · exact n11 hp
        · exact n13 hp
    rw [he, card_img K212 h212, c24]
    ring
  · -- the CCS count
    rw [ccsCount, card_meas M hM _ ladderAdaptive (fun _ => Iff.rfl)]
    have he : (img K12 M).filter ladderAdaptive = img kSymbols M := by
      ext a
      rw [Finset.mem_filter, mem_img, mem_img]
      constructor
      · rintro ⟨⟨m, hm, p, hp, rfl⟩, had⟩
        refine ⟨m, hm, p, ?_, rfl⟩
        by_cases hp2 : 2 ≤ p 0
        · rwa [ladderAdaptive, stepIdx_stepMap m p hp2 (by have := (h12 p hp).2; omega),
            stepUnmap_stepMap] at had
        · have hp1 : p 0 = 1 := by have := (h12 p hp).1; omega
          rcases (kSites_col p (Finset.mem_filter.1 hp).1).2.2.1 hp1 with rfl | rfl
          · exact absurd had (notAdaptive_col1 m 1)
          · exact absurd had (notAdaptive_col1 m 3)
      · rintro ⟨m, hm, p, hp, rfl⟩
        refine ⟨⟨m, hm, p, hsub' (hsub hp), rfl⟩, ?_⟩
        rw [ladderAdaptive, stepIdx_stepMap m p (kSymbols_col2 p hp).1
          (by have := (kSymbols_col2 p hp).2.1; omega), stepUnmap_stepMap]
        exact hp
    rw [he, card_img kSymbols hsym, c13]
    ring

end

end QCertBench.KITAEVMBQC
