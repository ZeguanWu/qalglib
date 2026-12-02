import QCertBench.KITAEVGEN.Chain
import QCertBench.KITAEVGEN.Rounds

/-!
# KITAEVGEN: the measurement counts (the claim `Counts`)

The qubits of the glued graph are counted panel by panel, along the gluing of `Chain.lean`: panel
`(m, J + 1)` shares with the panels before it exactly its two inputs (`inter_eq`), so it adds
`|panelSites| − 2` qubits, and all its boxes with symbols (`card_accC`, `card_adapt`). With
`|panelSites N j| = 20 + 4[j = 1] + 4[j = N − 1]` and `7 + 3[j = 1] + 3[j = N − 1]` boxes with symbols, a
step adds `18N − 10` qubits and `7N − 1` boxes; the inputs of step 0 are `N` more qubits. The measured
qubits are all but the `N` outputs; the step inputs are `NM` of them (`card_chainInputs`).
-/

namespace QCertBench.KITAEVGEN

open QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.ZZPATTERN QCertBench.KITAEVMBQC
  QCertBench.KITAEVCHAIN

noncomputable section

/-! ## The panels -/

lemma card_panelSites (N j : ℕ) :
    (panelSites N j).card = 20 + (if j = 1 then 4 else 0) + (if j = N - 1 then 4 else 0) := by
  by_cases h1 : j = 1 <;> by_cases h2 : j = N - 1
  · simp only [panelSites, eq_true h1, eq_true h2, ↓reduceIte]; decide
  · simp only [panelSites, eq_true h1, eq_false h2, ↓reduceIte, Finset.union_empty]; decide
  · simp only [panelSites, eq_false h1, eq_true h2, ↓reduceIte, Finset.union_empty]; decide
  · simp only [panelSites, eq_false h1, eq_false h2, ↓reduceIte, Finset.union_empty]; decide

lemma card_panelSymbols (N j : ℕ) :
    (panelSymbols N j).card = 7 + (if j = 1 then 3 else 0) + (if j = N - 1 then 3 else 0) := by
  by_cases h1 : j = 1 <;> by_cases h2 : j = N - 1
  · simp only [panelSymbols, eq_true h1, eq_true h2, ↓reduceIte]; decide
  · simp only [panelSymbols, eq_true h1, eq_false h2, ↓reduceIte, Finset.union_empty]; decide
  · simp only [panelSymbols, eq_false h1, eq_true h2, ↓reduceIte, Finset.union_empty]; decide
  · simp only [panelSymbols, eq_false h1, eq_false h2, ↓reduceIte, Finset.union_empty]; decide

lemma symbols_sub (N j : ℕ) : panelSymbols N j ⊆ panelSites N j := by
  by_cases h1 : j = 1 <;> by_cases h2 : j = N - 1
  · simp only [panelSymbols, panelSites, eq_true h1, eq_true h2, ↓reduceIte]; decide
  · simp only [panelSymbols, panelSites, eq_true h1, eq_false h2, ↓reduceIte, Finset.union_empty]; decide
  · simp only [panelSymbols, panelSites, eq_false h1, eq_true h2, ↓reduceIte, Finset.union_empty]; decide
  · simp only [panelSymbols, panelSites, eq_false h1, eq_false h2, ↓reduceIte, Finset.union_empty]; decide

lemma mem_pref {N m J a b : ℕ} : (a, b) ∈ pref N m J ↔ (a < m ∧ 1 ≤ b ∧ b ≤ N - 1) ∨ (a = m ∧ 1 ≤ b ∧ b ≤ J) := by
  simp only [pref, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, Finset.mem_singleton]

/-- A placed site is a qubit measured off `x̂` exactly when the site is a box with a symbol. -/
lemma adaptive_place (N m j : ℕ) (p : Site 2) :
    chainAdaptive N (kPlace N m j p) ↔ p ∈ panelSymbols N j := by
  obtain ⟨h91, h133, h131, h51, h11, h13⟩ := shared_x
  by_cases hs : p ∈ panelSymbols N j
  · have hu : p ∈ coreSymbols ∪ headSymbols ∪ tailSymbols := by
      by_contra hc
      exact not_sym N j hc hs
    have hne : p ≠ sq 5 1 ∧ p ≠ sq 1 1 ∧ p ≠ sq 1 3 := by
      revert hu
      generalize p = q
      revert q
      decide
    rw [kPlace_own N m j p hne.1 hne.2.1 hne.2.2]
    exact iff_of_true hs hs
  · refine iff_of_false ?_ hs
    unfold chainAdaptive kPlace
    split_ifs with ha hb hc hd
    · exact not_sym _ _ h91
    · exact not_sym _ _ h133
    · exact not_sym _ _ h133
    · exact not_sym _ _ h131
    · exact hs

lemma core_mem {N j : ℕ} (c r : ℤ) (h : sq c r ∈ coreSites) : sq c r ∈ panelSites N j :=
  core_sub N j h

/-! ## Panel by panel -/

section Acc

variable (N : ℕ) (hN : 2 ≤ N)

include hN in
lemma front_mem (m J : ℕ) (hJ : J ≤ N - 1) (k : ℕ) (hk : k < N) : front N m J k ∈ accC N m J := by
  have hpref : ∀ m' j', (m', j') ∈ pref N m J → ∀ p ∈ panelSites N j',
      kPlace N m' j' p ∈ accC N m J := fun m' j' hmj p hp =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(m', j'), hmj, Finset.mem_image_of_mem _ hp⟩)
  unfold front
  split_ifs with h1 h2 h3
  · rw [← kPlace_own N m (k + 1) (sq 13 3) (by decide) (by decide) (by decide)]
    refine hpref m (k + 1) ?_ _ (core_mem 13 3 (by decide))
    exact mem_pref.2 (by omega)
  · rw [← kPlace_own N m J (sq 13 1) (by decide) (by decide) (by decide)]
    refine hpref m J ?_ _ ?_
    · exact mem_pref.2 (by omega)
    · rw [panelSites, ite_eq_left h3]
      exact Finset.mem_union_right _ (by decide)
  · rw [← kPlace_own N m J (sq 9 1) (by decide) (by decide) (by decide)]
    refine hpref m J ?_ _ (core_mem 9 1 (by decide))
    exact mem_pref.2 (by omega)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ (⟨k, hk⟩ : Fin N)))
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [kInAt_succ N m' hN k hk, kOutAt]
      split_ifs with h4
      · refine hpref m' (k + 1) ?_ _ (core_mem 13 3 (by decide))
        exact mem_pref.2 (by omega)
      · refine hpref m' (N - 1) ?_ _ ?_
        · exact mem_pref.2 (by omega)
        · rw [panelSites, ite_eq_left rfl]
          exact Finset.mem_union_right _ (by decide)

include hN in
/-- **Panel `(m, J + 1)` shares with the panels before it exactly its two inputs.** -/
lemma inter_eq (m J : ℕ) (hJ : J + 1 ≤ N - 1) :
    accC N m J ∩ (kPanel N m (J + 1)).verts =
      {kPlace N m (J + 1) (pIn (J + 1) 0), kPlace N m (J + 1) (pIn (J + 1) 1)} := by
  ext a
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨i, hi⟩ := hov_panel N m J a ha hb
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm
  · rintro (rfl | rfl)
    · refine ⟨?_, Finset.mem_image_of_mem _ (pIn_mem N (J + 1) 0)⟩
      rw [← front_in N m J hJ 0]
      exact front_mem N hN m J (by omega) _ (pairW N (J + 1) (by omega) (by omega) 0).2
    · refine ⟨?_, Finset.mem_image_of_mem _ (pIn_mem N (J + 1) 1)⟩
      rw [← front_in N m J hJ 1]
      exact front_mem N hN m J (by omega) _ (pairW N (J + 1) (by omega) (by omega) 1).2

lemma pIn_ne (j : ℕ) : pIn j 0 ≠ pIn j 1 := by
  by_cases h : j = 1 <;> simp only [pIn, h, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    decide

lemma card_verts (m j : ℕ) : (kPanel N m j).verts.card = (panelSites N j).card :=
  Finset.card_image_of_injective _ (kPlace_injective N m j)

include hN in
lemma card_step (m J : ℕ) (hJ : J + 1 ≤ N - 1) :
    (accC N m (J + 1)).card + 2 = (accC N m J).card + (panelSites N (J + 1)).card := by
  rw [accC_succ, ← card_verts N m (J + 1), ← Finset.card_union_add_card_inter, inter_eq N hN m J hJ,
    Finset.card_pair ((kPlace_injective N m (J + 1)).ne (pIn_ne (J + 1)))]

include hN in
lemma card_inner (m : ℕ) (h0 : (accC N m 0).card = N + m * (18 * N - 10)) :
    ∀ J, J ≤ N - 1 → (accC N m J).card =
      N + m * (18 * N - 10) + 18 * J + (if 1 ≤ J then 4 else 0) + (if J = N - 1 then 4 else 0) := by
  intro J
  induction J with
  | zero =>
    intro _
    rw [h0, ite_eq_right (show ¬ 1 ≤ 0 by omega), ite_eq_right (show ¬ 0 = N - 1 by omega)]
    simp
  | succ J ih =>
    intro hJ
    have h1 := card_step N hN m J hJ
    have h2 := card_panelSites N (J + 1)
    have h3 := ih (by omega)
    split_ifs at h2 h3 ⊢ <;> omega

lemma pref_zero (N : ℕ) : pref N 0 0 = ∅ := by
  ext ⟨a, b⟩
  simp [pref]

include hN in
lemma card_zero (m : ℕ) : (accC N m 0).card = N + m * (18 * N - 10) := by
  induction m with
  | zero =>
    rw [accC, pref_zero, Finset.biUnion_empty, Finset.union_empty, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
    ring
  | succ m ih =>
    have h := card_inner N hN m ih (N - 1) le_rfl
    rw [accC, ← pref_next, ← accC, h, ite_eq_left (show 1 ≤ N - 1 by omega), ite_eq_left rfl, add_mul,
      one_mul]
    generalize m * (18 * N - 10) = X
    omega

/-- The boxes with symbols among the qubits after the panels `pref N m J`. -/
def adC (N m J : ℕ) : Finset KQ :=
  (accC N m J).filter fun a => chainAdaptive N a

lemma verts_adapt (m j : ℕ) :
    (kPanel N m j).verts.filter (fun a => chainAdaptive N a) = (panelSymbols N j).image (kPlace N m j) := by
  ext a
  simp only [Finset.mem_filter, Panel.verts, kPanel, Finset.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ha⟩
    exact ⟨p, (adaptive_place N m j p).1 ha, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, symbols_sub N j hp, rfl⟩, (adaptive_place N m j p).2 hp⟩

lemma pIn_not_sym (N j : ℕ) (i : Fin 2) : pIn j i ∉ panelSymbols N j := by
  obtain ⟨-, -, -, h51, h11, h13⟩ := shared_x
  fin_cases i
  · by_cases h : j = 1
    · simp only [pIn, h, ↓reduceIte, Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue]
      exact not_sym _ _ h11
    · simp only [pIn, h, ↓reduceIte, Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue]
      exact not_sym _ _ h51
  · exact not_sym _ _ h13

include hN in
lemma card_adapt_step (m J : ℕ) (hJ : J + 1 ≤ N - 1) :
    (adC N m (J + 1)).card = (adC N m J).card + (panelSymbols N (J + 1)).card := by
  rw [adC, accC_succ, Finset.filter_union, Finset.card_union_of_disjoint, ← adC, verts_adapt,
    Finset.card_image_of_injective _ (kPlace_injective N m (J + 1))]
  rw [Finset.disjoint_left]
  intro a ha hb
  have hab : a ∈ accC N m J ∩ (kPanel N m (J + 1)).verts :=
    Finset.mem_inter.2 ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 hb).1⟩
  rw [inter_eq N hN m J hJ, Finset.mem_insert, Finset.mem_singleton] at hab
  have hA := (Finset.mem_filter.1 ha).2
  rcases hab with rfl | rfl
  · exact pIn_not_sym N (J + 1) 0 ((adaptive_place N m (J + 1) _).1 hA)
  · exact pIn_not_sym N (J + 1) 1 ((adaptive_place N m (J + 1) _).1 hA)

include hN in
lemma card_adapt_inner (m : ℕ) (h0 : (adC N m 0).card = m * (7 * N - 1)) :
    ∀ J, J ≤ N - 1 → (adC N m J).card =
      m * (7 * N - 1) + 7 * J + (if 1 ≤ J then 3 else 0) + (if J = N - 1 then 3 else 0) := by
  intro J
  induction J with
  | zero =>
    intro _
    rw [h0, ite_eq_right (show ¬ 1 ≤ 0 by omega), ite_eq_right (show ¬ 0 = N - 1 by omega)]
    simp
  | succ J ih =>
    intro hJ
    have h1 := card_adapt_step N hN m J hJ
    have h2 := card_panelSymbols N (J + 1)
    have h3 := ih (by omega)
    split_ifs at h2 h3 ⊢ <;> omega

include hN in
lemma card_adapt_zero (m : ℕ) : (adC N m 0).card = m * (7 * N - 1) := by
  induction m with
  | zero =>
    rw [zero_mul, Finset.card_eq_zero, adC, accC, pref_zero, Finset.biUnion_empty, Finset.union_empty]
    refine Finset.filter_eq_empty_iff.2 fun a ha => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 ha
    show ¬ chainAdaptive N (kInAt N 0 k)
    obtain ⟨-, -, -, -, h11, h13⟩ := shared_x
    unfold kInAt
    split_ifs
    · exact fun h => not_sym N 1 h11 ((adaptive_place N 0 1 _).1 h)
    · exact fun h => not_sym N k h13 ((adaptive_place N 0 k _).1 h)
  | succ m ih =>
    have h := card_adapt_inner N hN m ih (N - 1) le_rfl
    rw [adC, accC, ← pref_next, ← accC, ← adC, h, ite_eq_left (show 1 ≤ N - 1 by omega), ite_eq_left rfl,
      add_mul, one_mul]
    generalize m * (7 * N - 1) = X
    omega

end Acc

/-! ## The step inputs and the outputs -/

section IO

variable (N : ℕ) (hN : 2 ≤ N)

include hN in
lemma kInAt_inj {m m' k k' : ℕ} (hk : k < N) (hk' : k' < N) (h : kInAt N m k = kInAt N m' k') :
    m = m' ∧ k = k' := by
  rcases m with _ | m <;> rcases m' with _ | m'
  · exact ⟨rfl, kInAt_zero_injective N h⟩
  · rw [kInAt_succ N m' hN k' hk', kInAt_zero, kOutAt_eq] at h
    split_ifs at h <;> simp [Prod.ext_iff, sq_eq_sq] at h
  · rw [kInAt_succ N m hN k hk, kInAt_zero, kOutAt_eq] at h
    split_ifs at h <;> simp [Prod.ext_iff, sq_eq_sq] at h
  · rw [kInAt_succ N m hN k hk, kInAt_succ N m' hN k' hk'] at h
    have h1 : m = m' := by
      have := congrArg Prod.fst h
      rw [kOutAt_eq, kOutAt_eq] at this
      split_ifs at this <;> simpa using this
    subst h1
    exact ⟨rfl, kOutAt_inj N m hk hk' h⟩

include hN in
lemma card_chainInputs (M : ℕ) : (chainInputs N M).card = N * M := by
  rw [chainInputs, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun m _ => Finset.card_image_of_injOn fun k hk k' hk' h =>
      (kInAt_inj N hN (Finset.mem_range.1 hk) (Finset.mem_range.1 hk') h).2]
    simp [mul_comm]
  · intro m _ m' _ hmm'
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨k', hk', h⟩ := Finset.mem_image.1 hb
    exact hmm' (kInAt_inj N hN (Finset.mem_range.1 hk') (Finset.mem_range.1 hk) h).1.symm

/-- The outputs of the `M`-step pattern. -/
def outSet (N M : ℕ) : Finset KQ :=
  (Finset.range N).image (kOutAt N (M - 1))

lemma card_outSet (M : ℕ) : (outSet N M).card = N := by
  rw [outSet, Finset.card_image_of_injOn fun k hk k' hk' h =>
    kOutAt_inj N (M - 1) (Finset.mem_range.1 hk) (Finset.mem_range.1 hk') h, Finset.card_range]

lemma mem_CO_iff (M : ℕ) (hM : 1 ≤ M) (b : kVerts N M) :
    b ∈ (kGateN N M hN hM).CO ↔ (b : KQ) ∈ outSet N M := by
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, outSet, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.2, rfl⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, Subtype.ext h⟩

/-- **The measured qubits**, filtered by `P`, counted as qubits of the glued graph. -/
lemma card_meas_filter (M : ℕ) (hM : 1 ≤ M) (Q : kVerts N M → Prop) [DecidablePred Q]
    (P : KQ → Prop) [DecidablePred P] (hQ : ∀ b, Q b ↔ P b) :
    (((kGateN N M hN hM).CI ∪ (kGateN N M hN hM).CM).filter Q).card =
      ((kVerts N M \ outSet N M).filter P).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_sdiff, Function.Embedding.coe_subtype,
    mem_meas_iff, mem_CO_iff N hN M hM, hQ]
  constructor
  · rintro ⟨b, ⟨hb, hP⟩, rfl⟩
    exact ⟨⟨b.2, hb⟩, hP⟩
  · rintro ⟨⟨ha, hb⟩, hP⟩
    exact ⟨⟨a, ha⟩, ⟨hb, hP⟩, rfl⟩

lemma card_filter_not_mem (s t : Finset KQ) (h : t ⊆ s) :
    (s.filter fun a => ¬ a ∈ t).card = s.card - t.card := by
  rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset h]

end IO

/-! ## The claim -/

lemma accC_last (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) : accC N (M - 1) (N - 1) = kVerts N M := by
  rw [accC, pref_last N M hM]
  refine Finset.union_eq_right.2 fun a ha => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 ha
  exact kInAt_mem hN (by omega) k

/-- **The claim `Counts`**: `(18N − 10)M + N` qubits, `(18N − 10)M` measured, `(17N − 10)M` measurements on the
square-lattice cluster, `(7N − 1)M` on the compactified one. -/
theorem counts : Counts := by
  intro N M hN hM
  have hout : outSet N M ⊆ kVerts N M := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    exact kOutAt_mem hN (by omega) ⟨k, Finset.mem_range.1 hk⟩
  have hinp : chainInputs N M ⊆ kVerts N M := by
    intro a ha
    obtain ⟨m, hm, ha⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    exact kInAt_mem hN (Finset.mem_range.1 hm) ⟨k, Finset.mem_range.1 hk⟩
  have hdis : Disjoint (chainInputs N M) (outSet N M) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨m, hm, ha⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨k', hk', h⟩ := Finset.mem_image.1 hb
    have hk1 := Finset.mem_range.1 hk
    have hk1' := Finset.mem_range.1 hk'
    have hm1 := Finset.mem_range.1 hm
    rw [← kInAt_succ N (M - 1) hN k' hk1', Nat.sub_add_cancel hM] at h
    have := (kInAt_inj N hN hk1' hk1 h).1
    omega
  have hcard : (kVerts N M).card = N + M * (18 * N - 10) := by
    have h := card_inner N hN (M - 1) (card_zero N hN (M - 1)) (N - 1) le_rfl
    rw [accC_last N M hN hM, ite_eq_left (show 1 ≤ N - 1 by omega), ite_eq_left rfl] at h
    rw [h]
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Nat.add_sub_cancel, add_mul, one_mul]
    generalize M' * (18 * N - 10) = X
    omega
  have hsd : (kVerts N M \ outSet N M).card = M * (18 * N - 10) := by
    rw [Finset.card_sdiff_of_subset hout, hcard, card_outSet]
    omega
  refine ⟨by rw [hcard]; ring, ?_, ?_, ?_⟩
  · -- the measured qubits
    have h := card_meas_filter N hN M hM (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial),
      hsd] at h
    rw [h, mul_comm]
  · -- the SLCS count
    have hsub : chainInputs N M ⊆ kVerts N M \ outSet N M := fun a ha =>
      Finset.mem_sdiff.2 ⟨hinp ha, Finset.disjoint_left.1 hdis ha⟩
    rw [slcsCount, card_meas_filter N hN M hM _ (fun a => ¬ a ∈ chainInputs N M) (fun _ => Iff.rfl),
      card_filter_not_mem _ _ hsub, hsd, card_chainInputs N hN]
    have h18 : 18 * N - 10 = (17 * N - 10) + N := by omega
    rw [h18, Nat.mul_add, mul_comm N M, mul_comm (17 * N - 10) M]
    omega
  · -- the CCS count
    rw [ccsCount, card_meas_filter N hN M hM _ (fun a => chainAdaptive N a) (fun _ => Iff.rfl)]
    have he : (kVerts N M \ outSet N M).filter (fun a => chainAdaptive N a) = adC N (M - 1) (N - 1) := by
      rw [adC, accC_last N M hN hM]
      ext a
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨ha, -⟩, hA⟩
        exact ⟨ha, hA⟩
      · rintro ⟨ha, hA⟩
        refine ⟨⟨ha, fun hb => ?_⟩, hA⟩
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hb
        obtain ⟨-, h133, h131, -, -, -⟩ := shared_x
        rw [kOutAt] at hA
        split_ifs at hA
        · exact not_sym N _ h133 ((adaptive_place N _ _ _).1 hA)
        · exact not_sym N _ h131 ((adaptive_place N _ _ _).1 hA)
    rw [he, card_adapt_inner N hN (M - 1) (card_adapt_zero N hN (M - 1)) (N - 1) le_rfl,
      ite_eq_left (show 1 ≤ N - 1 by omega), ite_eq_left rfl]
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Nat.add_sub_cancel, mul_comm (7 * N - 1), add_mul, one_mul]
    generalize M' * (7 * N - 1) = X
    omega

end

end QCertBench.KITAEVGEN
