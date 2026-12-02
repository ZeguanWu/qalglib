import QCertBench.HUBBARDGEN.Rounds

/-!
# HUBBARDGEN: the measurement counts (the claim `Counts`)

The qubits of the glued graph are counted panel by panel, along the gluing of `Chain.lean`: panel
`(m, J + 1)` shares with the panels before it (and the inputs of step 0) exactly its four inputs
(`inter_eq`), so it adds its qubits less four, 158 for Fig. S5(a) and 172 for Fig. S5(b), and all its boxes
with symbols, 34 and 36 (`card_inner`, `card_adapt_inner`). A step adds `158(N − 2) + 172 = 158N − 144`
qubits and `34(N − 2) + 36 = 34N − 32` boxes; the inputs of step 0 are `2N` more qubits. The measured qubits
are all but the `2N` outputs; the step inputs are `2NM` of them (`card_hChainInputs`).
-/

namespace QCertBench.HUBBARDGEN

open QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.ZZPATTERN QCertBench.KITAEVMBQC
  QCertBench.KITAEVCHAIN QCertBench.HUBBARDMBQC
open QCertBench.KITAEVGEN (sq_eq_sq)

noncomputable section

/-! ## One panel -/

lemma card_hPanel (last : Bool) : (hPanel last).verts.card = if last then 176 else 162 := by
  cases last <;> decide +kernel

lemma card_hSymbols (last : Bool) : (hSymbols last).card = if last then 36 else 34 := by
  cases last <;> decide

lemma hSymbols_sub (last : Bool) : hSymbols last ⊆ (hPanel last).verts := by
  cases last <;> decide +kernel

lemma card_hPanelAt (N m j : ℕ) : (hPanelAt N m j).verts.card = (hPanel (isW N j)).verts.card := by
  rw [hPanelAt_verts, Finset.card_image_of_injective _ (hQubit_injective N m j)]

/-- The site a qubit of a panel is named after: its own, or an output of an earlier panel. -/
lemma hQubit_site (N m j : ℕ) (q : Site 2) :
    (hQubit N m j q).2.2 = q ∨ (hQubit N m j q).2.2 = sq 39 5 ∨ (hQubit N m j q).2.2 = sq 43 7 ∨
      (hQubit N m j q).2.2 = sq 47 3 ∨ (hQubit N m j q).2.2 = sq 47 1 ∨ (hQubit N m j q).2.2 = sq 47 7 ∨
      (hQubit N m j q).2.2 = sq 47 5 := by
  unfold hQubit
  split_ifs <;> simp

/-- The sites of a panel that its inputs are named after are not boxes with symbols. -/
lemma hQubit_hIn_not_sym (N m j : ℕ) (i : Fin 4) (l : Bool) : (hQubit N m j (hIn i)).2.2 ∉ hSymbols l := by
  obtain ⟨-, -, -, -, s5, s6, s7, s8, s9, s10⟩ := shared_not_sym l
  rcases hQubit_site N m j (hIn i) with h | h | h | h | h | h | h <;> rw [h]
  · exact hIn_not_sym l i
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10

/-- **A placed qubit is measured off `x̂` exactly when it is a box with a symbol of its panel.** -/
lemma adaptive_qubit (N m j : ℕ) (q : Site 2) :
    hChainAdaptive N (hQubit N m j q) ↔ q ∈ hSymbols (isW N j) := by
  by_cases hq : ∃ i, q = hIn i
  · obtain ⟨i, rfl⟩ := hq
    exact iff_of_false (hQubit_hIn_not_sym N m j i _) (hIn_not_sym _ i)
  · simp only [not_exists] at hq
    rw [hQubit_own' N m j q fun i h => hq i h]
    rfl

lemma verts_adapt (N m j : ℕ) :
    (hPanelAt N m j).verts.filter (fun a => hChainAdaptive N a) =
      (hSymbols (isW N j)).image (hQubit N m j) := by
  rw [hPanelAt_verts, Finset.filter_image]
  congr 1
  ext q
  simp only [Finset.mem_filter, adaptive_qubit]
  exact ⟨fun h => h.2, fun h => ⟨hSymbols_sub _ h, h⟩⟩

/-! ## Panel by panel -/

lemma hOutN_mem (l : Bool) (w : ℕ) : hOutN l w ∈ hSites l := by
  unfold hOutN
  cases l <;> split_ifs <;> simp_all [hSites, wSites, vSites, mem_seg']

lemma placed_mem (N m' m J j : ℕ) (hmj : (m', j) ∈ gPref N m J) (p : Site 2) (hp : p ∈ hSites (isW N j)) :
    hPlace N m' j p ∈ gAccC N m J :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(m', j), hmj, Finset.mem_image_of_mem _ hp⟩)

lemma front_mem (N : ℕ) (hN : 2 ≤ N) (m J : ℕ) (k : ℕ) (hk : k < 2 * N) :
    gFront N m J k ∈ gAccC N m J := by
  unfold gFront
  split_ifs with h1 h2
  · have hw : hOutN false (k % 2) ∈ hSites (isW N (k / 2 + 1)) := by
      obtain ⟨-, -, -, -, h473, h471⟩ := io_mem (isW N (k / 2 + 1))
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h]
      · exact h473
      · exact h471
    exact placed_mem N m m J _ (mem_gPref.2 (by omega)) _ hw
  · exact placed_mem N m m J J (mem_gPref.2 (by omega)) _ (hOutN_mem _ _)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ (⟨k, hk⟩ : Fin (2 * N))))
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hInAt_succ N m' k hN hk]
      have hwN : isW N (N - 1) = true := by simp [isW]
      unfold hOutAt
      split_ifs with h4 h5 h6
      · exact placed_mem N m' (m' + 1) J _ (mem_gPref.2 (by omega)) _ (io_mem _).2.2.2.2.1
      · exact placed_mem N m' (m' + 1) J _ (mem_gPref.2 (by omega)) _ (io_mem _).2.2.2.2.2
      · exact placed_mem N m' (m' + 1) J _ (mem_gPref.2 (by omega)) _ (hwN ▸ io_mem_w.1)
      · exact placed_mem N m' (m' + 1) J _ (mem_gPref.2 (by omega)) _ (hwN ▸ io_mem_w.2)

/-- **Panel `(m, J + 1)` shares with the panels before it exactly its four inputs** (KITAEVCHAIN's review
note N2: no other identification). -/
lemma inter_eq (N : ℕ) (hN : 2 ≤ N) (m J : ℕ) (hJ : J + 1 ≤ N - 1) :
    gAccC N m J ∩ (hPanelAt N m (J + 1)).verts =
      Finset.univ.image fun i : Fin 4 => hPlace N m (J + 1) (hIn i) := by
  ext a
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hb⟩
    exact hov_panel N m J a ha hb
  · rintro ⟨i, rfl⟩
    refine ⟨?_, Finset.mem_image_of_mem _ ?_⟩
    · rw [← front_in N m J hJ i]
      exact front_mem N hN m J _ (by omega)
    · obtain ⟨h1, h2, h3, h4, -⟩ := io_mem (isW N (J + 1))
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4

lemma card_inputs (N m j : ℕ) : (Finset.univ.image fun i : Fin 4 => hPlace N m j (hIn i)).card = 4 := by
  rw [Finset.card_image_of_injective _ fun i i' h => ?_, Finset.card_univ, Fintype.card_fin]
  simp only [hPlace, hMerge_hIn] at h
  have h' := hQubit_injective N m j h
  revert h'
  fin_cases i <;> fin_cases i' <;> decide

lemma card_step (N : ℕ) (hN : 2 ≤ N) (m J : ℕ) (hJ : J + 1 ≤ N - 1) :
    (gAccC N m (J + 1)).card + 4 = (gAccC N m J).card + (hPanelAt N m (J + 1)).verts.card := by
  rw [gAccC_succ, ← Finset.card_union_add_card_inter, inter_eq N hN m J hJ, card_inputs]

lemma card_panelAt_eq (N m j : ℕ) :
    (hPanelAt N m j).verts.card = 162 + (if j = N - 1 then 14 else 0) := by
  rw [card_hPanelAt, card_hPanel]
  by_cases h : j = N - 1
  · rw [show isW N j = true by simpa [isW] using h, ite_eq_left rfl, ite_eq_left h]
  · rw [show isW N j = false by simpa [isW] using h, ite_eq_right Bool.false_ne_true, ite_eq_right h]

lemma card_inner (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (h0 : (gAccC N m 0).card = 2 * N + m * (158 * N - 144)) :
    ∀ J, J ≤ N - 1 → (gAccC N m J).card =
      2 * N + m * (158 * N - 144) + 158 * J + (if J = N - 1 then 14 else 0) := by
  intro J
  induction J with
  | zero =>
    intro _
    rw [h0, ite_eq_right (show ¬ 0 = N - 1 by omega)]
    simp
  | succ J ih =>
    intro hJ
    have h1 := card_step N hN m J hJ
    have h2 := card_panelAt_eq N m (J + 1)
    have h3 := ih (by omega)
    rw [ite_eq_right (show ¬ J = N - 1 by omega)] at h3
    split_ifs at h2 ⊢ <;> omega

lemma card_zero (N : ℕ) (hN : 2 ≤ N) (m : ℕ) : (gAccC N m 0).card = 2 * N + m * (158 * N - 144) := by
  induction m with
  | zero =>
    rw [gAccC, gPref_zero, Finset.biUnion_empty, Finset.union_empty, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
    ring
  | succ m ih =>
    have h := card_inner N hN m ih (N - 1) le_rfl
    rw [gAccC, ← gPref_next, ← gAccC, h, ite_eq_left rfl, add_mul, one_mul]
    have : 158 * (N - 1) + 14 = 158 * N - 144 := by omega
    omega

/-- The boxes with symbols among the qubits after the panels `gPref N m J`. -/
def adC (N m J : ℕ) : Finset HQ :=
  (gAccC N m J).filter fun a => hChainAdaptive N a

lemma card_adapt_step (N : ℕ) (hN : 2 ≤ N) (m J : ℕ) (hJ : J + 1 ≤ N - 1) :
    (adC N m (J + 1)).card = (adC N m J).card + (hSymbols (isW N (J + 1))).card := by
  rw [adC, gAccC_succ, Finset.filter_union, Finset.card_union_of_disjoint, ← adC, verts_adapt,
    Finset.card_image_of_injective _ (hQubit_injective N m (J + 1))]
  rw [Finset.disjoint_left]
  intro a ha hb
  have hab : a ∈ gAccC N m J ∩ (hPanelAt N m (J + 1)).verts :=
    Finset.mem_inter.2 ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 hb).1⟩
  rw [inter_eq N hN m J hJ] at hab
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hab
  have hA := (Finset.mem_filter.1 ha).2
  change hChainAdaptive N (hQubit N m (J + 1) (hMerge (hIn i))) at hA
  rw [hMerge_hIn, adaptive_qubit] at hA
  exact hIn_not_sym _ i hA

lemma card_symbols_eq (N j : ℕ) : (hSymbols (isW N j)).card = 34 + (if j = N - 1 then 2 else 0) := by
  rw [card_hSymbols]
  by_cases h : j = N - 1
  · rw [show isW N j = true by simpa [isW] using h, ite_eq_left rfl, ite_eq_left h]
  · rw [show isW N j = false by simpa [isW] using h, ite_eq_right Bool.false_ne_true, ite_eq_right h]

lemma card_adapt_inner (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (h0 : (adC N m 0).card = m * (34 * N - 32)) :
    ∀ J, J ≤ N - 1 → (adC N m J).card = m * (34 * N - 32) + 34 * J + (if J = N - 1 then 2 else 0) := by
  intro J
  induction J with
  | zero =>
    intro _
    rw [h0, ite_eq_right (show ¬ 0 = N - 1 by omega)]
    simp
  | succ J ih =>
    intro hJ
    have h1 := card_adapt_step N hN m J hJ
    have h2 := card_symbols_eq N (J + 1)
    have h3 := ih (by omega)
    rw [ite_eq_right (show ¬ J = N - 1 by omega)] at h3
    split_ifs at h2 ⊢ <;> omega

lemma hInAt_not_adaptive (N m k : ℕ) : ¬ hChainAdaptive N (hInAt N m k) := by
  unfold hInAt
  split_ifs
  · exact fun h => hIn_not_sym _ 0 ((adaptive_qubit N m 1 _).1 (by rwa [hPlace, hMerge_fix.1] at h))
  · exact fun h => hIn_not_sym _ 1 ((adaptive_qubit N m 1 _).1 (by rwa [hPlace, hMerge_fix.2.1] at h))
  · exact fun h => hIn_not_sym _ 2 ((adaptive_qubit N m _ _).1 (by rwa [hPlace, hMerge_fix.2.2.1] at h))
  · exact fun h => hIn_not_sym _ 3 ((adaptive_qubit N m _ _).1 (by rwa [hPlace, hMerge_fix.2.2.2.1] at h))

lemma hOutAt_not_adaptive (N m k : ℕ) : ¬ hChainAdaptive N (hOutAt N m k) := by
  obtain ⟨-, -, -, -, m473, m471, m477, m475, -⟩ := hMerge_fix
  unfold hOutAt hPlace
  split_ifs
  · rw [m473, adaptive_qubit]; exact (shared_not_sym _).2.2.2.2.2.2.1
  · rw [m471, adaptive_qubit]; exact (shared_not_sym _).2.2.2.2.2.2.2.1
  · rw [m477, adaptive_qubit]; exact (shared_not_sym _).2.2.2.2.2.2.2.2.1
  · rw [m475, adaptive_qubit]; exact (shared_not_sym _).2.2.2.2.2.2.2.2.2

lemma card_adapt_zero (N : ℕ) (hN : 2 ≤ N) (m : ℕ) : (adC N m 0).card = m * (34 * N - 32) := by
  induction m with
  | zero =>
    rw [zero_mul, Finset.card_eq_zero, adC, gAccC, gPref_zero, Finset.biUnion_empty, Finset.union_empty]
    refine Finset.filter_eq_empty_iff.2 fun a ha => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 ha
    exact hInAt_not_adaptive N 0 k
  | succ m ih =>
    have h := card_adapt_inner N hN m ih (N - 1) le_rfl
    rw [adC, gAccC, ← gPref_next, ← gAccC, ← adC, h, ite_eq_left rfl, add_mul, one_mul]
    have : 34 * (N - 1) + 2 = 34 * N - 32 := by omega
    omega

/-! ## The step inputs and the outputs -/

lemma hInAt_inj (N : ℕ) (hN : 2 ≤ N) {m m' k k' : ℕ} (hk : k < 2 * N) (hk' : k' < 2 * N)
    (h : hInAt N m k = hInAt N m' k') : m = m' ∧ k = k' := by
  rcases m with _ | m <;> rcases m' with _ | m'
  · exact ⟨rfl, hInAt_zero_injective N h⟩
  · rw [hInAt_succ N m' k' hN hk', hInAt_zero, hOutAt_eq] at h
    split_ifs at h <;> simp [Prod.ext_iff, sq_eq_sq] at h
  · rw [hInAt_succ N m k hN hk, hInAt_zero, hOutAt_eq] at h
    split_ifs at h <;> simp [Prod.ext_iff, sq_eq_sq] at h
  · rw [hInAt_succ N m k hN hk, hInAt_succ N m' k' hN hk'] at h
    have h1 : m = m' := by
      have := congrArg Prod.fst h
      rw [hOutAt_eq, hOutAt_eq] at this
      split_ifs at this <;> simpa using this
    subst h1
    exact ⟨rfl, hOutAt_inj N m hk hk' h⟩

lemma card_hChainInputs (N : ℕ) (hN : 2 ≤ N) (M : ℕ) : (hChainInputs N M).card = 2 * N * M := by
  rw [hChainInputs, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun m _ => Finset.card_image_of_injOn fun k hk k' hk' h =>
      (hInAt_inj N hN (Finset.mem_range.1 hk) (Finset.mem_range.1 hk') h).2]
    simp [mul_comm]
  · intro m _ m' _ hmm'
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨k', hk', h⟩ := Finset.mem_image.1 hb
    exact hmm' (hInAt_inj N hN (Finset.mem_range.1 hk') (Finset.mem_range.1 hk) h).1.symm

/-- The outputs of the `M`-step pattern. -/
def hOutSet (N M : ℕ) : Finset HQ :=
  (Finset.range (2 * N)).image (hOutAt N (M - 1))

lemma card_hOutSet (N M : ℕ) : (hOutSet N M).card = 2 * N := by
  rw [hOutSet, Finset.card_image_of_injOn fun k hk k' hk' h =>
    hOutAt_inj N (M - 1) (Finset.mem_range.1 hk) (Finset.mem_range.1 hk') h, Finset.card_range]

lemma mem_CO_iff (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) (b : hVerts N M) :
    b ∈ (hGateN N M hN hM).CO ↔ (b : HQ) ∈ hOutSet N M := by
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, hOutSet, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.2, rfl⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, Subtype.ext h⟩

/-- **The measured qubits**, filtered by `P`, counted as qubits of the glued graph. -/
lemma card_meas_filter (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) (Q : hVerts N M → Prop) [DecidablePred Q]
    (P : HQ → Prop) [DecidablePred P] (hQ : ∀ b, Q b ↔ P b) :
    (((hGateN N M hN hM).CI ∪ (hGateN N M hN hM).CM).filter Q).card =
      ((hVerts N M \ hOutSet N M).filter P).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_sdiff, Function.Embedding.coe_subtype,
    mem_meas_iff, mem_CO_iff N M hN hM, hQ]
  constructor
  · rintro ⟨b, ⟨hb, hP⟩, rfl⟩
    exact ⟨⟨b.2, hb⟩, hP⟩
  · rintro ⟨⟨ha, hb⟩, hP⟩
    exact ⟨⟨a, ha⟩, ⟨hb, hP⟩, rfl⟩

lemma card_filter_not_mem' (s t : Finset HQ) (h : t ⊆ s) :
    (s.filter fun a => ¬ a ∈ t).card = s.card - t.card := by
  rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset h]

/-! ## The claim -/

lemma gAccC_last (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) : gAccC N (M - 1) (N - 1) = hVerts N M := by
  rw [gAccC, gPref_last N M hM]
  refine Finset.union_eq_right.2 fun a ha => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 ha
  exact hInAt_mem hN (by omega) k

/-- **The claim `Counts`**: `(158N − 144)M + 2N` qubits, `(158N − 144)M` measured, `(156N − 144)M` measurements on
the square-lattice cluster, `(34N − 32)M` on the compactified one. -/
theorem counts : Counts := by
  intro N M hN hM
  have hout : hOutSet N M ⊆ hVerts N M := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    exact hOutAt_mem hN (by omega) ⟨k, Finset.mem_range.1 hk⟩
  have hinp : hChainInputs N M ⊆ hVerts N M := by
    intro a ha
    obtain ⟨m, hm, ha⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    exact hInAt_mem hN (Finset.mem_range.1 hm) ⟨k, Finset.mem_range.1 hk⟩
  have hdis : Disjoint (hChainInputs N M) (hOutSet N M) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨m, hm, ha⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨k', hk', h⟩ := Finset.mem_image.1 hb
    have hk1 := Finset.mem_range.1 hk
    have hk1' := Finset.mem_range.1 hk'
    have hm1 := Finset.mem_range.1 hm
    rw [← hInAt_succ N (M - 1) k' hN hk1', Nat.sub_add_cancel hM] at h
    have := (hInAt_inj N hN hk1' hk1 h).1
    omega
  have hcard : (hVerts N M).card = 2 * N + M * (158 * N - 144) := by
    have h := card_inner N hN (M - 1) (card_zero N hN (M - 1)) (N - 1) le_rfl
    rw [gAccC_last N M hN hM, ite_eq_left rfl] at h
    rw [h]
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Nat.add_sub_cancel, add_mul, one_mul]
    have : 158 * (N - 1) + 14 = 158 * N - 144 := by omega
    omega
  have hsd : (hVerts N M \ hOutSet N M).card = M * (158 * N - 144) := by
    rw [Finset.card_sdiff_of_subset hout, hcard, card_hOutSet]
    omega
  refine ⟨by rw [hcard]; ring, ?_, ?_, ?_⟩
  · -- the measured qubits
    have h := card_meas_filter N M hN hM (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial),
      hsd] at h
    rw [h, mul_comm]
  · -- the SLCS count
    have hsub : hChainInputs N M ⊆ hVerts N M \ hOutSet N M := fun a ha =>
      Finset.mem_sdiff.2 ⟨hinp ha, Finset.disjoint_left.1 hdis ha⟩
    rw [slcsCount, card_meas_filter N M hN hM _ (fun a => ¬ a ∈ hChainInputs N M) (fun _ => Iff.rfl),
      card_filter_not_mem' _ _ hsub, hsd, card_hChainInputs N hN]
    have h158 : 158 * N - 144 = (156 * N - 144) + 2 * N := by omega
    rw [h158, Nat.mul_add, mul_comm (2 * N) M, mul_comm (156 * N - 144) M]
    omega
  · -- the CCS count
    rw [ccsCount, card_meas_filter N M hN hM _ (fun a => hChainAdaptive N a) (fun _ => Iff.rfl)]
    have he : (hVerts N M \ hOutSet N M).filter (fun a => hChainAdaptive N a) = adC N (M - 1) (N - 1) := by
      rw [adC, gAccC_last N M hN hM]
      ext a
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨ha, -⟩, hA⟩
        exact ⟨ha, hA⟩
      · rintro ⟨ha, hA⟩
        refine ⟨⟨ha, fun hb => ?_⟩, hA⟩
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hb
        exact hOutAt_not_adaptive N (M - 1) k hA
    rw [he, card_adapt_inner N hN (M - 1) (card_adapt_zero N hN (M - 1)) (N - 1) le_rfl, ite_eq_left rfl]
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Nat.add_sub_cancel, mul_comm (34 * N - 32), add_mul, one_mul]
    have : 34 * (N - 1) + 2 = 34 * N - 32 := by omega
    omega

end

end QCertBench.HUBBARDGEN
