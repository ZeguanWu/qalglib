import QCertBench.KITAEVGEN.PanelK

/-!
# KITAEVGEN: panels placed in the glued graph

* `kPlace_injOn`: `kPlace N m j` is injective on the sites of panel `j`;
* `chainDir_place`: the direction of the qubit `kPlace N m j p` is panel `(m, j)`'s direction at `p`
  (a shared qubit is measured along `x̂` from both panels);
* `kPlace_le`: a qubit placed by panel `(m, j)` is named after a panel no later than `(m, j)`;
* `placed_panel`: panel `(m, j)` with its outcomes and the byproduct of the first `m` steps, placed in
  the glued graph (item KITAEVCHAIN's `Transport`, through `map_spec`).
-/

namespace QCertBench.KITAEVGEN

open Matrix QCertBench.CIRCUIT QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.ZZPATTERN
  QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN

noncomputable section

/-- Reading the site of panel `(m, j)` back from its qubit. -/
def kDecode (m j : ℕ) (a : KQ) : Site 2 :=
  if a.1 = m ∧ a.2.1 = j then a.2.2
  else if a.1 = m then sq 5 1
  else if a.2.1 = j ∧ a.2.2 = sq 13 3 then sq 1 1 else sq 1 3

lemma kDecode_kPlace (N m j : ℕ) (p : Site 2) : kDecode m j (kPlace N m j p) = p := by
  have h133 : sq 13 1 ≠ sq 13 3 := by decide
  unfold kPlace
  by_cases h1 : 2 ≤ j ∧ p = sq 5 1
  · rw [ite_eq_left h1, h1.2]
    have : j - 1 ≠ j := by omega
    simp [kDecode, this]
  · rw [ite_eq_right h1]
    by_cases h2 : 1 ≤ m ∧ j = 1 ∧ p = sq 1 1
    · obtain ⟨hm, rfl, rfl⟩ := h2
      rw [ite_eq_left ⟨hm, rfl, rfl⟩]
      have : m - 1 ≠ m := by omega
      simp [kDecode, this]
    · rw [ite_eq_right h2]
      by_cases h3 : 1 ≤ m ∧ p = sq 1 3
      · obtain ⟨hm, rfl⟩ := h3
        rw [ite_eq_left ⟨hm, rfl⟩]
        have : m - 1 ≠ m := by omega
        split_ifs
        · simp [kDecode, this]
        · simp [kDecode, this, h133]
      · rw [ite_eq_right h3]
        simp [kDecode]

lemma kPlace_injective (N m j : ℕ) : Function.Injective (kPlace N m j) :=
  Function.LeftInverse.injective (kDecode_kPlace N m j)

lemma kPlace_injOn (N m j : ℕ) : Set.InjOn (kPlace N m j) (panelSites N j) :=
  (kPlace_injective N m j).injOn

/-- The qubit `kPlace N m j p` is named after panel `(m, j)` or an earlier one. -/
lemma kPlace_le (N m j : ℕ) (p : Site 2) :
    (kPlace N m j p).1 < m ∨ ((kPlace N m j p).1 = m ∧ (kPlace N m j p).2.1 ≤ j) := by
  unfold kPlace
  by_cases h1 : 2 ≤ j ∧ p = sq 5 1
  · rw [ite_eq_left h1]
    dsimp only
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : 1 ≤ m ∧ j = 1 ∧ p = sq 1 1
    · rw [ite_eq_left h2]
      obtain ⟨hm, hj, -⟩ := h2
      dsimp only
      omega
    · rw [ite_eq_right h2]
      by_cases h3 : 1 ≤ m ∧ p = sq 1 3
      · rw [ite_eq_left h3]
        obtain ⟨hm, -⟩ := h3
        split_ifs <;> dsimp only <;> omega
      · rw [ite_eq_right h3]
        dsimp only
        omega

/-- A site that is not an input of panel `j` is the qubit `(m, j, p)`. -/
lemma kPlace_own' (N m j : ℕ) (p : Site 2) (hp : p ∈ panelSites N j) (h0 : p ≠ pIn j 0) (h1 : p ≠ sq 1 3) :
    kPlace N m j p = (m, j, p) := by
  have h11 : p ≠ sq 1 1 := by
    rintro rfl
    by_cases hj : j = 1
    · exact h0 (by simp [pIn, hj])
    · have hc : sq 1 1 ∉ coreSites ∪ tailSites := by decide
      apply hc
      rw [panelSites, ite_eq_right hj, Finset.union_empty] at hp
      by_cases ht : j = N - 1
      · rwa [ite_eq_left ht] at hp
      · rw [ite_eq_right ht, Finset.union_empty] at hp
        exact Finset.mem_union_left _ hp
  have h51 : 2 ≤ j → p ≠ sq 5 1 := fun hj h => h0 (by rw [h]; simp [pIn, show j ≠ 1 by omega])
  unfold kPlace
  rw [ite_eq_right (fun h => h51 h.1 h.2), ite_eq_right (fun h => h11 h.2.2), ite_eq_right (fun h => h1 h.2)]

/-- The sites shared with an earlier panel are measured along `x̂`. -/
lemma shared_x : sq 9 1 ∉ coreSymbols ∪ headSymbols ∪ tailSymbols ∧
    sq 13 3 ∉ coreSymbols ∪ headSymbols ∪ tailSymbols ∧ sq 13 1 ∉ coreSymbols ∪ headSymbols ∪ tailSymbols ∧
    sq 5 1 ∉ coreSymbols ∪ headSymbols ∪ tailSymbols ∧ sq 1 1 ∉ coreSymbols ∪ headSymbols ∪ tailSymbols ∧
    sq 1 3 ∉ coreSymbols ∪ headSymbols ∪ tailSymbols := by
  decide

/-- **The direction of a placed site** is that of panel `(m, j)` at the site. -/
lemma chainDir_place (N m j : ℕ) (φ g : ℝ) (s : KQ → Fin 2) (p : Site 2) :
    chainDir N φ g s (kPlace N m j p) =
      gDir N φ g j (kExpsN N s m) (kOutcomes N m s j) (kOutcomes N m s (j - 1)) p := by
  obtain ⟨h91, h133, h131, h51, h11, h13⟩ := shared_x
  unfold kPlace
  split_ifs with ha hb hc hd
  · rw [ha.2, chainDir, gDir_x _ _ _ _ _ _ _ (not_sym _ _ h91), gDir_x _ _ _ _ _ _ _ (not_sym _ _ h51)]
  · rw [hb.2.2, chainDir, gDir_x _ _ _ _ _ _ _ (not_sym _ _ h133), gDir_x _ _ _ _ _ _ _ (not_sym _ _ h11)]
  · rw [hc.2, chainDir, gDir_x _ _ _ _ _ _ _ (not_sym _ _ h133), gDir_x _ _ _ _ _ _ _ (not_sym _ _ h13)]
  · rw [hc.2, chainDir, gDir_x _ _ _ _ _ _ _ (not_sym _ _ h131), gDir_x _ _ _ _ _ _ _ (not_sym _ _ h13)]
  · rfl

/-- `s(f x, f y)` is an edge of the placed panel exactly when `s(x, y)` is a lattice edge of it. -/
lemma mem_image_edges {N m j : ℕ} {x y : Site 2} (hx : x ∈ panelSites N j) (hy : y ∈ panelSites N j)
    (h : s(kPlace N m j x, kPlace N m j y) ∈ (latEdges (panelSites N j)).image (Sym2.map (kPlace N m j))) :
    s(x, y) ∈ latEdges (panelSites N j) := by
  obtain ⟨e, he, hfe⟩ := Finset.mem_image.1 h
  have hin := Finset.mem_sym2_iff.1 (latEdges_sub _ he)
  induction e using Sym2.ind with
  | h c d =>
    have hc := hin c (Sym2.mem_mk_left c d)
    have hd := hin d (Sym2.mem_mk_right c d)
    rw [Sym2.map_mk, Sym2.eq_iff] at hfe
    rcases hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [← kPlace_injOn N m j hc hx h1, ← kPlace_injOn N m j hd hy h2]
    · rw [← kPlace_injOn N m j hc hy h1, ← kPlace_injOn N m j hd hx h2]
      rwa [Sym2.eq_swap]

lemma latEdges_adj {C : Finset (Site 2)} {x y : Site 2} (h : s(x, y) ∈ latEdges C) :
    y - x ∈ gamma 2 ∨ x - y ∈ gamma 2 := by
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 h
  have hg := (Finset.mem_filter.1 hp).2
  rcases Sym2.eq_iff.1 hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
    exact Or.inl hg
  · rw [← h1, ← h2]
    exact Or.inr hg

lemma pIn_mem (N j : ℕ) (i : Fin 2) : pIn j i ∈ panelSites N j := by
  fin_cases i
  · by_cases hj : j = 1
    · simp [pIn, panelSites, hj, headSites]
    · simp [pIn, panelSites, hj, coreSites]
  · simp [pIn, panelSites, coreSites]

lemma pOut_mem (N j : ℕ) (i : Fin 2) : pOut N j i ∈ panelSites N j := by
  fin_cases i
  · simp [pOut, panelSites, coreSites]
  · by_cases hj : j = N - 1
    · simp [pOut, panelSites, hj, tailSites]
    · simp [pOut, panelSites, hj, coreSites]

lemma pIn_not_adj (j : ℕ) : ∀ i i' : Fin 2, ¬ (pIn j i' - pIn j i ∈ gamma 2 ∨ pIn j i - pIn j i' ∈ gamma 2) := by
  by_cases hj : j = 1 <;> simp only [pIn, hj, ite_true, ite_false] <;> decide

/-- **No edge of a placed panel joins two of its inputs.** -/
lemma placed_noEdge (N m j : ℕ) (i i' : Fin 2) :
    s(kPlace N m j (pIn j i), kPlace N m j (pIn j i')) ∉
      (latEdges (panelSites N j)).image (Sym2.map (kPlace N m j)) := fun h =>
  pIn_not_adj j i i' (latEdges_adj (mem_image_edges (pIn_mem N j i) (pIn_mem N j i') h))

/-- **Panel `(m, j)` placed in the glued graph**, measured at `chainDir` on the branch `s`: it realizes
`P_out G2 P_in†` on its two wires, with the byproduct of the first `m` steps arriving. -/
theorem placed_panel (N m j : ℕ) (hj : 1 ≤ j) (φ g : ℝ) (s : KQ → Fin 2) :
    ∃ P : OPat KQ 2, OSpec P (kPanel N m j).verts (kPanel N m j).edges
        (fun i => kPlace N m j (pIn j i)) (fun i => kPlace N m j (pOut N j i)) ∧
      P.Realizes (chainDir N φ g s) s
        (poutF N j (kExpsN N s m) (kOutcomes N m s j) (kOutcomes N m s (j - 1)) * G2 N j φ g *
          (pinF N j (kExpsN N s m) (kOutcomes N m s (j - 1)))ᴴ) := by
  obtain ⟨P, hP, hR⟩ := panel_realizes N j hj φ g (kExpsN N s m) (kOutcomes N m s j)
    (kOutcomes N m s (j - 1))
  exact map_spec hP (kPlace N m j) (kPlace_injOn N m j) (fun a _ => chainDir_place N m j φ g s a)
    (fun _ _ => rfl) hR

end

end QCertBench.KITAEVGEN
