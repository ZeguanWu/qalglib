import QCertBench.HUBBARDGEN.Gates
import QCertBench.HUBBARDMBQC.Statement

/-!
# HUBBARDGEN: panels placed in the glued graph

* `hQubit_injective`: `hQubit N m j` has a left inverse (`hDecode`), so it is injective (KITAEVCHAIN's
  review note N2: the placement's injectivity);
* `hQubit_le`: a qubit of panel `(m, j)` is named after panel `(m, j)` or an earlier one;
* `chainDir_place`: the direction of the qubit `hQubit N m j q` is panel `(m, j)`'s at `q` (a shared qubit
  is measured along `x̂` from both panels);
* `placed_noEdge`: no edge of a placed panel joins two of its inputs;
* `placed_panel`: panel `(m, j)` with its outcomes and its entering byproduct, placed in the glued graph
  (KITAEVCHAIN's `Transport`, through KITAEVGEN's `map_spec`), from the claims `PanelV` and `PanelW`.
-/

namespace QCertBench.HUBBARDGEN

open Matrix QCertBench.CIRCUIT QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.ZZPATTERN
  QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN QCertBench.HUBBARDMBQC
open QCertBench.KITAEVGEN (sq_eq_sq)

noncomputable section

/-! ## The naming is injective -/

/-- Reading the qubit `q` of panel `(m, j)` back from its name. -/
def hDecode (m j : ℕ) (a : HQ) : Site 2 :=
  if a.1 = m ∧ a.2.1 = j then a.2.2
  else if a.2.2 = sq 39 5 then sq 1 1
  else if a.2.2 = sq 43 7 then sq 5 3
  else if a.2.2 = sq 47 3 then (if a.2.1 = j then sq 1 1 else sq 1 5)
  else if a.2.2 = sq 47 1 then (if a.2.1 = j then sq 5 3 else sq 21 7)
  else if a.2.2 = sq 47 7 then sq 1 5
  else sq 21 7

lemma hDecode_hQubit (N m j : ℕ) (q : Site 2) : hDecode m j (hQubit N m j q) = q := by
  unfold hQubit
  by_cases h1 : 2 ≤ j ∧ q = sq 1 1
  · have hj := h1.1
    rw [ite_eq_left h1, h1.2]
    simp [hDecode, show j - 1 ≠ j by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : 2 ≤ j ∧ q = sq 5 3
    · have hj := h2.1
      rw [ite_eq_left h2, h2.2]
      simp [hDecode, show j - 1 ≠ j by omega, sq_eq_sq]
    · rw [ite_eq_right h2]
      by_cases h3 : 1 ≤ m ∧ j = 1 ∧ q = sq 1 1
      · obtain ⟨hm, rfl, rfl⟩ := h3
        rw [ite_eq_left ⟨hm, rfl, rfl⟩]
        simp [hDecode, show m - 1 ≠ m by omega, sq_eq_sq]
      · rw [ite_eq_right h3]
        by_cases h4 : 1 ≤ m ∧ j = 1 ∧ q = sq 5 3
        · obtain ⟨hm, rfl, rfl⟩ := h4
          rw [ite_eq_left ⟨hm, rfl, rfl⟩]
          simp [hDecode, show m - 1 ≠ m by omega, sq_eq_sq]
        · rw [ite_eq_right h4]
          by_cases h5 : 1 ≤ m ∧ q = sq 1 5
          · obtain ⟨hm, rfl⟩ := h5
            rw [ite_eq_left ⟨hm, rfl⟩]
            split_ifs <;> simp [hDecode, show m - 1 ≠ m by omega, sq_eq_sq]
          · rw [ite_eq_right h5]
            by_cases h6 : 1 ≤ m ∧ q = sq 21 7
            · obtain ⟨hm, rfl⟩ := h6
              rw [ite_eq_left ⟨hm, rfl⟩]
              split_ifs <;> simp [hDecode, show m - 1 ≠ m by omega, sq_eq_sq]
            · rw [ite_eq_right h6]
              simp [hDecode]

/-- **`hQubit N m j` is injective** (KITAEVCHAIN's review note N2). -/
lemma hQubit_injective (N m j : ℕ) : Function.Injective (hQubit N m j) :=
  Function.LeftInverse.injective (hDecode_hQubit N m j)

/-- A qubit of panel `(m, j)` is named after panel `(m, j)` or an earlier one. -/
lemma hQubit_le (N m j : ℕ) (q : Site 2) :
    (hQubit N m j q).1 < m ∨ ((hQubit N m j q).1 = m ∧ (hQubit N m j q).2.1 ≤ j) := by
  unfold hQubit
  by_cases h1 : 2 ≤ j ∧ q = sq 1 1
  · rw [ite_eq_left h1]
    exact Or.inr ⟨rfl, by dsimp only; have := h1.1; omega⟩
  · rw [ite_eq_right h1]
    by_cases h2 : 2 ≤ j ∧ q = sq 5 3
    · rw [ite_eq_left h2]
      exact Or.inr ⟨rfl, by dsimp only; have := h2.1; omega⟩
    · rw [ite_eq_right h2]
      by_cases h3 : 1 ≤ m ∧ j = 1 ∧ q = sq 1 1
      · rw [ite_eq_left h3]
        exact Or.inl (by dsimp only; have := h3.1; omega)
      · rw [ite_eq_right h3]
        by_cases h4 : 1 ≤ m ∧ j = 1 ∧ q = sq 5 3
        · rw [ite_eq_left h4]
          exact Or.inl (by dsimp only; have := h4.1; omega)
        · rw [ite_eq_right h4]
          by_cases h5 : 1 ≤ m ∧ q = sq 1 5
          · rw [ite_eq_left h5]
            have := h5.1
            split_ifs <;> exact Or.inl (by dsimp only; omega)
          · rw [ite_eq_right h5]
            by_cases h6 : 1 ≤ m ∧ q = sq 21 7
            · rw [ite_eq_left h6]
              have := h6.1
              split_ifs <;> exact Or.inl (by dsimp only; omega)
            · rw [ite_eq_right h6]
              exact Or.inr ⟨rfl, le_rfl⟩

/-- The inputs of a panel, as qubits (`hMerge` fixes them). -/
lemma hMerge_hIn (i : Fin 4) : hMerge (hIn i) = hIn i := by
  fin_cases i <;> decide

lemma hMerge_hOut (last : Bool) (i : Fin 4) : hMerge (hOut last i) = hOut last i := by
  cases last <;> fin_cases i <;> decide

/-- A site whose qubit is an input is that input. -/
lemma hMerge_eq_hIn {c : Site 2} {i : Fin 4} (h : hMerge c = hIn i) : c = hIn i := by
  unfold hMerge at h
  split_ifs at h with h1 h2 h3
  · exact absurd h (by fin_cases i <;> decide)
  · exact absurd h (by fin_cases i <;> decide)
  · exact absurd h (by fin_cases i <;> decide)
  · exact h

/-- The sites of a panel that are not inputs are named after the panel. -/
lemma hQubit_own' (N m j : ℕ) (q : Site 2) (hq : ∀ i, q ≠ hIn i) : hQubit N m j q = (m, j, q) :=
  hQubit_own N m j q (hq 0) (hq 1) (hq 2) (hq 3)

/-! ## Directions -/

lemma hDir_x {last : Bool} {φ g : ℝ} {f : KITAEVGEN.ExpsN} {t : Site 2 → Fin 2} {p : Site 2}
    (hp : p ∉ hSymbols last) : hDir last φ g f t p = xDir := by
  rw [hDir, ite_eq_right hp]

/-- The inputs, outputs and the panel's own sites at the shared qubits are not boxes with symbols. -/
lemma shared_not_sym (last : Bool) :
    sq 1 1 ∉ hSymbols last ∧ sq 5 3 ∉ hSymbols last ∧ sq 1 5 ∉ hSymbols last ∧ sq 21 7 ∉ hSymbols last ∧
    sq 39 5 ∉ hSymbols last ∧ sq 43 7 ∉ hSymbols last ∧ sq 47 3 ∉ hSymbols last ∧
    sq 47 1 ∉ hSymbols last ∧ sq 47 7 ∉ hSymbols last ∧ sq 47 5 ∉ hSymbols last := by
  cases last <;> decide

/-- **The direction of a placed qubit** is that of panel `(m, j)` at the qubit. -/
lemma chainDir_place (N m j : ℕ) (φ g : ℝ) (s : HQ → Fin 2) (q : Site 2) :
    hChainDir N φ g s (hQubit N m j q) =
      hDir (isW N j) φ g (hEnter N (hExps N s m) (hOutcomes N m s) j) (hOutcomes N m s j) q := by
  have hx : ∀ (a : HQ), (∀ l, a.2.2 ∉ hSymbols l) → (∀ l, q ∉ hSymbols l) →
      hChainDir N φ g s a =
        hDir (isW N j) φ g (hEnter N (hExps N s m) (hOutcomes N m s) j) (hOutcomes N m s j) q :=
    fun a ha hq => by rw [hChainDir, hDir_x (ha _), hDir_x (hq _)]
  have S := fun last => shared_not_sym last
  unfold hQubit
  by_cases h1 : 2 ≤ j ∧ q = sq 1 1
  · rw [ite_eq_left h1]
    exact hx _ (fun l => (S l).2.2.2.2.1) (fun l => by rw [h1.2]; exact (S l).1)
  · rw [ite_eq_right h1]
    by_cases h2 : 2 ≤ j ∧ q = sq 5 3
    · rw [ite_eq_left h2]
      exact hx _ (fun l => (S l).2.2.2.2.2.1) (fun l => by rw [h2.2]; exact (S l).2.1)
    · rw [ite_eq_right h2]
      by_cases h3 : 1 ≤ m ∧ j = 1 ∧ q = sq 1 1
      · rw [ite_eq_left h3]
        exact hx _ (fun l => (S l).2.2.2.2.2.2.1) (fun l => by rw [h3.2.2]; exact (S l).1)
      · rw [ite_eq_right h3]
        by_cases h4 : 1 ≤ m ∧ j = 1 ∧ q = sq 5 3
        · rw [ite_eq_left h4]
          exact hx _ (fun l => (S l).2.2.2.2.2.2.2.1) (fun l => by rw [h4.2.2]; exact (S l).2.1)
        · rw [ite_eq_right h4]
          by_cases h5 : 1 ≤ m ∧ q = sq 1 5
          · rw [ite_eq_left h5]
            split_ifs
            · exact hx _ (fun l => (S l).2.2.2.2.2.2.1) (fun l => by rw [h5.2]; exact (S l).2.2.1)
            · exact hx _ (fun l => (S l).2.2.2.2.2.2.2.2.1) (fun l => by rw [h5.2]; exact (S l).2.2.1)
          · rw [ite_eq_right h5]
            by_cases h6 : 1 ≤ m ∧ q = sq 21 7
            · rw [ite_eq_left h6]
              split_ifs
              · exact hx _ (fun l => (S l).2.2.2.2.2.2.2.1) (fun l => by rw [h6.2]; exact (S l).2.2.2.1)
              · exact hx _ (fun l => (S l).2.2.2.2.2.2.2.2.2) (fun l => by rw [h6.2]; exact (S l).2.2.2.1)
            · rw [ite_eq_right h6]
              rfl

/-! ## Edges -/

lemma hPlace_eq (N m j : ℕ) : hPlace N m j = hQubit N m j ∘ hMerge :=
  rfl

/-- The qubits of a placed panel are the images of the panel's qubits. -/
lemma hPanelAt_verts (N m j : ℕ) :
    (hPanelAt N m j).verts = (hPanel (isW N j)).verts.image (hQubit N m j) := by
  simp only [Panel.verts, hPanelAt, hPanel, Finset.image_image, hPlace_eq]

/-- The edges of a placed panel are the images of the panel's edges. -/
lemma hPanelAt_edges (N m j : ℕ) :
    (hPanelAt N m j).edges = (hPanel (isW N j)).edges.image (Sym2.map (hQubit N m j)) := by
  simp only [Panel.edges, hPanelAt, hPanel, Finset.image_image]
  congr 1
  funext e
  simp only [Function.comp_apply, Sym2.map_map, hPlace_eq]

lemma hIn_not_adj : ∀ i i' : Fin 4, ¬ (hIn i' - hIn i ∈ gamma 2 ∨ hIn i - hIn i' ∈ gamma 2) := by
  decide

/-- **No edge of a placed panel joins two of its inputs.** -/
lemma placed_noEdge (N m j : ℕ) (i i' : Fin 4) :
    s(hPlace N m j (hIn i), hPlace N m j (hIn i')) ∉ (hPanelAt N m j).edges := by
  intro h
  obtain ⟨e, he, hfe⟩ := Finset.mem_image.1 h
  induction e using Sym2.ind with
  | h c d =>
    have hinj := hQubit_injective N m j
    rw [Sym2.map_mk, Sym2.eq_iff] at hfe
    simp only [hPlace] at hfe
    rcases hfe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hMerge_hIn] at h1 h2
      have hc := hMerge_eq_hIn (hinj h1)
      have hd := hMerge_eq_hIn (hinj h2)
      subst hc hd
      exact hIn_not_adj i i' (KITAEVGEN.latEdges_adj he)
    · rw [hMerge_hIn] at h1 h2
      have hc := hMerge_eq_hIn (hinj h1)
      have hd := hMerge_eq_hIn (hinj h2)
      subst hc hd
      exact hIn_not_adj i' i (KITAEVGEN.latEdges_adj he)

/-! ## A panel placed in the glued graph -/

/-- `PanelV` and `PanelW` as one claim, for the panel `last`. -/
lemma panel_any (hV : PanelV) (hW : HUBBARDEND.PanelW) (last : Bool) (φ g : ℝ) (f : KITAEVGEN.ExpsN)
    (s : Site 2 → Fin 2) :
    (panelPat last).Realizes (hDir last φ g f fun p => s (hMerge p)) s
      (KITAEVGEN.uSigmaN 4 (panelOut last f fun p => s (hMerge p)) * gate4 last φ g *
        (KITAEVGEN.uSigmaN 4 f)ᴴ) := by
  cases last
  · exact (hV φ g f s).1
  · exact (hW φ g f s).1

lemma panelPat_spec (last : Bool) :
    KITAEVGEN.OSpec (panelPat last) (hPanel last).verts (hPanel last).edges hIn (hOut last) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Panel `(m, j)` placed in the glued graph**, measured at `hChainDir` on the branch `s`: it realizes
`U_Σ(out) G U_Σ(in)†` on its four wires, with the byproduct entering it (`hEnter`) and leaving it (`hPOut`). -/
theorem placed_panel (hV : PanelV) (hW : HUBBARDEND.PanelW) (N m j : ℕ) (φ g : ℝ) (s : HQ → Fin 2) :
    ∃ P : OPat HQ 4, KITAEVGEN.OSpec P (hPanelAt N m j).verts (hPanelAt N m j).edges
        (fun i => hPlace N m j (hIn i)) (fun i => hPlace N m j (hOut (isW N j) i)) ∧
      P.Realizes (hChainDir N φ g s) s
        (KITAEVGEN.uSigmaN 4 (hPOut N (hExps N s m) (hOutcomes N m s) j) * gate4 (isW N j) φ g *
          (KITAEVGEN.uSigmaN 4 (hEnter N (hExps N s m) (hOutcomes N m s) j))ᴴ) := by
  have hR := panel_any hV hW (isW N j) φ g (hEnter N (hExps N s m) (hOutcomes N m s) j)
    (fun q => s (hQubit N m j q))
  obtain ⟨P, hP, hRP⟩ := KITAEVGEN.map_spec (panelPat_spec (isW N j)) (hQubit N m j)
    (hQubit_injective N m j).injOn (r' := hChainDir N φ g s) (s' := s)
    (fun a _ => chainDir_place N m j φ g s a) (fun _ _ => rfl) hR
  refine ⟨P, ?_, hRP⟩
  obtain ⟨hC, hE, hi, ho⟩ := hP
  refine ⟨by rw [hC, hPanelAt_verts], by rw [hE, hPanelAt_edges], fun i => ?_, fun i => ?_⟩
  · rw [hi]
    show hQubit N m j (hIn i) = hQubit N m j (hMerge (hIn i))
    rw [hMerge_hIn]
  · rw [ho]
    show hQubit N m j (hOut (isW N j) i) = hQubit N m j (hMerge (hOut (isW N j) i))
    rw [hMerge_hOut]

end

end QCertBench.HUBBARDGEN
