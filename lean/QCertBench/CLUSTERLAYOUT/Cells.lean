import QCertBench.CLUSTERLAYOUT.Gad

/-!
# CLUSTERLAYOUT: the atomic gadgets placed in `ℤ²`, and the cells of a layer

* `atomGad`: a gadget realizing one step, carried into `ℤ²` along a lattice isomorphism.
* `hadGad`, `rotGad`, `cnotGad`, `cnotRevGad`: the two-qubit wire (width 1), the rotation 5-chain
  (width 4), and the 15-qubit CNOT (width 6) with its control on the lower row (the cluster reflected
  vertically) or on the upper row (the cluster as printed, its logical wires listed by rows).
* `line n`: `n + 1` two-qubit wires in a row (width `n + 1`, `H^{n+1}`).
* The cells of width 8: `padCell` (`H⁸ = I`), `rotCell` (the rotation then `H⁴`), `cnotCell` and
  `cnotRevCell` (the CNOT then `H²` on both rows).
-/

namespace QCertBench.CLUSTERLAYOUT

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PAULI QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.CLUSTERGATES QCertBench.CLUSTER2DUNIV

noncomputable section

lemma stepsOp_single {n : ℕ} (g : Sym n) (B b : Byp n) :
    stepsOp [(g, B)] b = byp B * symOp (adapt g b) := by
  simp [stepsOp]

/-- Restating the indices of a placed gate simulation. -/
def Gad.recast {k : ℕ} {x₀ x₁ y₀ x₀' x₁' y₀' : ℤ} (G : Gad k x₀ x₁ y₀) (h₀ : x₀ = x₀')
    (h₁ : x₁ = x₁') (hy : y₀ = y₀') : Gad k x₀' x₁' y₀' where
  C := G.C
  g := G.g
  syms := G.syms
  steps := G.steps
  dir := G.dir
  ord := G.ord
  lt := h₀ ▸ h₁ ▸ G.lt
  box := by subst h₀ h₁ hy; exact G.box
  inp_pos := by subst h₀ hy; exact G.inp_pos
  out_pos := by subst h₁ hy; exact G.out_pos
  left := by subst h₀ hy; exact G.left
  right := by subst h₁ hy; exact G.right
  steps_fst := G.steps_fst
  steps_dep := G.steps_dep
  realizes := G.realizes
  ord_nodup := G.ord_nodup
  ord_mem := G.ord_mem
  adaptive := G.adaptive
  dir_xy := G.dir_xy

/-! ## A step carried into `ℤ²` -/

section Atom

variable {d k : ℕ} {C : Finset (Site d)} {C' : Finset (Site 2)} (φ : LatIso C C')
  (g : GateCluster C k) (g₀ : Sym k) (B : (C → Fin 2) → Byp k)
  (r : Byp k → (C → Fin 2) → C → EuclideanSpace ℝ (Fin 3)) (ordH : List C)

/-- **A gadget realizing one step**, carried into `ℤ²` along a lattice isomorphism, with the facts
of the home cluster and the geometry of the image. -/
def atomGad {x₀ x₁ y₀ : ℤ}
    (hreal : ∀ b s, Realizes C g (r b s) s (byp (B s) * symOp (adapt g₀ b)))
    (hnodup : ordH.Nodup) (hmem : ∀ a, a ∈ ordH ↔ a ∉ g.CO)
    (hadapt : ∀ b s s' a, (∀ p, Earlier ordH p a → s p = s' p) → r b s a = r b s' a)
    (hxy : ∀ b s a, a ∉ g.CO → XYUnit (r b s a))
    (hdep : ∀ s s', (∀ p ∈ ordH, s p = s' p) → B s = B s')
    (hlt : x₀ < x₁) (hbox : ∀ a ∈ C', x₀ ≤ a 0 ∧ a 0 ≤ x₁ ∧ y₀ ≤ a 1 ∧ a 1 ≤ y₀ + 2 * k - 2)
    (hinp : ∀ j : Fin k, ((φ.e (g.inp j) : C') : Site 2) = pos x₀ (y₀ + 2 * ((j : ℕ) : ℤ)))
    (hout : ∀ j : Fin k, ((φ.e (g.out j) : C') : Site 2) = pos x₁ (y₀ + 2 * ((j : ℕ) : ℤ)))
    (hleft : ∀ a ∈ C', a 0 = x₀ → ∃ j : Fin k, a = pos x₀ (y₀ + 2 * ((j : ℕ) : ℤ)))
    (hright : ∀ a ∈ C', a 0 = x₁ → ∃ j : Fin k, a = pos x₁ (y₀ + 2 * ((j : ℕ) : ℤ))) :
    Gad k x₀ x₁ y₀ where
  C := C'
  g := mapGC φ.e g
  syms := [g₀]
  steps s := [(g₀, B (s ∘ φ.e))]
  dir b s := r b (s ∘ φ.e) ∘ φ.e.symm
  ord := ordH.map φ.e
  lt := hlt
  box := hbox
  inp_pos := hinp
  out_pos := hout
  left := hleft
  right := hright
  steps_fst _ := rfl
  steps_dep s s' h := by
    rw [hdep (s ∘ φ.e) (s' ∘ φ.e) fun p hp => h _ (List.mem_map_of_mem hp)]
  realizes b s := by
    rw [stepsOp_single]
    exact realizes_map' φ (hreal b (s ∘ φ.e))
  ord_nodup := hnodup.map φ.e.injective
  ord_mem a := by
    rw [mem_mapGC_CO, ← hmem, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · intro h
      exact ⟨φ.e.symm a, h, by simp⟩
  adaptive b s s' a h := by
    show r b (s ∘ φ.e) (φ.e.symm a) = r b (s' ∘ φ.e) (φ.e.symm a)
    apply hadapt
    intro p hp
    have := earlier_map φ.e.injective hp
    rw [Equiv.apply_symm_apply] at this
    exact h _ this
  dir_xy b s a ha := hxy b (s ∘ φ.e) (φ.e.symm a) fun h => ha ((mem_mapGC_CO φ.e g a).2 h)

end Atom

/-! ## The two-qubit wire -/

lemma g1_CO : g1.CO = {c1} := by
  ext a
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

lemma rowIso_e (x y : ℤ) {C : Finset (Site 1)} (a : C) :
    (((rowIso x y C).e a : C.map ⟨rowMap x y, rowMap_injective x y⟩) : Site 2) = rowMap x y a :=
  rfl

/-- **The two-qubit wire** at `(x, y)`–`(x + 1, y)`. -/
def hadGad (x y : ℤ) : Gad 1 x (x + 1) y :=
  atomGad (rowIso x y C2) g1 (.had 0) hadB (fun _ _ _ => xDir) [c0]
    (fun b s => had_atom _ s b) (List.nodup_singleton _)
    (fun a => by
      rw [g1_CO, List.mem_singleton, Finset.mem_singleton]
      rcases C2_cases a with rfl | rfl
      · simp [c0_ne_c1]
      · simp [c0_ne_c1.symm])
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => xyUnit_xDir)
    (fun s s' h => by simp [hadB, h c0 (List.mem_singleton_self _)])
    (by omega)
    (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
      simp only [C2, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [rowMap]
      omega)
    (fun j => by
      fin_cases j
      apply site2_ext <;> simp [rowIso_e, rowMap, g1, site, c0])
    (fun j => by
      fin_cases j
      apply site2_ext <;> simp [rowIso_e, rowMap, g1, site, c1, add_comm])
    (by
      intro a ha h0
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
      simp only [C2, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact ⟨0, site2_ext (by simp [rowMap]) (by simp [rowMap])⟩
      · simp [rowMap] at h0)
    (by
      intro a ha h0
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
      simp only [C2, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · simp [rowMap] at h0
      · exact ⟨0, site2_ext (by simp [rowMap, add_comm]) (by simp [rowMap])⟩)

/-! ## The rotation 5-chain -/

lemma chain5_cases (a : chain5) : ∃ k : Fin 5, a = chainQ k := by
  obtain ⟨v, hv⟩ := a
  simp only [chain5, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]

lemma chainQ_injective : Function.Injective chainQ := by
  intro i j h
  have := congrFun (congrArg Subtype.val h) 0
  simp only [chainQ, Matrix.cons_val_zero] at this
  exact Fin.ext (by omega)

lemma gChain_CO : gChain.CO = {chainQ 4} := by
  ext a
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

/-- The measurement order of the rotation gadget: qubits `1, 2, 3, 4`. -/
def rotOrd : List chain5 :=
  [chainQ 0, chainQ 1, chainQ 2, chainQ 3]

lemma rotOrd_nodup : rotOrd.Nodup :=
  (List.nodup_ofFn_ofInjective (f := ![0, 1, 2, 3]) (by decide)).map chainQ_injective |>.of_map _
    |> fun _ => by
      rw [rotOrd, List.nodup_cons, List.nodup_cons, List.nodup_cons]
      simp [chainQ_injective.eq_iff]

lemma earlier_rot {i j : Fin 5} (hi : i.1 < 4) (hj : j.1 < 4) (hij : i < j) :
    Earlier rotOrd (chainQ i) (chainQ j) := by
  unfold Earlier rotOrd
  fin_cases i <;> fin_cases j <;> simp_all [chainQ_injective.eq_iff]

lemma rotDir_adaptive (ξ η ζ : ℝ) (b : Byp 1) (s s' : chain5 → Fin 2) (a : chain5)
    (h : ∀ p, Earlier rotOrd p a → s p = s' p) : rotDir ξ η ζ b s a = rotDir ξ η ζ b s' a := by
  unfold rotDir rRot
  split_ifs with h1 h2 h3
  · subst h1
    rw [h _ (earlier_rot (by decide) (by decide) (by decide : (0 : Fin 5) < 1))]
  · subst h2
    rw [h _ (earlier_rot (by decide) (by decide) (by decide : (1 : Fin 5) < 2))]
  · subst h3
    rw [h _ (earlier_rot (by decide) (by decide) (by decide : (0 : Fin 5) < 3)),
      h _ (earlier_rot (by decide) (by decide) (by decide : (2 : Fin 5) < 3))]
  · rfl

lemma rotDir_xy (ξ η ζ : ℝ) (b : Byp 1) (s : chain5 → Fin 2) (a : chain5) :
    XYUnit (rotDir ξ η ζ b s a) := by
  unfold rotDir rRot
  split_ifs
  · exact xyUnit_xyDir _
  · exact xyUnit_xyDir _
  · exact xyUnit_xyDir _
  · exact xyUnit_xDir

/-- **The rotation 5-chain** at `(x, y)`–`(x + 4, y)`. -/
def rotGad (hR : RotationGadget) (x y : ℤ) (ξ η ζ : ℝ) : Gad 1 x (x + 4) y :=
  atomGad (rowIso (x - 1) y chain5) gChain (.rot 0 ξ η ζ) rotB (rotDir ξ η ζ) rotOrd
    (fun b s => rot_atom hR ξ η ζ b s) rotOrd_nodup
    (fun a => by
      rw [gChain_CO, Finset.mem_singleton]
      obtain ⟨k, rfl⟩ := chain5_cases a
      simp only [rotOrd, List.mem_cons, List.mem_nil_iff, or_false, chainQ_injective.eq_iff]
      fin_cases k <;> decide)
    (fun b s s' a h => rotDir_adaptive ξ η ζ b s s' a h) (fun b s a _ => rotDir_xy ξ η ζ b s a)
    (fun s s' h => by
      simp only [rotB, h (chainQ 0) (by simp [rotOrd]), h (chainQ 1) (by simp [rotOrd]),
        h (chainQ 2) (by simp [rotOrd]), h (chainQ 3) (by simp [rotOrd])])
    (by omega)
    (by
      intro a ha
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
      simp only [chain5, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [rowMap] <;> omega)
    (fun j => by
      fin_cases j
      apply site2_ext <;> simp [rowIso_e, rowMap, gChain, site, chainQ])
    (fun j => by
      fin_cases j
      apply site2_ext <;> simp [rowIso_e, rowMap, gChain, site, chainQ]
      ring)
    (by
      intro a ha h0
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
      simp only [chain5, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [rowMap] at h0 <;>
        first
        | (exfalso; omega)
        | exact ⟨0, site2_ext (by simp [rowMap]) (by simp [rowMap])⟩)
    (by
      intro a ha h0
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
      simp only [chain5, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [rowMap] at h0 <;>
        first
        | (exfalso; omega)
        | exact ⟨0, site2_ext (by simp [rowMap]; omega) (by simp [rowMap])⟩)

/-! ## The 15-qubit CNOT -/

lemma cnotQ_surj (a : cnot15) : ∃ k, a = cnotQ k := by
  obtain ⟨v, hv⟩ := a
  simp only [cnot15, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩,
    ⟨8, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩, ⟨11, rfl⟩, ⟨12, rfl⟩, ⟨13, rfl⟩, ⟨14, rfl⟩]

lemma gCNOT_CO : gCNOT.CO = {cnotQ 6, cnotQ 14} := by
  ext a
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.exists_fin_two]
  constructor
  · rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm]
  · rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm]

/-- The measured qubits of the CNOT gadget, all but the outputs `7` and `15`. -/
def cnotIdx : List (Fin 15) :=
  [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]

/-- The measurement order of the CNOT gadget. -/
def cnotOrd : List cnot15 :=
  cnotIdx.map cnotQ

lemma cnotOrd_nodup : cnotOrd.Nodup :=
  List.Nodup.map cnotQ_injective (by decide)

lemma cnotOrd_mem (a : cnot15) : a ∈ cnotOrd ↔ a ∉ gCNOT.CO := by
  obtain ⟨k, rfl⟩ := cnotQ_surj a
  rw [gCNOT_CO, cnotOrd, List.mem_map]
  simp only [Finset.mem_insert, Finset.mem_singleton, cnotQ_injective.eq_iff, exists_eq_right]
  revert k
  decide

lemma sq_congr {s s' : cnot15 → Fin 2} (h : ∀ p ∈ cnotOrd, s p = s' p) (k : ℕ) (h7 : k ≠ 7)
    (h15 : k ≠ 15) : CLUSTERGATES.sq s k = CLUSTERGATES.sq s' k := by
  unfold CLUSTERGATES.sq
  split_ifs with hk
  · apply h
    rw [cnotOrd, List.mem_map]
    refine ⟨⟨k - 1, by omega⟩, ?_, rfl⟩
    simp only [cnotIdx, List.mem_cons, List.mem_nil_iff, or_false, Fin.ext_iff]
    omega
  · rfl

lemma cnotB_dep (s s' : cnot15 → Fin 2) (h : ∀ p ∈ cnotOrd, s p = s' p) : cnotB s = cnotB s' := by
  simp only [cnotB, sq_congr h 1 (by norm_num) (by norm_num), sq_congr h 2 (by norm_num) (by norm_num),
    sq_congr h 3 (by norm_num) (by norm_num), sq_congr h 4 (by norm_num) (by norm_num),
    sq_congr h 5 (by norm_num) (by norm_num), sq_congr h 6 (by norm_num) (by norm_num),
    sq_congr h 8 (by norm_num) (by norm_num), sq_congr h 9 (by norm_num) (by norm_num),
    sq_congr h 10 (by norm_num) (by norm_num), sq_congr h 11 (by norm_num) (by norm_num),
    sq_congr h 12 (by norm_num) (by norm_num), sq_congr h 13 (by norm_num) (by norm_num),
    sq_congr h 14 (by norm_num) (by norm_num)]

lemma rCNOT_xy (a : cnot15) : XYUnit (rCNOT a) := by
  unfold rCNOT
  split_ifs
  · exact xyUnit_yDir
  · exact xyUnit_xDir

lemma planeIso_e (refl : Bool) (x y : ℤ) {C : Finset (Site 2)} (a : C) :
    (((planeIso refl x y C).e a : C.map ⟨planeMap refl x y, planeMap_injective refl x y⟩) :
      Site 2) = planeMap refl x y a :=
  rfl

lemma cnot15_box (refl : Bool) (x₀ y₀ : ℤ) (P : Site 2 → Prop)
    (h : ∀ a ∈ cnot15, P (planeMap refl x₀ y₀ a)) :
    ∀ a ∈ cnot15.map ⟨planeMap refl x₀ y₀, planeMap_injective refl x₀ y₀⟩, P a := by
  intro a ha
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
  exact h c hc

/-- **The CNOT with its control on the lower row** (the cluster reflected vertically), at
`(x, y)`–`(x + 6, y)` and `(x, y + 2)`–`(x + 6, y + 2)`. -/
def cnotGad (hC : CNOTGadget) (x y : ℤ) : Gad 2 x (x + 6) y :=
  atomGad (planeIso true (x - 1) (y + 2) cnot15) gCNOT (.cnot 0 1 zero_ne_one_fin2) cnotB
    (fun _ _ => rCNOT) cnotOrd (fun b s => cnot_atom hC s b) cnotOrd_nodup cnotOrd_mem
    (fun _ _ _ _ _ => rfl) (fun _ _ a _ => rCNOT_xy a) cnotB_dep (by omega)
    (cnot15_box true _ _ _ (by
      simp only [cnot15, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        planeMap, pos_zero, pos_one, ↓reduceIte]
      simp
      omega))
    (fun j => by
      fin_cases j <;> apply site2_ext <;>
        simp [planeIso_e, planeMap, gCNOT, cnotQ, cnotPos])
    (fun j => by
      fin_cases j <;> apply site2_ext <;>
        simp [planeIso_e, planeMap, gCNOT, cnotQ, cnotPos] <;> ring)
    (by
      intro a ha h0
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
      simp only [cnot15, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> simp only [Function.Embedding.coeFn_mk, planeMap, pos_zero, Matrix.cons_val_zero, ↓reduceIte] at h0 <;>
        try (exfalso; omega)
      · exact ⟨0, site2_ext (by simp [planeMap]) (by simp [planeMap])⟩
      · exact ⟨1, site2_ext (by simp [planeMap]) (by simp [planeMap])⟩)
    (by
      intro a ha h0
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
      simp only [cnot15, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> simp only [Function.Embedding.coeFn_mk, planeMap, pos_zero, Matrix.cons_val_zero, ↓reduceIte] at h0 <;>
        try (exfalso; omega)
      · exact ⟨0, site2_ext (by simp [planeMap]; omega) (by simp [planeMap])⟩
      · exact ⟨1, site2_ext (by simp [planeMap]; omega) (by simp [planeMap])⟩)

/-- **The CNOT with its control on the upper row** (the cluster as printed, its two logical wires
listed by rows: the lower first), at `(x, y)`–`(x + 6, y)` and `(x, y + 2)`–`(x + 6, y + 2)`. -/
def cnotRevGad (hC : CNOTGadget) (x y : ℤ) : Gad 2 x (x + 6) y :=
  atomGad (planeIso false (x - 1) y cnot15) (swapGC gCNOT) (.cnot 1 0 one_ne_zero_fin2)
    (fun s => swapB (cnotB s)) (fun _ _ => rCNOT) cnotOrd (fun b s => cnotRev_atom hC s b)
    cnotOrd_nodup (fun a => by rw [swapGC_CO]; exact cnotOrd_mem a)
    (fun _ _ _ _ _ => rfl) (fun _ _ a _ => rCNOT_xy a)
    (fun s s' h => by rw [cnotB_dep s s' h]) (by omega)
    (cnot15_box false _ _ _ (by
      simp only [cnot15, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        planeMap, pos_zero, pos_one, Bool.false_eq_true, ↓reduceIte]
      simp
      omega))
    (fun j => by
      fin_cases j <;> apply site2_ext <;>
        simp [planeIso_e, planeMap, swapGC, gCNOT, cnotQ, cnotPos]
      ring)
    (fun j => by
      fin_cases j <;> apply site2_ext <;>
        simp [planeIso_e, planeMap, swapGC, gCNOT, cnotQ, cnotPos] <;> ring)
    (by
      intro a ha h0
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
      simp only [cnot15, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> simp only [Function.Embedding.coeFn_mk, planeMap, pos_zero, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte] at h0 <;>
        try (exfalso; omega)
      · exact ⟨1, site2_ext (by simp [planeMap]) (by simp [planeMap]; omega)⟩
      · exact ⟨0, site2_ext (by simp [planeMap]) (by simp [planeMap])⟩)
    (by
      intro a ha h0
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
      simp only [cnot15, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> simp only [Function.Embedding.coeFn_mk, planeMap, pos_zero, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte] at h0 <;>
        try (exfalso; omega)
      · exact ⟨1, site2_ext (by simp [planeMap]; omega) (by simp [planeMap]; omega)⟩
      · exact ⟨0, site2_ext (by simp [planeMap]; omega) (by simp [planeMap])⟩)


/-! ## The operator of a list of gates -/

lemma recast_syms {k : ℕ} {x₀ x₁ y₀ x₀' x₁' y₀' : ℤ} (G : Gad k x₀ x₁ y₀) (h₀ : x₀ = x₀')
    (h₁ : x₁ = x₁') (hy : y₀ = y₀') : (G.recast h₀ h₁ hy).syms = G.syms :=
  rfl

lemma seq_syms {k : ℕ} {x₀ x₁ x₂ y₀ : ℤ} (G₁ : Gad k x₀ x₁ y₀) (G₂ : Gad k x₁ x₂ y₀)
    (hCO : ConcatOutput) : (seq G₁ G₂ hCO).syms = G₁.syms ++ G₂.syms :=
  rfl

lemma par_syms {k₁ k₂ : ℕ} {x₀ x₁ y₀ : ℤ} (G₁ : Gad k₁ x₀ x₁ y₀) (G₂ : Gad k₂ x₀ x₁ (y₀ + 2 * k₁))
    (hSB : SideBySide) : (par G₁ G₂ hSB).syms = G₁.syms.map liftSymL ++ G₂.syms.map liftSymR :=
  rfl

lemma rotGad_syms (hR : RotationGadget) (x y : ℤ) (ξ η ζ : ℝ) :
    (rotGad hR x y ξ η ζ).syms = [.rot 0 ξ η ζ] :=
  rfl

lemma cnotGad_syms (hC : CNOTGadget) (x y : ℤ) :
    (cnotGad hC x y).syms = [.cnot 0 1 zero_ne_one_fin2] :=
  rfl

lemma cnotRevGad_syms (hC : CNOTGadget) (x y : ℤ) :
    (cnotRevGad hC x y).syms = [.cnot 1 0 one_ne_zero_fin2] :=
  rfl

lemma symsOp_append {n : ℕ} (A B : List (Sym n)) : symsOp (A ++ B) = symsOp B * symsOp A := by
  induction A with
  | nil => simp [symsOp]
  | cons a A ih => rw [List.cons_append, symsOp, symsOp, ih, Matrix.mul_assoc]

lemma symsOp_mapL {n₁ n₂ : ℕ} (A : List (Sym n₁)) :
    symsOp (A.map (liftSymL (n₂ := n₂))) = DENSITY.kron (symsOp A) 1 := by
  induction A with
  | nil => exact DENSITY.kron_one_one.symm
  | cons a A ih => rw [List.map_cons, symsOp, symsOp, ih, symOp_liftL, DENSITY.kron_mul_kron, mul_one]

lemma symsOp_mapR {n₁ n₂ : ℕ} (A : List (Sym n₂)) :
    symsOp (A.map (liftSymR (n₁ := n₁))) = DENSITY.kron 1 (symsOp A) := by
  induction A with
  | nil => exact DENSITY.kron_one_one.symm
  | cons a A ih => rw [List.map_cons, symsOp, symsOp, ih, symOp_liftR, DENSITY.kron_mul_kron, mul_one]

lemma had_mul_had {n : ℕ} (i : Fin n) : symOp (Sym.had i) * symOp (Sym.had i) = 1 := by
  rw [symOp, ← embed_mul, ← op1_mul, hadamardMat_mul_self, op1_one, embed_one]

/-- An even number of `H` on one qubit is the identity. -/
lemma symsOp_had_even {n : ℕ} (i : Fin n) (m k : ℕ) (hk : k = 2 * m) :
    symsOp (List.replicate k (Sym.had i)) = 1 := by
  subst hk
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.replicate_succ, List.replicate_succ, symsOp,
      symsOp, ih, one_mul, had_mul_had]

/-! ## The cells of a layer -/

/-- The facts of items CLUSTERGATES and CLUSTER2DUNIV that the layout uses. -/
structure Hyps : Prop where
  co : ConcatOutput
  sb : SideBySide
  rot : RotationGadget
  cnot : CNOTGadget

/-- **`n + 1` two-qubit wires in a row** at `(x, y)`–`(x + n + 1, y)`. -/
def line (H : Hyps) : (n : ℕ) → (x y : ℤ) → Gad 1 x (x + n + 1) y
  | 0, x, y => (hadGad x y).recast rfl (by ring) rfl
  | n + 1, x, y => (seq (hadGad x y) (line H n (x + 1) y) H.co).recast rfl (by push_cast; ring) rfl

lemma line_syms (H : Hyps) (n : ℕ) (x y : ℤ) :
    (line H n x y).syms = List.replicate (n + 1) (.had 0) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show [Sym.had 0] ++ (line H n (x + 1) y).syms = _
    rw [ih]
    rfl

/-- Two rows of two wires, at `(x, y)`–`(x + 2, y)` and `(x, y + 2)`–`(x + 2, y + 2)`. -/
def wires2 (H : Hyps) (x y : ℤ) : Gad 2 x (x + 2) y :=
  (par (line H 1 x y) (line H 1 x (y + 2 * ((1 : ℕ) : ℤ))) H.sb).recast rfl (by push_cast; ring) rfl

lemma wires2_syms (H : Hyps) (x y : ℤ) : symsOp (wires2 H x y).syms = 1 := by
  rw [wires2, recast_syms, par_syms, symsOp_append, symsOp_mapL, symsOp_mapR, line_syms, line_syms,
    symsOp_had_even 0 1 _ rfl, DENSITY.kron_mul_kron, mul_one, DENSITY.kron_one_one]

/-- **The padding cell**: eight wires, `H⁸ = I`, at `(x, y)`–`(x + 8, y)`. -/
def padCell (H : Hyps) (x y : ℤ) : Gad 1 x (x + 8) y :=
  (line H 7 x y).recast rfl (by push_cast; ring) rfl

/-- **The rotation cell**: the 5-chain, then four wires (`H⁴ = I`). -/
def rotCell (H : Hyps) (x y : ℤ) (ξ η ζ : ℝ) : Gad 1 x (x + 8) y :=
  (seq (rotGad H.rot x y ξ η ζ) (line H 3 (x + 4) y) H.co).recast rfl (by push_cast; ring) rfl

/-- **The CNOT cell**, control on the lower lane: the CNOT, then two wires on both lanes. -/
def cnotCell (H : Hyps) (x y : ℤ) : Gad 2 x (x + 8) y :=
  (seq (cnotGad H.cnot x y) (wires2 H (x + 6) y) H.co).recast rfl (by ring) rfl

/-- **The CNOT cell**, control on the upper lane. -/
def cnotRevCell (H : Hyps) (x y : ℤ) : Gad 2 x (x + 8) y :=
  (seq (cnotRevGad H.cnot x y) (wires2 H (x + 6) y) H.co).recast rfl (by ring) rfl

lemma padCell_syms (H : Hyps) (x y : ℤ) : symsOp (padCell H x y).syms = 1 := by
  rw [padCell, recast_syms, line_syms, symsOp_had_even (0 : Fin 1) 4 (7 + 1) rfl]

lemma rotCell_syms (H : Hyps) (x y : ℤ) (ξ η ζ : ℝ) :
    symsOp (rotCell H x y ξ η ζ).syms = symOp (.rot 0 ξ η ζ) := by
  rw [rotCell, recast_syms, seq_syms, rotGad_syms, symsOp_append, line_syms,
    symsOp_had_even (0 : Fin 1) 2 (3 + 1) rfl, one_mul]
  simp [symsOp]

lemma cnotCell_syms (H : Hyps) (x y : ℤ) :
    symsOp (cnotCell H x y).syms = symOp (.cnot 0 1 zero_ne_one_fin2) := by
  rw [cnotCell, recast_syms, seq_syms, cnotGad_syms, symsOp_append, wires2_syms, one_mul]
  simp [symsOp]

lemma cnotRevCell_syms (H : Hyps) (x y : ℤ) :
    symsOp (cnotRevCell H x y).syms = symOp (.cnot 1 0 one_ne_zero_fin2) := by
  rw [cnotRevCell, recast_syms, seq_syms, cnotRevGad_syms, symsOp_append, wires2_syms, one_mul]
  simp [symsOp]

/-- **A cell of a layer**, eight columns wide: padding, a rotation `U_Rot[ξ, η, ζ]`, or a CNOT
between two neighbouring lanes with its control on the lower lane (`cnot`) or the upper lane
(`cnotRev`). -/
inductive Cell
  | pad
  | rot (ξ η ζ : ℝ)
  | cnot
  | cnotRev

/-- The number of lanes of a cell. -/
def Cell.w : Cell → ℕ
  | .pad => 1
  | .rot _ _ _ => 1
  | .cnot => 2
  | .cnotRev => 2

/-- The gate a cell realizes, on its own lanes. -/
def Cell.op : (c : Cell) → Op c.w
  | .pad => (1 : Op 1)
  | .rot ξ η ζ => (symOp (Sym.rot 0 ξ η ζ) : Op 1)
  | .cnot => (symOp (Sym.cnot 0 1 zero_ne_one_fin2) : Op 2)
  | .cnotRev => (symOp (Sym.cnot 1 0 one_ne_zero_fin2) : Op 2)

/-- **A cell placed** at `(x, y)`–`(x + 8, y)`, its lanes at the rows `y, y + 2`. -/
def cellGad (H : Hyps) : (c : Cell) → (x y : ℤ) → Gad c.w x (x + 8) y
  | .pad, x, y => padCell H x y
  | .rot ξ η ζ, x, y => rotCell H x y ξ η ζ
  | .cnot, x, y => cnotCell H x y
  | .cnotRev, x, y => cnotRevCell H x y

lemma cellGad_syms (H : Hyps) (c : Cell) (x y : ℤ) : symsOp (cellGad H c x y).syms = c.op := by
  cases c with
  | pad => exact padCell_syms H x y
  | rot ξ η ζ => exact rotCell_syms H x y ξ η ζ
  | cnot => exact cnotCell_syms H x y
  | cnotRev => exact cnotRevCell_syms H x y

end

end QCertBench.CLUSTERLAYOUT
