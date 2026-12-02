import QCertBench.CLUSTERLAYOUT.Atoms

/-!
# CLUSTERLAYOUT: placed gate simulations and their composition

A `Gad k x₀ x₁ y₀` is a gate simulation on `k` logical qubits placed in `ℤ²` between the columns
`x₀ < x₁`, its wire `j` running along row `y₀ + 2j` from its input `(x₀, y₀ + 2j)` to its output
`(x₁, y₀ + 2j)`, with nothing else on the columns `x₀` and `x₁`. It carries:

* a fixed list of gate symbols and, on each branch, the steps (gate, byproduct) it realizes, the
  byproducts computed from its own measured outcomes;
* its measurement pattern, given the byproduct accumulated before it (only rotations adapt to it);
* a measurement order of its measured qubits, the pattern being adaptive to it;
* `Realizes … (stepsOp steps b)` on every branch and for every incoming byproduct `b`.

`Gad.seq` puts two of them one after the other along the rows (item CLUSTER2DUNIV's
`ConcatOutput`), `Gad.par` one above the other (`SideBySide`); the geometry gives their hypotheses.
-/

namespace QCertBench.CLUSTERLAYOUT

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PAULI QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.CLUSTERGATES QCertBench.CLUSTER2DUNIV

noncomputable section

/-! ## The measurement order -/

section Earlier

variable {α : Type*} [DecidableEq α]

lemma Earlier.mem {L : List α} {p q : α} (h : Earlier L p q) : p ∈ L := by
  by_contra hp
  have := List.idxOf_eq_length hp
  have hq := List.idxOf_le_length (a := q) (l := L)
  unfold Earlier at h
  omega

lemma earlier_append_left {L₁ L₂ : List α} {p q : α} (h : Earlier L₁ p q) :
    Earlier (L₁ ++ L₂) p q := by
  have hp := h.mem
  unfold Earlier at h ⊢
  rw [List.idxOf_append_of_mem hp]
  by_cases hq : q ∈ L₁
  · rwa [List.idxOf_append_of_mem hq]
  · rw [List.idxOf_append_of_notMem hq]
    have := List.idxOf_lt_length_of_mem hp
    omega

lemma earlier_append_right {L₁ L₂ : List α} {p q : α} (hp : p ∉ L₁) (hq : q ∉ L₁)
    (h : Earlier L₂ p q) : Earlier (L₁ ++ L₂) p q := by
  unfold Earlier at h ⊢
  rw [List.idxOf_append_of_notMem hp, List.idxOf_append_of_notMem hq]
  omega

lemma earlier_append_cross {L₁ L₂ : List α} {p q : α} (hp : p ∈ L₁) (hq : q ∉ L₁) :
    Earlier (L₁ ++ L₂) p q := by
  unfold Earlier
  rw [List.idxOf_append_of_mem hp, List.idxOf_append_of_notMem hq]
  have := List.idxOf_lt_length_of_mem hp
  omega

lemma idxOf_map_inj {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (L : List α) (p : α) : (L.map f).idxOf (f p) = L.idxOf p := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.idxOf_cons, hf.beq_eq, ih]

lemma earlier_map {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    {L : List α} {p q : α} (h : Earlier L p q) : Earlier (L.map f) (f p) (f q) := by
  unfold Earlier at h ⊢
  rwa [idxOf_map_inj hf, idxOf_map_inj hf]

end Earlier

/-! ## Directions -/

lemma norm_xDir' : ‖xDir‖ = 1 := by
  simp [xDir]

lemma norm_yDir' : ‖yDir‖ = 1 := by
  simp [yDir]

lemma norm_zDir' : ‖CLUSTER2DUNIV.zDir‖ = 1 := by
  simp [CLUSTER2DUNIV.zDir]

lemma norm_xyDir' (φ : ℝ) : ‖xyDir φ‖ = 1 := by
  rw [xyDir, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_three, Real.cos_sq_add_sin_sq]

/-- A measurement direction of the layout's gadgets: a unit vector in the `x`-`y` plane. -/
def XYUnit (r : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ‖r‖ = 1 ∧ r 2 = 0

lemma xyUnit_xDir : XYUnit xDir := ⟨norm_xDir', by simp [xDir]⟩

lemma xyUnit_yDir : XYUnit yDir := ⟨norm_yDir', by simp [yDir]⟩

lemma xyUnit_xyDir (φ : ℝ) : XYUnit (xyDir φ) := ⟨norm_xyDir' φ, by simp [xyDir]⟩

/-! ## Placed gate simulations -/

/-- **A placed gate simulation** on `k` logical qubits between the columns `x₀ < x₁`, wire `j` on row
`y₀ + 2j` (see the module docstring). -/
structure Gad (k : ℕ) (x₀ x₁ y₀ : ℤ) where
  /-- The cluster. -/
  C : Finset (Site 2)
  /-- The gate cluster. -/
  g : GateCluster C k
  /-- The gate symbols, in order. -/
  syms : List (Sym k)
  /-- The steps on a branch: the gate symbols with their byproducts. -/
  steps : (C → Fin 2) → List (Sym k × Byp k)
  /-- The measurement pattern, given the byproduct before it and the outcomes. -/
  dir : Byp k → (C → Fin 2) → C → EuclideanSpace ℝ (Fin 3)
  /-- The measurement order of the measured qubits. -/
  ord : List C
  lt : x₀ < x₁
  box : ∀ a ∈ C, x₀ ≤ a 0 ∧ a 0 ≤ x₁ ∧ y₀ ≤ a 1 ∧ a 1 ≤ y₀ + 2 * k - 2
  inp_pos : ∀ j : Fin k, ((g.inp j : C) : Site 2) = pos x₀ (y₀ + 2 * ((j : ℕ) : ℤ))
  out_pos : ∀ j : Fin k, ((g.out j : C) : Site 2) = pos x₁ (y₀ + 2 * ((j : ℕ) : ℤ))
  left : ∀ a ∈ C, a 0 = x₀ → ∃ j : Fin k, a = pos x₀ (y₀ + 2 * ((j : ℕ) : ℤ))
  right : ∀ a ∈ C, a 0 = x₁ → ∃ j : Fin k, a = pos x₁ (y₀ + 2 * ((j : ℕ) : ℤ))
  steps_fst : ∀ s, (steps s).map Prod.fst = syms
  steps_dep : ∀ s s', (∀ p ∈ ord, s p = s' p) → steps s = steps s'
  realizes : ∀ b s, Realizes C g (dir b s) s (stepsOp (steps s) b)
  ord_nodup : ord.Nodup
  ord_mem : ∀ a, a ∈ ord ↔ a ∉ g.CO
  adaptive : ∀ b s s' a, (∀ p, Earlier ord p a → s p = s' p) → dir b s a = dir b s' a
  dir_xy : ∀ b s a, a ∉ g.CO → XYUnit (dir b s a)

namespace Gad

variable {k : ℕ} {x₀ x₁ y₀ : ℤ}

lemma mem_CO {G : Gad k x₀ x₁ y₀} {a : G.C} : a ∈ G.g.CO ↔ ∃ j, G.g.out j = a := by
  simp [GateCluster.CO]

lemma out_col {G : Gad k x₀ x₁ y₀} {a : G.C} (h : a ∈ G.g.CO) : (a : Site 2) 0 = x₁ := by
  obtain ⟨j, rfl⟩ := mem_CO.1 h
  rw [G.out_pos]
  rfl

lemma mem_CO_of_col {G : Gad k x₀ x₁ y₀} {a : G.C} (h : (a : Site 2) 0 = x₁) : a ∈ G.g.CO := by
  obtain ⟨j, hj⟩ := G.right a.1 a.2 h
  exact mem_CO.2 ⟨j, Subtype.ext ((G.out_pos j).trans hj.symm)⟩

lemma mem_CI_of_col {G : Gad k x₀ x₁ y₀} {a : G.C} (h : (a : Site 2) 0 = x₀) : a ∈ G.g.CI := by
  obtain ⟨j, hj⟩ := G.left a.1 a.2 h
  simp only [GateCluster.CI, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨j, Subtype.ext ((G.inp_pos j).trans hj.symm)⟩

end Gad

lemma Gad.notMem_CO_iff {k : ℕ} {x₀ x₁ y₀ : ℤ} {G : Gad k x₀ x₁ y₀} {a : G.C} :
    a ∉ G.g.CO ↔ (a : Site 2) 0 ≠ x₁ :=
  ⟨fun h h0 => h (Gad.mem_CO_of_col h0), fun h hc => h (Gad.out_col hc)⟩

/-! ## One after the other -/

section Seq

variable {k : ℕ} {x₀ x₁ x₂ y₀ : ℤ} (G₁ : Gad k x₀ x₁ y₀) (G₂ : Gad k x₁ x₂ y₀)

lemma seq_inter (a : Site 2) (h₁ : a ∈ G₁.C) (h₂ : a ∈ G₂.C) : a 0 = x₁ := by
  have := G₁.box a h₁
  have := G₂.box a h₂
  omega

lemma seq_hov : ∀ a ∈ G₁.C, a ∈ G₂.C → ∃ i, ((G₁.g.out i : G₁.C) : Site 2) = a := by
  intro a h₁ h₂
  obtain ⟨j, hj⟩ := G₁.right a h₁ (seq_inter G₁ G₂ a h₁ h₂)
  exact ⟨j, (G₁.out_pos j).trans hj.symm⟩

/-- The shared qubits are the outputs of the first. -/
lemma seq_shared (a : G₁.C) (h : (a : Site 2) ∈ G₂.C) : a ∈ G₁.g.CO :=
  Gad.mem_CO_of_col (seq_inter G₁ G₂ a.1 a.2 h)

lemma glue_restrict {α : Type*} {C₁ C₂ : Finset (Site 2)} (f : (C₁ ∪ C₂ : Finset (Site 2)) → α) :
    glue (f ∘ inclL C₁ C₂) (f ∘ inclR C₁ C₂) = f := by
  funext a
  unfold glue
  split_ifs <;> rfl

lemma seq_CO₁_mem (p : G₁.C) (hp : p ∈ G₁.g.CO) : (p : Site 2) ∈ G₂.C := by
  obtain ⟨j, rfl⟩ := Gad.mem_CO.1 hp
  rw [G₁.out_pos, ← G₂.inp_pos]
  exact (G₂.g.inp j).2

lemma seq_not_in_first (a : (G₁.C ∪ G₂.C : Finset (Site 2))) (h : (a : Site 2) ∈ G₂.C) :
    a ∉ G₁.ord.map (inclL G₁.C G₂.C) := by
  intro ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
  exact (G₁.ord_mem p).1 hp (seq_shared G₁ G₂ p h)

lemma seqGate_mem_CO (a : (G₁.C ∪ G₂.C : Finset (Site 2))) :
    a ∈ (seqGate G₁.g G₂.g (seq_hov G₁ G₂)).CO ↔ (a : Site 2) 0 = x₂ := by
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, seqGate,
    Function.Embedding.trans_apply]
  constructor
  · rintro ⟨j, rfl⟩
    show ((G₂.g.out j : G₂.C) : Site 2) 0 = x₂
    rw [G₂.out_pos]
    rfl
  · intro h
    have hC2 : (a : Site 2) ∈ G₂.C := by
      rcases Finset.mem_union.1 a.2 with h1 | h2
      · have := G₁.box _ h1
        have := G₂.lt
        omega
      · exact h2
    obtain ⟨j, hj⟩ := G₂.right _ hC2 h
    exact ⟨j, Subtype.ext ((G₂.out_pos j).trans hj.symm)⟩

/-- **Two placed gate simulations one after the other** (item CLUSTER2DUNIV's `ConcatOutput`). -/
def seq (hCO : ConcatOutput) : Gad k x₀ x₂ y₀ where
  C := G₁.C ∪ G₂.C
  g := seqGate G₁.g G₂.g (seq_hov G₁ G₂)
  syms := G₁.syms ++ G₂.syms
  steps s := G₁.steps (s ∘ inclL G₁.C G₂.C) ++ G₂.steps (s ∘ inclR G₁.C G₂.C)
  dir b s := seqDir G₂.g (G₁.dir b (s ∘ inclL G₁.C G₂.C))
    (G₂.dir (accByp (G₁.steps (s ∘ inclL G₁.C G₂.C)) b) (s ∘ inclR G₁.C G₂.C))
  ord := G₁.ord.map (inclL G₁.C G₂.C) ++ G₂.ord.map (inclR G₁.C G₂.C)
  lt := G₁.lt.trans G₂.lt
  box a ha := by
    rcases Finset.mem_union.1 ha with h | h
    · have := G₁.box a h
      have := G₂.lt
      omega
    · have := G₂.box a h
      have := G₁.lt
      omega
  inp_pos j := G₁.inp_pos j
  out_pos j := G₂.out_pos j
  left a ha h0 := by
    rcases Finset.mem_union.1 ha with h | h
    · exact G₁.left a h h0
    · have := G₂.box a h
      have := G₁.lt
      omega
  right a ha h0 := by
    rcases Finset.mem_union.1 ha with h | h
    · have := G₁.box a h
      have := G₂.lt
      omega
    · exact G₂.right a h h0
  steps_fst s := by rw [List.map_append, G₁.steps_fst, G₂.steps_fst]
  steps_dep s s' h := by
    rw [G₁.steps_dep (s ∘ inclL G₁.C G₂.C) (s' ∘ inclL G₁.C G₂.C)
      (fun p hp => h _ (List.mem_append_left _ (List.mem_map_of_mem hp))),
      G₂.steps_dep (s ∘ inclR G₁.C G₂.C) (s' ∘ inclR G₁.C G₂.C)
      (fun p hp => h _ (List.mem_append_right _ (List.mem_map_of_mem hp)))]
  realizes b s := by
    have h := hCO 2 k G₁.C G₂.C G₁.g G₂.g (seq_hov G₁ G₂) (G₁.dir b (s ∘ inclL G₁.C G₂.C))
      (G₂.dir (accByp (G₁.steps (s ∘ inclL G₁.C G₂.C)) b) (s ∘ inclR G₁.C G₂.C))
      (s ∘ inclL G₁.C G₂.C) (s ∘ inclR G₁.C G₂.C) (stepsOp (G₁.steps (s ∘ inclL G₁.C G₂.C)) b)
      (stepsOp (G₂.steps (s ∘ inclR G₁.C G₂.C)) (accByp (G₁.steps (s ∘ inclL G₁.C G₂.C)) b))
      (fun i => by rw [G₁.out_pos, G₂.inp_pos])
      (fun i j => by
        rw [G₁.out_pos, G₁.out_pos, mem_gamma2]
        simp only [Pi.sub_apply, pos_zero, pos_one]
        omega)
      (fun a ha ha' c hc hc' => by
        have h1 := G₁.box a ha
        have h2 := G₂.box c hc
        have ha1 : a 0 ≠ x₁ := fun h0 => ha' (by
          obtain ⟨j, hj⟩ := G₁.right a ha h0
          rw [hj, ← G₂.inp_pos j]
          exact (G₂.g.inp j).2)
        have hc1 : c 0 ≠ x₁ := fun h0 => hc' (by
          obtain ⟨j, hj⟩ := G₂.left c hc h0
          rw [hj, ← G₁.out_pos j]
          exact (G₁.g.out j).2)
        rw [mem_gamma2, mem_gamma2]
        simp only [Pi.sub_apply]
        omega)
      (G₁.realizes b _) (G₂.realizes _ _)
    rwa [glue_restrict, ← (stepsOp_append _ _ _).1] at h
  ord_nodup := by
    refine List.nodup_append.2 ⟨G₁.ord_nodup.map (inclL G₁.C G₂.C).injective,
      G₂.ord_nodup.map (inclR G₁.C G₂.C).injective, ?_⟩
    intro a ha c hc hac
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hc
    have hpq : (p : Site 2) = q := congrArg Subtype.val hac
    exact (G₁.ord_mem p).1 hp (seq_shared G₁ G₂ p (hpq ▸ q.2))
  ord_mem a := by
    rw [seqGate_mem_CO G₁ G₂]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
      · have := G₁.box p.1 p.2
        have := G₂.lt
        show (p : Site 2) 0 ≠ x₂
        omega
      · exact Gad.notMem_CO_iff.1 ((G₂.ord_mem q).1 hq)
    · intro h
      by_cases hC2 : (a : Site 2) ∈ G₂.C
      · exact Or.inr ⟨⟨a.1, hC2⟩, (G₂.ord_mem _).2 (Gad.notMem_CO_iff.2 h), rfl⟩
      · have hC1 : (a : Site 2) ∈ G₁.C := (Finset.mem_union.1 a.2).resolve_right hC2
        exact Or.inl ⟨⟨a.1, hC1⟩, (G₁.ord_mem _).2 (fun hc => hC2 (seq_CO₁_mem G₁ G₂ _ hc)), rfl⟩
  adaptive b s s' a h := by
    simp only [seqDir, glue]
    split_ifs with hC2 hCI
    · rfl
    · have hacc : G₁.steps (s ∘ inclL G₁.C G₂.C) = G₁.steps (s' ∘ inclL G₁.C G₂.C) :=
        G₁.steps_dep _ _ fun p hp =>
          h _ (earlier_append_cross (List.mem_map_of_mem hp) (seq_not_in_first G₁ G₂ a hC2))
      rw [hacc]
      apply G₂.adaptive
      intro q hq
      have e : inclR G₁.C G₂.C ⟨a.1, hC2⟩ = a := rfl
      have hq' := earlier_map (inclR G₁.C G₂.C).injective hq
      rw [e] at hq'
      exact h _ (earlier_append_right (seq_not_in_first G₁ G₂ _ q.2)
        (seq_not_in_first G₁ G₂ a hC2) hq')
    · apply G₁.adaptive
      intro p hp
      have e : inclL G₁.C G₂.C ⟨a.1, (Finset.mem_union.1 a.2).resolve_right hC2⟩ = a := rfl
      have hp' := earlier_map (inclL G₁.C G₂.C).injective hp
      rw [e] at hp'
      exact h _ (earlier_append_left hp')
  dir_xy b s a ha := by
    rw [seqGate_mem_CO G₁ G₂] at ha
    simp only [seqDir, glue]
    split_ifs with hC2 hCI
    · exact xyUnit_xDir
    · exact G₂.dir_xy _ _ _ (Gad.notMem_CO_iff.2 ha)
    · exact G₁.dir_xy _ _ _ (fun hc => hC2 (seq_CO₁_mem G₁ G₂ _ hc))

end Seq

/-! ## One above the other -/

/-- The exponents of the lower block. -/
def splitL {k₁ k₂ : ℕ} (b : Byp (k₁ + k₂)) : Byp k₁ :=
  (fun i => b.1 (Fin.castAdd k₂ i), fun i => b.2 (Fin.castAdd k₂ i))

/-- The exponents of the upper block. -/
def splitR {k₁ k₂ : ℕ} (b : Byp (k₁ + k₂)) : Byp k₂ :=
  (fun i => b.1 (Fin.natAdd k₁ i), fun i => b.2 (Fin.natAdd k₁ i))

lemma joinB_split {k₁ k₂ : ℕ} (b : Byp (k₁ + k₂)) : joinB (splitL b) (splitR b) = b := by
  ext i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [joinB, splitL, splitR]

section Par

variable {k₁ k₂ : ℕ} {x₀ x₁ y₀ : ℤ} (G₁ : Gad k₁ x₀ x₁ y₀) (G₂ : Gad k₂ x₀ x₁ (y₀ + 2 * k₁))

lemma par_rows (a c : Site 2) (ha : a ∈ G₁.C) (hc : c ∈ G₂.C) : a 1 + 2 ≤ c 1 := by
  have := G₁.box a ha
  have := G₂.box c hc
  omega

lemma par_disj : Disjoint G₁.C G₂.C :=
  Finset.disjoint_left.2 fun a ha hc => by
    have := par_rows G₁ G₂ a a ha hc
    omega

lemma parGate_inp (j : Fin (k₁ + k₂)) :
    (((parGate G₁.g G₂.g (par_disj G₁ G₂)).inp j : (G₁.C ∪ G₂.C : Finset (Site 2))) : Site 2) =
      pos x₀ (y₀ + 2 * ((j : ℕ) : ℤ)) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [parGate, Function.Embedding.coeFn_mk, finSumFinEquiv_symm_apply_castAdd,
      Sum.elim_inl, Fin.val_castAdd]
    exact G₁.inp_pos i
  · simp only [parGate, Function.Embedding.coeFn_mk, finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inr, Fin.val_natAdd]
    rw [show ((inclR G₁.C G₂.C (G₂.g.inp i) : (G₁.C ∪ G₂.C : Finset (Site 2))) : Site 2) =
      ((G₂.g.inp i : G₂.C) : Site 2) from rfl, G₂.inp_pos]
    push_cast
    ring_nf

lemma parGate_out (j : Fin (k₁ + k₂)) :
    (((parGate G₁.g G₂.g (par_disj G₁ G₂)).out j : (G₁.C ∪ G₂.C : Finset (Site 2))) : Site 2) =
      pos x₁ (y₀ + 2 * ((j : ℕ) : ℤ)) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [parGate, Function.Embedding.coeFn_mk, finSumFinEquiv_symm_apply_castAdd,
      Sum.elim_inl, Fin.val_castAdd]
    exact G₁.out_pos i
  · simp only [parGate, Function.Embedding.coeFn_mk, finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inr, Fin.val_natAdd]
    rw [show ((inclR G₁.C G₂.C (G₂.g.out i) : (G₁.C ∪ G₂.C : Finset (Site 2))) : Site 2) =
      ((G₂.g.out i : G₂.C) : Site 2) from rfl, G₂.out_pos]
    push_cast
    ring_nf

lemma par_col (a : Site 2) (ha : a ∈ G₁.C ∪ G₂.C) (h : a 0 = x₁) :
    ∃ j : Fin (k₁ + k₂), a = pos x₁ (y₀ + 2 * ((j : ℕ) : ℤ)) := by
  rcases Finset.mem_union.1 ha with h1 | h2
  · obtain ⟨j, hj⟩ := G₁.right a h1 h
    exact ⟨Fin.castAdd k₂ j, by rw [hj, Fin.val_castAdd]⟩
  · obtain ⟨j, hj⟩ := G₂.right a h2 h
    exact ⟨Fin.natAdd k₁ j, by rw [hj, Fin.val_natAdd]; push_cast; ring_nf⟩

lemma parGate_mem_CO (a : (G₁.C ∪ G₂.C : Finset (Site 2))) :
    a ∈ (parGate G₁.g G₂.g (par_disj G₁ G₂)).CO ↔ (a : Site 2) 0 = x₁ := by
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    rw [parGate_out]
    rfl
  · intro h
    obtain ⟨j, hj⟩ := par_col G₁ G₂ a.1 a.2 h
    exact ⟨j, Subtype.ext ((parGate_out G₁ G₂ j).trans hj.symm)⟩

lemma par_not_in_first (a : (G₁.C ∪ G₂.C : Finset (Site 2))) (h : (a : Site 2) ∈ G₂.C) :
    a ∉ G₁.ord.map (inclL G₁.C G₂.C) := by
  intro ha
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 ha
  exact Finset.disjoint_left.1 (par_disj G₁ G₂) p.2 h

/-- **Two placed gate simulations one above the other** (item CLUSTER2DUNIV's `SideBySide`), the
logical qubits of the lower first. -/
def par (hSB : SideBySide) : Gad (k₁ + k₂) x₀ x₁ y₀ where
  C := G₁.C ∪ G₂.C
  g := parGate G₁.g G₂.g (par_disj G₁ G₂)
  syms := G₁.syms.map liftSymL ++ G₂.syms.map liftSymR
  steps s := (G₁.steps (s ∘ inclL G₁.C G₂.C)).map stepL ++ (G₂.steps (s ∘ inclR G₁.C G₂.C)).map stepR
  dir b s := glue (G₁.dir (splitL b) (s ∘ inclL G₁.C G₂.C)) (G₂.dir (splitR b) (s ∘ inclR G₁.C G₂.C))
  ord := G₁.ord.map (inclL G₁.C G₂.C) ++ G₂.ord.map (inclR G₁.C G₂.C)
  lt := G₁.lt
  box a ha := by
    rcases Finset.mem_union.1 ha with h | h
    · have := G₁.box a h
      push_cast
      omega
    · have := G₂.box a h
      push_cast
      omega
  inp_pos j := parGate_inp G₁ G₂ j
  out_pos j := parGate_out G₁ G₂ j
  left a ha h0 := by
    rcases Finset.mem_union.1 ha with h1 | h2
    · obtain ⟨j, hj⟩ := G₁.left a h1 h0
      exact ⟨Fin.castAdd k₂ j, by rw [hj, Fin.val_castAdd]⟩
    · obtain ⟨j, hj⟩ := G₂.left a h2 h0
      exact ⟨Fin.natAdd k₁ j, by rw [hj, Fin.val_natAdd]; push_cast; ring_nf⟩
  right a ha h0 := par_col G₁ G₂ a ha h0
  steps_fst s := by
    simp only [List.map_append, List.map_map]
    rw [← G₁.steps_fst (s ∘ inclL G₁.C G₂.C), ← G₂.steps_fst (s ∘ inclR G₁.C G₂.C), List.map_map,
      List.map_map]
    rfl
  steps_dep s s' h := by
    rw [G₁.steps_dep (s ∘ inclL G₁.C G₂.C) (s' ∘ inclL G₁.C G₂.C)
      (fun p hp => h _ (List.mem_append_left _ (List.mem_map_of_mem hp))),
      G₂.steps_dep (s ∘ inclR G₁.C G₂.C) (s' ∘ inclR G₁.C G₂.C)
      (fun p hp => h _ (List.mem_append_right _ (List.mem_map_of_mem hp)))]
  realizes b s := by
    have h := hSB 2 k₁ k₂ G₁.C G₂.C G₁.g G₂.g (par_disj G₁ G₂)
      (G₁.dir (splitL b) (s ∘ inclL G₁.C G₂.C)) (G₂.dir (splitR b) (s ∘ inclR G₁.C G₂.C))
      (s ∘ inclL G₁.C G₂.C) (s ∘ inclR G₁.C G₂.C)
      (stepsOp (G₁.steps (s ∘ inclL G₁.C G₂.C)) (splitL b))
      (stepsOp (G₂.steps (s ∘ inclR G₁.C G₂.C)) (splitR b))
      (fun a ha c hc => by
        have := par_rows G₁ G₂ a c ha hc
        rw [mem_gamma2, mem_gamma2]
        simp only [Pi.sub_apply]
        omega)
      (G₁.realizes _ _) (G₂.realizes _ _)
    rwa [glue_restrict, ← (stepsOp_join _ _ _ _).1, joinB_split] at h
  ord_nodup := by
    refine List.nodup_append.2 ⟨G₁.ord_nodup.map (inclL G₁.C G₂.C).injective,
      G₂.ord_nodup.map (inclR G₁.C G₂.C).injective, ?_⟩
    intro a ha c hc hac
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hc
    exact par_not_in_first G₁ G₂ _ q.2 (hac ▸ ha)
  ord_mem a := by
    rw [parGate_mem_CO G₁ G₂]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact Gad.notMem_CO_iff.1 ((G₁.ord_mem p).1 hp)
      · exact Gad.notMem_CO_iff.1 ((G₂.ord_mem q).1 hq)
    · intro h
      by_cases hC2 : (a : Site 2) ∈ G₂.C
      · exact Or.inr ⟨⟨a.1, hC2⟩, (G₂.ord_mem _).2 (Gad.notMem_CO_iff.2 h), rfl⟩
      · have hC1 : (a : Site 2) ∈ G₁.C := (Finset.mem_union.1 a.2).resolve_right hC2
        exact Or.inl ⟨⟨a.1, hC1⟩, (G₁.ord_mem _).2 (Gad.notMem_CO_iff.2 h), rfl⟩
  adaptive b s s' a h := by
    simp only [glue]
    split_ifs with hC2
    · apply G₂.adaptive
      intro q hq
      have e : inclR G₁.C G₂.C ⟨a.1, hC2⟩ = a := rfl
      have hq' := earlier_map (inclR G₁.C G₂.C).injective hq
      rw [e] at hq'
      exact h _ (earlier_append_right (par_not_in_first G₁ G₂ _ q.2)
        (par_not_in_first G₁ G₂ a hC2) hq')
    · apply G₁.adaptive
      intro p hp
      have e : inclL G₁.C G₂.C ⟨a.1, (Finset.mem_union.1 a.2).resolve_right hC2⟩ = a := rfl
      have hp' := earlier_map (inclL G₁.C G₂.C).injective hp
      rw [e] at hp'
      exact h _ (earlier_append_left hp')
  dir_xy b s a ha := by
    rw [parGate_mem_CO G₁ G₂] at ha
    simp only [glue]
    split_ifs with hC2
    · exact G₂.dir_xy _ _ _ (Gad.notMem_CO_iff.2 ha)
    · exact G₁.dir_xy _ _ _ (Gad.notMem_CO_iff.2 ha)

end Par

end

end QCertBench.CLUSTERLAYOUT
