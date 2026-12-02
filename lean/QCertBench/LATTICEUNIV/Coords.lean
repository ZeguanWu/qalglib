import QCertBench.LATTICEUNIV.Layer

/-!
# LATTICEUNIV: coordinates of the patches

The adjacency of the lattices as conditions on coordinate differences (`triAdj_iff`, `hexAdj_iff`, `sqAdj_iff`), the
patch coordinates as injective maps with explicit ranges (`blockCoord`, `hexCoord`, `kagCoord`), and counting a
filter of a listed `Finset` (`countP_toList`).
-/

namespace QCertBench.LATTICEUNIV

open QCertBench.CIRCUIT QCertBench.VREG

noncomputable section

/-! ## Adjacency -/

/-- The triangular lattice: `q − p ∈ {±(1, 0), ±(0, 1), ±(1, −1)}`. -/
lemma triAdj_iff (p q : ℤ × ℤ) :
    triLattice.Adj p q ↔
      (q.1 - p.1 = 1 ∧ q.2 - p.2 = 0) ∨ (q.1 - p.1 = -1 ∧ q.2 - p.2 = 0) ∨
      (q.1 - p.1 = 0 ∧ q.2 - p.2 = 1) ∨ (q.1 - p.1 = 0 ∧ q.2 - p.2 = -1) ∨
      (q.1 - p.1 = 1 ∧ q.2 - p.2 = -1) ∨ (q.1 - p.1 = -1 ∧ q.2 - p.2 = 1) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [triLattice, SimpleGraph.fromRel_adj, ne_eq, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  omega

/-- The hexagonal lattice: `A(r) ~ B(p)` iff `p − r ∈ {(0, 0), (1, 0), (0, 1)}`. -/
lemma hexAdj_iff (x y : Fin 2 × ℤ × ℤ) :
    hexLattice.Adj x y ↔
      (x.1 = 0 ∧ y.1 = 1 ∧ ((y.2.1 - x.2.1 = 0 ∧ y.2.2 - x.2.2 = 0) ∨ (y.2.1 - x.2.1 = 1 ∧ y.2.2 - x.2.2 = 0) ∨
        (y.2.1 - x.2.1 = 0 ∧ y.2.2 - x.2.2 = 1))) ∨
      (y.1 = 0 ∧ x.1 = 1 ∧ ((x.2.1 - y.2.1 = 0 ∧ x.2.2 - y.2.2 = 0) ∨ (x.2.1 - y.2.1 = 1 ∧ x.2.2 - y.2.2 = 0) ∨
        (x.2.1 - y.2.1 = 0 ∧ x.2.2 - y.2.2 = 1))) := by
  obtain ⟨s, p1, p2⟩ := x
  obtain ⟨t, q1, q2⟩ := y
  simp only [hexLattice, SimpleGraph.fromRel_adj, ne_eq, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨fun hst => ?_, h⟩
    have hst1 := hst.1
    rcases h with ⟨hs, ht, -⟩ | ⟨ht, hs, -⟩
    · rw [hs, ht] at hst1
      exact absurd hst1 (by decide)
    · rw [hs, ht] at hst1
      exact absurd hst1 (by decide)

/-- The square lattice (item CLUSTER's `ℤ²`): `b − a ∈ {±(1, 0), ±(0, 1)}`. -/
lemma sqAdj_iff (a b : ℤ) (c d' : ℤ) :
    (CLUSTER.lattice 2).Adj ![a, b] ![c, d'] ↔
      (c - a = 1 ∧ d' - b = 0) ∨ (c - a = -1 ∧ d' - b = 0) ∨ (c - a = 0 ∧ d' - b = 1) ∨
        (c - a = 0 ∧ d' - b = -1) := by
  simp only [CLUSTER.lattice, CLUSTER.gamma, SimpleGraph.fromRel_adj, ne_eq, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨-, ⟨i, hi⟩ | ⟨i, hi⟩⟩ <;> fin_cases i
    · have h0 := congrFun hi 0; have h1 := congrFun hi 1; simp at h0 h1; omega
    · have h0 := congrFun hi 0; have h1 := congrFun hi 1; simp at h0 h1; omega
    · have h0 := congrFun hi 0; have h1 := congrFun hi 1; simp at h0 h1; omega
    · have h0 := congrFun hi 0; have h1 := congrFun hi 1; simp at h0 h1; omega
  · intro h
    refine ⟨fun he => ?_, ?_⟩
    · have h0 := congrFun he 0; have h1 := congrFun he 1; simp at h0 h1; omega
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨0, funext fun j => by fin_cases j <;> simp <;> omega⟩
      · exact Or.inr ⟨0, funext fun j => by fin_cases j <;> simp <;> omega⟩
      · exact Or.inl ⟨1, funext fun j => by fin_cases j <;> simp <;> omega⟩
      · exact Or.inr ⟨1, funext fun j => by fin_cases j <;> simp <;> omega⟩

/-! ## The block -/

lemma blockCoord_fst_bounds (d : ℕ) (k : Fin (d * d)) : 0 ≤ (blockCoord d k).1 ∧ (blockCoord d k).1 < d := by
  simp only [blockCoord]
  exact ⟨by positivity, by exact_mod_cast (finProdFinEquiv.symm k).1.2⟩

lemma blockCoord_snd_bounds (d : ℕ) (k : Fin (d * d)) : 0 ≤ (blockCoord d k).2 ∧ (blockCoord d k).2 < d := by
  simp only [blockCoord]
  exact ⟨by positivity, by exact_mod_cast (finProdFinEquiv.symm k).2.2⟩

lemma blockCoord_injective (d : ℕ) : Function.Injective (blockCoord d) := by
  intro k k' h
  simp only [blockCoord, Prod.mk.injEq, Nat.cast_inj] at h
  exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

/-- The block site with coordinates `(i, j)`, `0 ≤ i, j < d`. -/
def blockIdx (d : ℕ) (i j : ℤ) (hi : 0 ≤ i ∧ i < d) (hj : 0 ≤ j ∧ j < d) : Fin (d * d) :=
  finProdFinEquiv (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)

lemma blockCoord_blockIdx (d : ℕ) (i j : ℤ) (hi : 0 ≤ i ∧ i < d) (hj : 0 ≤ j ∧ j < d) :
    blockCoord d (blockIdx d i j hi hj) = (i, j) := by
  simp only [blockCoord, blockIdx, Equiv.symm_apply_apply, Prod.mk.injEq]
  omega

lemma exists_blockCoord (d : ℕ) (p : ℤ × ℤ) (h1 : 0 ≤ p.1 ∧ p.1 < d) (h2 : 0 ≤ p.2 ∧ p.2 < d) :
    ∃ k, blockCoord d k = p :=
  ⟨blockIdx d p.1 p.2 h1 h2, blockCoord_blockIdx d p.1 p.2 h1 h2⟩

/-! ## The hexagonal patch -/

lemma hexCoord_injective (d : ℕ) : Function.Injective (hexCoord d) := by
  intro k k' h
  simp only [hexCoord, Prod.mk.injEq] at h
  exact finProdFinEquiv.symm.injective (Prod.ext h.1 (blockCoord_injective d h.2))

/-- The hexagonal patch site of sublattice `s` at the block site `k`. -/
def hexIdx (d : ℕ) (s : Fin 2) (k : Fin (d * d)) : Fin (2 * (d * d)) := finProdFinEquiv (s, k)

lemma hexCoord_hexIdx (d : ℕ) (s : Fin 2) (k : Fin (d * d)) : hexCoord d (hexIdx d s k) = (s, blockCoord d k) := by
  simp [hexCoord, hexIdx]

lemma hexIdx_injective (d : ℕ) (s : Fin 2) : Function.Injective (hexIdx d s) := fun _ _ h =>
  (Prod.ext_iff.1 (finProdFinEquiv.injective h)).2

lemma eq_hexIdx (d : ℕ) (k : Fin (2 * (d * d))) :
    k = hexIdx d (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp only [hexIdx, Prod.mk.eta, Equiv.apply_symm_apply]

/-! ## The Kagome patch -/

/-- `kagCoord` on the pair (label, cell). -/
def kagF (d : ℕ) (q : Fin 3 × Fin (d * d)) : ℤ × ℤ :=
  (2 * (blockCoord d q.2).1 + if q.1 = 1 then 1 else 0, 2 * (blockCoord d q.2).2 + if q.1 = 2 then 1 else 0)

lemma kagCoord_eq (d : ℕ) (k : Fin (3 * (d * d))) : kagCoord d k = kagF d (finProdFinEquiv.symm k) := rfl

lemma kagF_injective (d : ℕ) : Function.Injective (kagF d) := by
  rintro ⟨c, b⟩ ⟨c', b'⟩ h
  simp only [kagF, Prod.mk.injEq] at h
  have hc : c = c' := by
    fin_cases c <;> fin_cases c' <;> simp at h <;> omega
  subst hc
  have hb : b = b' := by
    refine blockCoord_injective d (Prod.ext ?_ ?_) <;> omega
  rw [hb]

lemma kagCoord_injective (d : ℕ) : Function.Injective (kagCoord d) := fun _ _ h =>
  finProdFinEquiv.symm.injective (kagF_injective d h)

lemma kagF_bounds (d : ℕ) (q : Fin 3 × Fin (d * d)) :
    0 ≤ (kagF d q).1 ∧ (kagF d q).1 < 2 * d ∧ 0 ≤ (kagF d q).2 ∧ (kagF d q).2 < 2 * d ∧
      ¬ (Odd (kagF d q).1 ∧ Odd (kagF d q).2) := by
  obtain ⟨c, b⟩ := q
  have h1 := blockCoord_fst_bounds d b
  have h2 := blockCoord_snd_bounds d b
  have key : (0 ≤ (if c = 1 then (1 : ℤ) else 0) ∧ (if c = 1 then (1 : ℤ) else 0) ≤ 1) ∧
      (0 ≤ (if c = 2 then (1 : ℤ) else 0) ∧ (if c = 2 then (1 : ℤ) else 0) ≤ 1) ∧
      ¬ ((if c = 1 then (1 : ℤ) else 0) = 1 ∧ (if c = 2 then (1 : ℤ) else 0) = 1) := by
    fin_cases c <;> simp
  simp only [kagF, Int.odd_iff]
  omega

lemma kagCoord_bounds (d : ℕ) (k : Fin (3 * (d * d))) :
    0 ≤ (kagCoord d k).1 ∧ (kagCoord d k).1 < 2 * d ∧ 0 ≤ (kagCoord d k).2 ∧ (kagCoord d k).2 < 2 * d ∧
      ¬ (Odd (kagCoord d k).1 ∧ Odd (kagCoord d k).2) := by
  rw [kagCoord_eq]
  exact kagF_bounds d _

lemma exists_kagCoord (d : ℕ) (p : ℤ × ℤ) (h1 : 0 ≤ p.1 ∧ p.1 < 2 * d) (h2 : 0 ≤ p.2 ∧ p.2 < 2 * d)
    (h3 : ¬ (Odd p.1 ∧ Odd p.2)) : ∃ k, kagCoord d k = p := by
  have hb1 : 0 ≤ p.1 / 2 ∧ p.1 / 2 < d := by omega
  have hb2 : 0 ≤ p.2 / 2 ∧ p.2 / 2 < d := by omega
  have hbc := blockCoord_blockIdx d (p.1 / 2) (p.2 / 2) hb1 hb2
  set b := blockIdx d (p.1 / 2) (p.2 / 2) hb1 hb2
  have key : ∀ c : Fin 3, kagCoord d (finProdFinEquiv (c, b)) = kagF d (c, b) := fun c => by
    rw [kagCoord_eq, Equiv.symm_apply_apply]
  rcases Int.emod_two_eq_zero_or_one p.1 with ha | ha <;> rcases Int.emod_two_eq_zero_or_one p.2 with hb | hb
  · refine ⟨finProdFinEquiv (0, b), ?_⟩
    rw [key]
    ext <;> simp [kagF, hbc] <;> omega
  · refine ⟨finProdFinEquiv (2, b), ?_⟩
    rw [key]
    ext <;> simp [kagF, hbc] <;> omega
  · refine ⟨finProdFinEquiv (1, b), ?_⟩
    rw [key]
    ext <;> simp [kagF, hbc] <;> omega
  · exact absurd ⟨Int.odd_iff.2 ha, Int.odd_iff.2 hb⟩ h3

/-! ## Counting -/

lemma countP_toList {V : Type} (F : Finset V) (p : V → Prop) [DecidablePred p] :
    F.toList.countP (fun x => decide (p x)) = (F.filter p).card := by
  rw [← Multiset.coe_countP, Finset.coe_toList, Multiset.countP_eq_card_filter]
  rfl

end

end QCertBench.LATTICEUNIV
