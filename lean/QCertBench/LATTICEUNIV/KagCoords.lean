import QCertBench.LATTICEUNIV.TriKag

/-!
# LATTICEUNIV: the colouring of Fig. 2(c) and the Kagome → square graph rules

Fig. 2(c), read site by site on an 800-dpi render of VDMB07 p. 32 (and the same picture, VMDB06 Fig. 1): on the
Kagome lattice (the triangular lattice without the sites with both coordinates odd), with `κ(i, j) = (3i − j) mod 8`,
* **red** (label 1, `σ_y` first): both coordinates even (`isRed`);
* **green** (label 2, `σ_y` second): `i + j` odd and `κ ∈ {1, 5}` (`isGreen`);
* **cyan** (label 3, `σ_z` last): `i + j` odd and `κ = 3`;
* **unmarked** (kept): `i + j` odd and `κ = 7` (`isKept`), the sites `outSite m n = (3, 2) + m(3, 1) + n(1, 3)`.

The rules, in coordinates:
* `red_adj_iff`: a site with `i + j` odd has exactly two red neighbours, `reds2`: `(i ± 1, j)` if `i` is odd, and
  `(i, j ± 1)` if `i` is even.
* `step1_iff`: after `σ_y` on the red sites, two sites `x ≠ y` with `i + j` odd are adjacent (`step1`: adjacent,
  exclusive or, an odd number of common red neighbours) iff `y − x` is `±(2, 0)` or `±(1, 1)` (`i` odd at `x`), or
  `±(0, 2)` or `±(1, 1)` (`i` even at `x`).
* `green_step1_iff`: a kept site `u` is adjacent after the first step to exactly the four green sites `greens4 u`.
* `greens_indep`, `kept_not_step1`: two green sites, or two kept sites, are not adjacent after the first step.
* `odd_common_greens_iff`: two kept sites `u ≠ v` have an odd number of common green neighbours iff
  `v − u ∈ {±(3, 1), ±(1, 3)}`, the square lattice of Fig. 2(d).
-/

namespace QCertBench.LATTICEUNIV

noncomputable section

/-! ## The colouring -/

/-- Red (Fig. 2(c), label 1): both coordinates even. -/
def isRed (p : ℤ × ℤ) : Prop := p.1 % 2 = 0 ∧ p.2 % 2 = 0

/-- Green (Fig. 2(c), label 2): `i + j` odd and `κ = 3i − j ≡ 1` or `5 (mod 8)`. -/
def isGreen (p : ℤ × ℤ) : Prop := (p.1 + p.2) % 2 = 1 ∧ ((3 * p.1 - p.2) % 8 = 1 ∨ (3 * p.1 - p.2) % 8 = 5)

/-- Kept (Fig. 2(c), unmarked): `i + j` odd and `κ ≡ 7 (mod 8)`. -/
def isKept (p : ℤ × ℤ) : Prop := (p.1 + p.2) % 2 = 1 ∧ (3 * p.1 - p.2) % 8 = 7

instance : DecidablePred isRed := fun p => by unfold isRed; infer_instance
instance : DecidablePred isGreen := fun p => by unfold isGreen; infer_instance
instance : DecidablePred isKept := fun p => by unfold isKept; infer_instance

/-- The two red neighbours of a site with `i + j` odd. -/
def reds2 (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  if x.1 % 2 = 1 then {(x.1 + 1, x.2), (x.1 - 1, x.2)} else {(x.1, x.2 + 1), (x.1, x.2 - 1)}

/-- The four green neighbours, after the first step, of a kept site. -/
def greens4 (u : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  if u.1 % 2 = 1 then {(u.1 + 2, u.2), (u.1 - 2, u.2), (u.1 + 1, u.2 + 1), (u.1 - 1, u.2 - 1)}
  else {(u.1, u.2 + 2), (u.1, u.2 - 2), (u.1 + 1, u.2 + 1), (u.1 - 1, u.2 - 1)}

/-- **Adjacency after `σ_y` on the red sites** (VDMB07 Fig. 2(c), step 1): adjacent, exclusive or, an odd number of
common red neighbours (the red neighbours of `x` adjacent to `y`). -/
def step1 (x y : ℤ × ℤ) : Prop :=
  Xor (triLattice.Adj x y) (Odd ((reds2 x).filter fun r => triLattice.Adj r y).card)

/-- The neighbours of the square lattice of Fig. 2(d): `v − u ∈ {±(3, 1), ±(1, 3)}`. -/
def sqOff (u v : ℤ × ℤ) : Prop :=
  (v.1 - u.1 = 3 ∧ v.2 - u.2 = 1) ∨ (v.1 - u.1 = -3 ∧ v.2 - u.2 = -1) ∨
    (v.1 - u.1 = 1 ∧ v.2 - u.2 = 3) ∨ (v.1 - u.1 = -1 ∧ v.2 - u.2 = -3)

/-! ## Counting over small sets -/

lemma card_filter_pair {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) (P : α → Prop) [DecidablePred P] :
    (({a, b} : Finset α).filter P).card = (if P a then 1 else 0) + (if P b then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_pair hab]

lemma card_filter_four {α : Type*} [DecidableEq α] (a b c e : α) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e)
    (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) (P : α → Prop) [DecidablePred P] :
    (({a, b, c, e} : Finset α).filter P).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) + (if P c then 1 else 0) + (if P e then 1 else 0) := by
  rw [Finset.card_filter, Finset.sum_insert (by simp [hab, hac, hae]), Finset.sum_insert (by simp [hbc, hbe]),
    Finset.sum_pair hce]
  ring

/-! ## The rules -/

/-- **The red neighbours** of a site with `i + j` odd are `reds2`. -/
lemma red_adj_iff (x r : ℤ × ℤ) (hx : (x.1 + x.2) % 2 = 1) :
    isRed r ∧ triLattice.Adj r x ↔ r ∈ reds2 x := by
  rw [triAdj_iff, isRed, reds2]
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    omega

lemma reds2_isRed (x r : ℤ × ℤ) (hx : (x.1 + x.2) % 2 = 1) (hr : r ∈ reds2 x) : isRed r :=
  ((red_adj_iff x r hx).2 hr).1

/-- The adjacency after the first step, in coordinates (`i + j` odd at `x` and `y`, `x ≠ y`). -/
def step1Off (x y : ℤ × ℤ) : Prop :=
  if x.1 % 2 = 1 then
    (y.1 - x.1 = 2 ∧ y.2 - x.2 = 0) ∨ (y.1 - x.1 = -2 ∧ y.2 - x.2 = 0) ∨
      (y.1 - x.1 = 1 ∧ y.2 - x.2 = 1) ∨ (y.1 - x.1 = -1 ∧ y.2 - x.2 = -1)
  else
    (y.1 - x.1 = 0 ∧ y.2 - x.2 = 2) ∨ (y.1 - x.1 = 0 ∧ y.2 - x.2 = -2) ∨
      (y.1 - x.1 = 1 ∧ y.2 - x.2 = 1) ∨ (y.1 - x.1 = -1 ∧ y.2 - x.2 = -1)

lemma odd_ite_add (p q : Prop) [Decidable p] [Decidable q] :
    Odd ((if p then 1 else 0) + (if q then 1 else 0) : ℕ) ↔ ¬ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- The six neighbours of the triangular lattice, as offsets. -/
def T6 (a b : ℤ) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)

instance (a b : ℤ) : Decidable (T6 a b) := by unfold T6; infer_instance

lemma triAdj_T6 (p q : ℤ × ℤ) : triLattice.Adj p q ↔ T6 (q.1 - p.1) (q.2 - p.2) := triAdj_iff p q

/-- The first step at a site with `i` odd, in the offset `(a, b) = y − x`. -/
lemma core_step1_O (a b : ℤ) (hab : (a + b) % 2 = 0) (hne : a ≠ 0 ∨ b ≠ 0) :
    Xor (T6 a b) (¬ (T6 (a - 1) b ↔ T6 (a + 1) b)) ↔
      (a = 2 ∧ b = 0) ∨ (a = -2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  unfold Xor
  by_cases hbox : -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ b ∧ b ≤ 2
  · obtain ⟨h1, h2, h3, h4⟩ := hbox
    revert hab hne
    interval_cases a <;> interval_cases b <;> decide
  · have e1 : ¬ T6 a b := by unfold T6; omega
    have e2 : ¬ T6 (a - 1) b := by unfold T6; omega
    have e3 : ¬ T6 (a + 1) b := by unfold T6; omega
    simp only [e1, e2, e3, iff_self, not_true_eq_false, false_and, or_self, false_iff]
    omega

/-- The first step at a site with `i` even, in the offset `(a, b) = y − x`. -/
lemma core_step1_H (a b : ℤ) (hab : (a + b) % 2 = 0) (hne : a ≠ 0 ∨ b ≠ 0) :
    Xor (T6 a b) (¬ (T6 a (b - 1) ↔ T6 a (b + 1))) ↔
      (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = -2) ∨ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  unfold Xor
  by_cases hbox : -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ b ∧ b ≤ 2
  · obtain ⟨h1, h2, h3, h4⟩ := hbox
    revert hab hne
    interval_cases a <;> interval_cases b <;> decide
  · have e1 : ¬ T6 a b := by unfold T6; omega
    have e2 : ¬ T6 a (b - 1) := by unfold T6; omega
    have e3 : ¬ T6 a (b + 1) := by unfold T6; omega
    simp only [e1, e2, e3, iff_self, not_true_eq_false, false_and, or_self, false_iff]
    omega

/-- **The first step in coordinates**: for `x ≠ y` with `i + j` odd, `step1 x y ↔ step1Off x y`. -/
lemma step1_iff (x y : ℤ × ℤ) (hx : (x.1 + x.2) % 2 = 1) (hy : (y.1 + y.2) % 2 = 1) (hxy : x ≠ y) :
    step1 x y ↔ step1Off x y := by
  have hab : ((y.1 - x.1) + (y.2 - x.2)) % 2 = 0 := by omega
  have hne : y.1 - x.1 ≠ 0 ∨ y.2 - x.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hxy (Prod.ext (by omega) (by omega))
  rw [step1, step1Off, reds2]
  split_ifs with h
  · rw [card_filter_pair _ _ (by simp only [ne_eq, Prod.mk.injEq]; omega), odd_ite_add, triAdj_T6, triAdj_T6,
      triAdj_T6]
    simp only
    rw [show y.1 - (x.1 + 1) = (y.1 - x.1) - 1 by ring, show y.1 - (x.1 - 1) = (y.1 - x.1) + 1 by ring]
    exact core_step1_O _ _ hab hne
  · rw [card_filter_pair _ _ (by simp only [ne_eq, Prod.mk.injEq]; omega), odd_ite_add, triAdj_T6, triAdj_T6,
      triAdj_T6]
    simp only
    rw [show y.2 - (x.2 + 1) = (y.2 - x.2) - 1 by ring, show y.2 - (x.2 - 1) = (y.2 - x.2) + 1 by ring]
    exact core_step1_H _ _ hab hne

/-- **A kept site's neighbours after the first step** among the green sites are `greens4`. -/
lemma green_step1_iff (g u : ℤ × ℤ) (hg : isGreen g) (hu : isKept u) : step1 g u ↔ g ∈ greens4 u := by
  have hgu : g ≠ u := by
    rintro rfl
    unfold isGreen isKept at *
    omega
  rw [step1_iff g u hg.1 hu.1 hgu, step1Off, greens4]
  clear hg hu hgu
  split_ifs with h1 h2 h2 <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] <;> omega

lemma greens4_isGreen (u g : ℤ × ℤ) (hu : isKept u) (hg : g ∈ greens4 u) : isGreen g := by
  unfold greens4 at hg
  unfold isGreen
  unfold isKept at hu
  split_ifs at hg <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hg <;> omega

/-- **Green sites are not adjacent after the first step.** -/
lemma greens_indep (g g' : ℤ × ℤ) (hg : isGreen g) (hg' : isGreen g') (hne : g ≠ g') : ¬ step1 g g' := by
  rw [step1_iff g g' hg.1 hg'.1 hne, step1Off]
  unfold isGreen at *
  split_ifs <;> omega

/-- **Kept sites are not adjacent after the first step.** -/
lemma kept_not_step1 (u v : ℤ × ℤ) (hu : isKept u) (hv : isKept v) (hne : u ≠ v) : ¬ step1 u v := by
  rw [step1_iff u v hu.1 hv.1 hne, step1Off]
  unfold isKept at *
  split_ifs <;> omega

/-- The offsets of `greens4` at a site with `i` odd. -/
def OffO (p q : ℤ) : Prop := (p = 2 ∧ q = 0) ∨ (p = -2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1)

/-- The offsets of `greens4` at a site with `i` even. -/
def OffH (p q : ℤ) : Prop := (p = 0 ∧ q = 2) ∨ (p = 0 ∧ q = -2) ∨ (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1)

/-- The offsets of the square lattice of Fig. 2(d). -/
def SqAB (a b : ℤ) : Prop := (a = 3 ∧ b = 1) ∨ (a = -3 ∧ b = -1) ∨ (a = 1 ∧ b = 3) ∨ (a = -1 ∧ b = -3)

instance (p q : ℤ) : Decidable (OffO p q) := by unfold OffO; infer_instance
instance (p q : ℤ) : Decidable (OffH p q) := by unfold OffH; infer_instance
instance (a b : ℤ) : Decidable (SqAB a b) := by unfold SqAB; infer_instance

lemma mem_greens4 (v g : ℤ × ℤ) :
    g ∈ greens4 v ↔ if v.1 % 2 = 1 then OffO (g.1 - v.1) (g.2 - v.2) else OffH (g.1 - v.1) (g.2 - v.2) := by
  unfold greens4 OffO OffH
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] <;> omega

/-- `u` with `i` odd, `v` with `i` odd. -/
lemma core_greens_OO (a b : ℤ) (h8 : (3 * a - b) % 8 = 0) (hpar : a % 2 = 0) (hne : a ≠ 0 ∨ b ≠ 0) :
    Odd ((if OffO (2 - a) (0 - b) then 1 else 0) + (if OffO (-2 - a) (0 - b) then 1 else 0) +
      (if OffO (1 - a) (1 - b) then 1 else 0) + (if OffO (-1 - a) (-1 - b) then 1 else 0) : ℕ) ↔ SqAB a b := by
  rw [Nat.odd_iff]
  by_cases hbox : -4 ≤ a ∧ a ≤ 4 ∧ -4 ≤ b ∧ b ≤ 4
  · obtain ⟨h1, h2, h3, h4⟩ := hbox
    revert h8 hpar hne
    interval_cases a <;> interval_cases b <;> decide
  · have e1 : ¬ OffO (2 - a) (0 - b) := by unfold OffO; omega
    have e2 : ¬ OffO (-2 - a) (0 - b) := by unfold OffO; omega
    have e3 : ¬ OffO (1 - a) (1 - b) := by unfold OffO; omega
    have e4 : ¬ OffO (-1 - a) (-1 - b) := by unfold OffO; omega
    have e5 : ¬ SqAB a b := by unfold SqAB; omega
    simp only [e1, e2, e3, e4, e5, ↓reduceIte]
    decide

/-- `u` with `i` odd, `v` with `i` even. -/
lemma core_greens_OH (a b : ℤ) (h8 : (3 * a - b) % 8 = 0) (hpar : a % 2 = 1) (hne : a ≠ 0 ∨ b ≠ 0) :
    Odd ((if OffH (2 - a) (0 - b) then 1 else 0) + (if OffH (-2 - a) (0 - b) then 1 else 0) +
      (if OffH (1 - a) (1 - b) then 1 else 0) + (if OffH (-1 - a) (-1 - b) then 1 else 0) : ℕ) ↔ SqAB a b := by
  rw [Nat.odd_iff]
  by_cases hbox : -4 ≤ a ∧ a ≤ 4 ∧ -4 ≤ b ∧ b ≤ 4
  · obtain ⟨h1, h2, h3, h4⟩ := hbox
    revert h8 hpar hne
    interval_cases a <;> interval_cases b <;> decide
  · have e1 : ¬ OffH (2 - a) (0 - b) := by unfold OffH; omega
    have e2 : ¬ OffH (-2 - a) (0 - b) := by unfold OffH; omega
    have e3 : ¬ OffH (1 - a) (1 - b) := by unfold OffH; omega
    have e4 : ¬ OffH (-1 - a) (-1 - b) := by unfold OffH; omega
    have e5 : ¬ SqAB a b := by unfold SqAB; omega
    simp only [e1, e2, e3, e4, e5, ↓reduceIte]
    decide

/-- `u` with `i` even, `v` with `i` odd. -/
lemma core_greens_HO (a b : ℤ) (h8 : (3 * a - b) % 8 = 0) (hpar : a % 2 = 1) (hne : a ≠ 0 ∨ b ≠ 0) :
    Odd ((if OffO (0 - a) (2 - b) then 1 else 0) + (if OffO (0 - a) (-2 - b) then 1 else 0) +
      (if OffO (1 - a) (1 - b) then 1 else 0) + (if OffO (-1 - a) (-1 - b) then 1 else 0) : ℕ) ↔ SqAB a b := by
  rw [Nat.odd_iff]
  by_cases hbox : -4 ≤ a ∧ a ≤ 4 ∧ -4 ≤ b ∧ b ≤ 4
  · obtain ⟨h1, h2, h3, h4⟩ := hbox
    revert h8 hpar hne
    interval_cases a <;> interval_cases b <;> decide
  · have e1 : ¬ OffO (0 - a) (2 - b) := by unfold OffO; omega
    have e2 : ¬ OffO (0 - a) (-2 - b) := by unfold OffO; omega
    have e3 : ¬ OffO (1 - a) (1 - b) := by unfold OffO; omega
    have e4 : ¬ OffO (-1 - a) (-1 - b) := by unfold OffO; omega
    have e5 : ¬ SqAB a b := by unfold SqAB; omega
    simp only [e1, e2, e3, e4, e5, ↓reduceIte]
    decide

/-- `u` with `i` even, `v` with `i` even. -/
lemma core_greens_HH (a b : ℤ) (h8 : (3 * a - b) % 8 = 0) (hpar : a % 2 = 0) (hne : a ≠ 0 ∨ b ≠ 0) :
    Odd ((if OffH (0 - a) (2 - b) then 1 else 0) + (if OffH (0 - a) (-2 - b) then 1 else 0) +
      (if OffH (1 - a) (1 - b) then 1 else 0) + (if OffH (-1 - a) (-1 - b) then 1 else 0) : ℕ) ↔ SqAB a b := by
  rw [Nat.odd_iff]
  by_cases hbox : -4 ≤ a ∧ a ≤ 4 ∧ -4 ≤ b ∧ b ≤ 4
  · obtain ⟨h1, h2, h3, h4⟩ := hbox
    revert h8 hpar hne
    interval_cases a <;> interval_cases b <;> decide
  · have e1 : ¬ OffH (0 - a) (2 - b) := by unfold OffH; omega
    have e2 : ¬ OffH (0 - a) (-2 - b) := by unfold OffH; omega
    have e3 : ¬ OffH (1 - a) (1 - b) := by unfold OffH; omega
    have e4 : ¬ OffH (-1 - a) (-1 - b) := by unfold OffH; omega
    have e5 : ¬ SqAB a b := by unfold SqAB; omega
    simp only [e1, e2, e3, e4, e5, ↓reduceIte]
    decide

/-- **The common green neighbours** of two kept sites `u ≠ v`: an odd number iff `v − u ∈ {±(3, 1), ±(1, 3)}`. -/
lemma odd_common_greens_iff (u v : ℤ × ℤ) (hu : isKept u) (hv : isKept v) (hne : u ≠ v) :
    Odd ((greens4 u).filter fun g => g ∈ greens4 v).card ↔ sqOff u v := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  unfold isKept at hu hv
  simp only at hu hv
  have h8 : (3 * (v1 - u1) - (v2 - u2)) % 8 = 0 := by omega
  have hne' : v1 - u1 ≠ 0 ∨ v2 - u2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
  have hsq : sqOff (u1, u2) (v1, v2) ↔ SqAB (v1 - u1) (v2 - u2) := Iff.rfl
  rw [hsq]
  have e1 : ∀ c : ℤ, u1 + c - v1 = c - (v1 - u1) := fun c => by ring
  have e2 : ∀ c : ℤ, u2 + c - v2 = c - (v2 - u2) := fun c => by ring
  by_cases hu1 : u1 % 2 = 1
  · have hg : greens4 (u1, u2) =
        {(u1 + 2, u2 + 0), (u1 + -2, u2 + 0), (u1 + 1, u2 + 1), (u1 + -1, u2 + -1)} := by
      simp only [greens4, hu1, ite_true, add_zero]
      congr 2
    rw [hg, card_filter_four _ _ _ _ (by simp only [ne_eq, Prod.mk.injEq]; omega)
      (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)
      (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)
      (by simp only [ne_eq, Prod.mk.injEq]; omega)]
    simp only [mem_greens4, e1, e2]
    by_cases hv1 : v1 % 2 = 1
    · simp only [hv1, ite_true]
      exact core_greens_OO _ _ h8 (by omega) hne'
    · simp only [hv1, ite_false]
      exact core_greens_OH _ _ h8 (by omega) hne'
  · have hg : greens4 (u1, u2) =
        {(u1 + 0, u2 + 2), (u1 + 0, u2 + -2), (u1 + 1, u2 + 1), (u1 + -1, u2 + -1)} := by
      simp only [greens4, hu1, ite_false, add_zero]
      congr 2
    rw [hg, card_filter_four _ _ _ _ (by simp only [ne_eq, Prod.mk.injEq]; omega)
      (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)
      (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega)
      (by simp only [ne_eq, Prod.mk.injEq]; omega)]
    simp only [mem_greens4, e1, e2]
    by_cases hv1 : v1 % 2 = 1
    · simp only [hv1, ite_true]
      exact core_greens_HO _ _ h8 (by omega) hne'
    · simp only [hv1, ite_false]
      exact core_greens_HH _ _ h8 (by omega) hne'

/-! ## The output sites -/

lemma outSite_isKept (m n : ℤ) : isKept (outSite m n) := by
  unfold isKept outSite
  simp only
  omega

/-- Two output sites are neighbours of Fig. 2(d) iff their labels are neighbours of the square lattice. -/
lemma sqOff_outSite (m n m' n' : ℤ) :
    sqOff (outSite m n) (outSite m' n') ↔
      (m' - m = 1 ∧ n' - n = 0) ∨ (m' - m = -1 ∧ n' - n = 0) ∨ (m' - m = 0 ∧ n' - n = 1) ∨
        (m' - m = 0 ∧ n' - n = -1) := by
  unfold sqOff outSite
  simp only
  omega

end

end QCertBench.LATTICEUNIV
