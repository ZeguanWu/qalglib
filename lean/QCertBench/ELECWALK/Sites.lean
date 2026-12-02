import QCertBench.ELECWALK.Basic

/-!
# ELECWALK: real vectors on the sites

The sums over `Site` as sums over vertices; the bound (4) of `Bel13`; the initial state after Step 2; and
the two vectors of the proof of Theorem 4: `φ` (`flowVec`) and `w` (`wVec`).
-/

namespace QCertBench.ELECWALK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE QCertBench.JORDANROT
open QCertBench.MARKOV Matrix

universe u

noncomputable section

variable {V : Type u} [Fintype V] {w : V → V → ℝ} {σ : V → ℝ} {partA : Finset V}

/-! ## Real vectors -/

/-- The walk-space vector with the real coordinates `f`. -/
def ofR (f : Site w σ partA → ℝ) : WalkSpace w σ partA :=
  WithLp.toLp 2 fun x => (f x : ℂ)

@[simp] lemma ofR_apply (f : Site w σ partA → ℝ) (x : Site w σ partA) : ofR f x = (f x : ℂ) := rfl

lemma inner_ofR (f g : Site w σ partA → ℝ) :
    ⟪ofR f, ofR g⟫_ℂ = ((∑ y, f (Sum.inl y) * g (Sum.inl y) +
      ∑ e, f (Sum.inr e) * g (Sum.inr e) : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  push_cast
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;>
    simp [RCLike.inner_apply, mul_comm]

lemma norm_sq_ofR (f : Site w σ partA → ℝ) :
    ‖ofR f‖ ^ 2 = ∑ y, f (Sum.inl y) ^ 2 + ∑ e, f (Sum.inr e) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp

/-- The real coordinates of a star state. -/
def starR (s : ℝ) (u : V) : Site w σ partA → ℝ :=
  Sum.elim (fun y => if y.1 = u then Real.sqrt (σ u / s) else 0)
    (fun e => if e.1.1 = u ∨ e.1.2 = u then Real.sqrt (w e.1.1 e.1.2) else 0)

lemma starState_eq (s : ℝ) (u : V) :
    starState w σ partA s u = ofR (starR s u) := by
  ext x
  rcases x with y | e
  · by_cases h : y.1 = u <;> simp [starState, starR, h]
  · by_cases h : e.1.1 = u ∨ e.1.2 = u <;> simp [starState, starR, h]

/-! ## Sums over the sites -/

lemma sum_supp {M : Type*} [AddCommMonoid M] (g : V → M) (hg : ∀ u, σ u = 0 → g u = 0) :
    ∑ y : {u : V // σ u ≠ 0}, g y.1 = ∑ u, g u := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun u => σ u ≠ 0) (fun x => by simp) g]
  refine Finset.sum_filter_of_ne fun u _ h => ?_
  exact fun h0 => h (hg u h0)

lemma sum_edge {M : Type*} [AddCommMonoid M] (hw : IsNetwork w partA) (g : V → V → M)
    (hg : ∀ a b, w a b = 0 → g a b = 0) :
    ∑ e : Edge w partA, g e.1.1 e.1.2 = ∑ a ∈ partA, ∑ b, g a b := by
  have h1 : ∑ e ∈ Finset.univ.filter (fun e : V × V => e.1 ∈ partA ∧ 0 < w e.1 e.2), g e.1 e.2 =
      ∑ e : Edge w partA, g e.1.1 e.1.2 :=
    Finset.sum_subtype _ (fun x => by simp) (fun e : V × V => g e.1 e.2)
  refine h1.symm.trans ?_
  rw [Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun a => a ∈ partA)]
  have hA : (Finset.univ.filter fun a => a ∈ partA) = partA := by ext; simp
  rw [hA]
  have h2 : ∑ a ∈ Finset.univ.filter (fun a => a ∉ partA), ∑ b,
      (if a ∈ partA ∧ 0 < w a b then g a b else 0) = 0 :=
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => if_neg fun h =>
      (Finset.mem_filter.1 ha).2 h.1
  simp only at h2 ⊢
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : 0 < w a b
  · rw [if_pos ⟨ha, hab⟩]
  · rw [if_neg fun h => hab h.2, hg a b (le_antisymm (not_lt.1 hab) (hw.nonneg a b))]

/-- A sum over ordered pairs, symmetric and across the parts, is twice the sum from `A`. -/
lemma sum_half (hw : IsNetwork w partA) (g : V → V → ℝ) (hsym : ∀ a b, g a b = g b a)
    (hg : ∀ a b, w a b = 0 → g a b = 0) :
    ∑ a, ∑ b, g a b = 2 * ∑ a ∈ partA, ∑ b, g a b := by
  have hzero : ∀ a b, a ∉ partA → b ∉ partA → g a b = 0 := fun a b ha hb => by
    refine hg a b ?_
    by_contra h
    have hpos : 0 < w a b := lt_of_le_of_ne (hw.nonneg a b) (Ne.symm h)
    exact ha ((hw.bipartite a b hpos).2 hb)
  have hzero' : ∀ a b, a ∈ partA → b ∈ partA → g a b = 0 := fun a b ha hb => by
    refine hg a b ?_
    by_contra h
    have hpos : 0 < w a b := lt_of_le_of_ne (hw.nonneg a b) (Ne.symm h)
    exact (hw.bipartite a b hpos).1 ha hb
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ partA)
    (fun a => ∑ b, g a b)
  have hA : (Finset.univ.filter fun a => a ∈ partA) = partA := by ext; simp
  rw [hA] at hsplit
  have h2 : ∑ a ∈ Finset.univ.filter (fun a => a ∉ partA), ∑ b, g a b = ∑ a ∈ partA, ∑ b, g a b := by
    rw [Finset.sum_filter]
    conv_rhs => rw [← hA, Finset.sum_filter]
    calc ∑ a, (if a ∉ partA then ∑ b, g a b else 0)
        = ∑ a, ∑ b, (if a ∉ partA then g a b else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp
      _ = ∑ b, ∑ a, (if a ∉ partA then g a b else 0) := Finset.sum_comm
      _ = ∑ b, ∑ a, (if b ∈ partA then g b a else 0) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a ∈ partA <;> by_cases hb : b ∈ partA
          · simp [ha, hb, hzero' b a hb ha]
          · simp [ha, hb]
          · simp [ha, hb, hsym a b]
          · simp [ha, hb, hzero a b ha hb]
      _ = ∑ b, (if b ∈ partA then ∑ a, g b a else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
  rw [← hsplit, h2, two_mul]

/-- `W = ∑_{e ∈ E} w_e`. -/
lemma totalWeight_eq (hw : IsNetwork w partA) :
    totalWeight w = ∑ e : Edge w partA, w e.1.1 e.1.2 := by
  rw [sum_edge hw w (fun _ _ h => h), totalWeight, sum_half hw w hw.symm (fun _ _ h => h)]
  ring

lemma totalWeight_nonneg (hw : IsNetwork w partA) : 0 ≤ totalWeight w := by
  rw [totalWeight_eq hw]
  exact Finset.sum_nonneg fun e _ => (hw.nonneg _ _)

/-- `Bel13` (2): the energy `∑_{e ∈ E} p_e²/w_e`. -/
lemma energy_eq (hw : IsNetwork w partA) {τ : V → ℝ} {M : Finset V} {p : V → V → ℝ}
    (hp : IsFlow w τ M p) :
    energy w p = ∑ e : Edge w partA, p e.1.1 e.1.2 ^ 2 / w e.1.1 e.1.2 := by
  have hg : ∀ a b, w a b = 0 → p a b ^ 2 / w a b = 0 := fun a b h => by rw [h, div_zero]
  rw [sum_edge hw (fun a b => p a b ^ 2 / w a b) hg, energy,
    sum_half hw (fun a b => p a b ^ 2 / w a b) (fun a b => by
      rw [hw.symm a b, hp.antisymm a b]; ring) hg]
  ring

lemma energy_nonneg (hw : IsNetwork w partA) {τ : V → ℝ} {M : Finset V} {p : V → V → ℝ}
    (hp : IsFlow w τ M p) : 0 ≤ energy w p := by
  rw [energy_eq hw hp]
  exact Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hw.nonneg _ _)

/-! ## The masses -/

/-- The probability of a marked vertex. -/
def markedMass (σ : V → ℝ) (M : Finset V) : ℝ := ∑ u, if u ∈ M then σ u else 0

/-- The probability of an unmarked vertex. -/
def unmarkedMass (σ : V → ℝ) (M : Finset V) : ℝ := ∑ u, if u ∈ M then 0 else σ u

lemma mass_add (hσ : IsInitial σ partA) (M : Finset V) : markedMass σ M + unmarkedMass σ M = 1 := by
  rw [markedMass, unmarkedMass, ← Finset.sum_add_distrib, ← hσ.sum_one]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

lemma markedMass_nonneg (hσ : IsInitial σ partA) (M : Finset V) : 0 ≤ markedMass σ M :=
  Finset.sum_nonneg fun u _ => by split_ifs; exacts [hσ.nonneg u, le_rfl]

lemma unmarkedMass_nonneg (hσ : IsInitial σ partA) (M : Finset V) : 0 ≤ unmarkedMass σ M :=
  Finset.sum_nonneg fun u _ => by split_ifs; exacts [le_rfl, hσ.nonneg u]

/-- **`Bel13` (4), with the marked mass**: `(∑_{u ∉ M} σ_u)² ≤ (∑ p_e²/w_e)(∑ w_e)`. -/
theorem flow_bound (hw : IsNetwork w partA) (hσ : IsInitial σ partA) {M : Finset V} {p : V → V → ℝ}
    (hp : IsFlow w σ M p) : unmarkedMass σ M ^ 2 ≤ energy w p * totalWeight w := by
  have hsum : unmarkedMass σ M ≤ ∑ e : Edge w partA, |p e.1.1 e.1.2| := by
    rw [sum_edge hw (fun a b => |p a b|) (fun a b h => by rw [hp.on_edges a b h, abs_zero])]
    have hA : (Finset.univ.filter fun a => a ∈ partA) = partA := by ext; simp
    have h1 : unmarkedMass σ M = ∑ a ∈ partA, if a ∈ M then 0 else σ a := by
      rw [unmarkedMass]
      conv_rhs => rw [← hA]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ partA
      · simp [hu]
      · have h0 : σ u = 0 := by
          by_contra h
          exact hu (hσ.supp u h)
        simp [hu, h0]
    rw [h1]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with ha
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · rw [hp.node a ha]
      exact Finset.sum_le_sum fun b _ => le_abs_self _
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ : Finset (Edge w partA))
    (r := fun e => |p e.1.1 e.1.2|) (f := fun e => p e.1.1 e.1.2 ^ 2 / w e.1.1 e.1.2)
    (g := fun e => w e.1.1 e.1.2)
    (fun e _ => div_nonneg (sq_nonneg _) (hw.nonneg _ _)) (fun e _ => hw.nonneg _ _)
    (fun e _ => by
      have : w e.1.1 e.1.2 ≠ 0 := e.2.2.ne'
      field_simp
      rw [sq_abs])
  rw [energy_eq hw hp, totalWeight_eq hw]
  refine le_trans ?_ hcs
  exact pow_le_pow_left₀ (unmarkedMass_nonneg hσ M) hsum 2

/-! ## The states of Step 2 -/

/-- The part of `ς` on unmarked vertices: the collapsed state of Step 3, not normalized. -/
def unmarkedVec (w : V → V → ℝ) (σ : V → ℝ) (partA : Finset V) (M : Finset V) :
    WalkSpace w σ partA :=
  ofR (Sum.elim (fun y => if y.1 ∈ M then 0 else Real.sqrt (σ y.1)) fun _ => 0)

/-- The part of `ς` on marked vertices. -/
def markedVec (w : V → V → ℝ) (σ : V → ℝ) (partA : Finset V) (M : Finset V) :
    WalkSpace w σ partA :=
  ofR (Sum.elim (fun y => if y.1 ∈ M then Real.sqrt (σ y.1) else 0) fun _ => 0)

lemma initState_eq : initState w σ partA = ofR (Sum.elim (fun y => Real.sqrt (σ y.1)) fun _ => 0) := by
  ext x
  rcases x with y | e <;> simp [initState]

lemma norm_sq_unmarked (hσ : IsInitial σ partA) (M : Finset V) :
    ‖unmarkedVec w σ partA M‖ ^ 2 = unmarkedMass σ M := by
  rw [unmarkedVec, norm_sq_ofR]
  simp only [Sum.elim_inl, Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  have hg := sum_supp (σ := σ) (fun u => if u ∈ M then 0 else σ u) (fun u h => by simp [h])
  rw [unmarkedMass, ← hg]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · exact Real.sq_sqrt (hσ.nonneg _)

lemma norm_sq_marked (hσ : IsInitial σ partA) (M : Finset V) :
    ‖markedVec w σ partA M‖ ^ 2 = markedMass σ M := by
  rw [markedVec, norm_sq_ofR]
  simp only [Sum.elim_inl, Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  have hg := sum_supp (σ := σ) (fun u => if u ∈ M then σ u else 0) (fun u h => by simp [h])
  rw [markedMass, ← hg]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · exact Real.sq_sqrt (hσ.nonneg _)
  · simp

lemma unmarked_empty : unmarkedVec w σ partA ∅ = initState w σ partA := by
  rw [initState_eq, unmarkedVec]
  simp

/-! ## The eigenvector of the positive case -/

/-- `Bel13` proof of Theorem 4: `φ = √s ∑_{u ∈ S \ M} √σ_u |u⟩ - ∑_e p_e/√w_e |e⟩`, on the unmarked part
of `S` (reading R14). -/
def flowVec (w : V → V → ℝ) (σ : V → ℝ) (partA : Finset V) (s : ℝ) (M : Finset V) (p : V → V → ℝ) :
    WalkSpace w σ partA :=
  ofR (Sum.elim (fun y => if y.1 ∈ M then 0 else Real.sqrt s * Real.sqrt (σ y.1))
    fun e => -(p e.1.1 e.1.2 / Real.sqrt (w e.1.1 e.1.2)))

/-- By (1), `φ` is orthogonal to the star state of every unmarked vertex. -/
theorem flowVec_perp (hw : IsNetwork w partA) (hσ : IsInitial σ partA) {s : ℝ} (hs : 0 < s)
    {M : Finset V} {p : V → V → ℝ} (hp : IsFlow w σ M p) {u : V} (hu : u ∉ M) :
    ⟪starState w σ partA s u, flowVec w σ partA s M p⟫_ℂ = 0 := by
  have hsum1 : ∑ y : {u : V // σ u ≠ 0},
      (if y.1 = u then Real.sqrt (σ u / s) else 0) *
        (if y.1 ∈ M then 0 else Real.sqrt s * Real.sqrt (σ y.1)) = σ u := by
    have hg := sum_supp (σ := σ) (fun v => (if v = u then Real.sqrt (σ u / s) else 0) *
        (if v ∈ M then 0 else Real.sqrt s * Real.sqrt (σ v))) (fun v h => by simp [h])
    rw [hg, Finset.sum_eq_single u]
    · rw [if_pos rfl, if_neg hu, ← mul_assoc, ← Real.sqrt_mul (div_nonneg (hσ.nonneg u) hs.le),
        div_mul_cancel₀ _ hs.ne', Real.mul_self_sqrt (hσ.nonneg u)]
    · intro v _ hv
      rw [if_neg hv, zero_mul]
    · simp
  have hterm : ∀ e : Edge w partA,
      (if e.1.1 = u ∨ e.1.2 = u then Real.sqrt (w e.1.1 e.1.2) else 0) *
        -(p e.1.1 e.1.2 / Real.sqrt (w e.1.1 e.1.2)) =
      if e.1.1 = u ∨ e.1.2 = u then -p e.1.1 e.1.2 else 0 := by
    intro e
    split_ifs
    · have : Real.sqrt (w e.1.1 e.1.2) ≠ 0 := (Real.sqrt_pos.2 e.2.2).ne'
      field_simp
    · simp
  have hsum2 : ∑ e : Edge w partA,
      (if e.1.1 = u ∨ e.1.2 = u then -p e.1.1 e.1.2 else 0) = -σ u := by
    have hg := sum_edge hw (fun a b => if a = u ∨ b = u then -p a b else 0)
      (fun a b h => by simp [hp.on_edges a b h])
    rw [hg]
    by_cases huA : u ∈ partA
    · rw [Finset.sum_eq_single u, hp.node u hu, ← Finset.sum_neg_distrib]
      · simp
      · intro a ha hau
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : b = u
        · have hzero : w a b = 0 := by
            by_contra h
            have hpos : 0 < w a b := lt_of_le_of_ne (hw.nonneg a b) (Ne.symm h)
            exact (hw.bipartite a b hpos).1 ha (hb ▸ huA)
          simp [hp.on_edges a b hzero]
        · simp [hau, hb]
      · exact fun h => absurd huA h
    · have h0 : σ u = 0 := by
        by_contra h
        exact huA (hσ.supp u h)
      have h1 : ∑ a, p u a = 0 := by rw [← hp.node u hu, h0]
      have h2 : ∑ a ∈ partA, p u a = ∑ a, p u a := by
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
        refine hp.on_edges u a ?_
        by_contra h
        have hpos : 0 < w u a := lt_of_le_of_ne (hw.nonneg u a) (Ne.symm h)
        exact huA ((hw.bipartite u a hpos).2 ha)
      have h3 : ∀ a ∈ partA, ∑ b, (if a = u ∨ b = u then -p a b else 0) = p u a := by
        intro a ha
        have hau : a ≠ u := fun h => huA (h ▸ ha)
        rw [Finset.sum_eq_single u]
        · simp [hp.antisymm u a]
        · intro b _ hb
          simp [hau, hb]
        · simp
      rw [Finset.sum_congr rfl h3, h2, h1, h0, neg_zero]
  rw [starState_eq, flowVec, inner_ofR]
  simp only [starR, Sum.elim_inl, Sum.elim_inr]
  simp_rw [hterm]
  rw [hsum1, hsum2]
  simp

lemma inner_flowVec_unmarked {s : ℝ} (hs : 0 < s) (hσ : IsInitial σ partA) (M : Finset V)
    (p : V → V → ℝ) :
    ⟪flowVec w σ partA s M p, unmarkedVec w σ partA M⟫_ℂ =
      ((Real.sqrt s * unmarkedMass σ M : ℝ) : ℂ) := by
  rw [flowVec, unmarkedVec, inner_ofR]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
  have hg := sum_supp (σ := σ) (fun u => Real.sqrt s * if u ∈ M then 0 else σ u)
    (fun u h => by simp [h])
  have h1 : ∑ y : {u : V // σ u ≠ 0}, (if y.1 ∈ M then 0 else Real.sqrt s * Real.sqrt (σ y.1)) *
      (if y.1 ∈ M then 0 else Real.sqrt (σ y.1)) = Real.sqrt s * unmarkedMass σ M := by
    rw [unmarkedMass, Finset.mul_sum, ← hg]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp
    · rw [mul_assoc, Real.mul_self_sqrt (hσ.nonneg _)]
  rw [h1]

lemma norm_sq_flowVec {s : ℝ} (hs : 0 < s) (hw : IsNetwork w partA) (hσ : IsInitial σ partA)
    {M : Finset V} {p : V → V → ℝ} (hp : IsFlow w σ M p) :
    ‖flowVec w σ partA s M p‖ ^ 2 = s * unmarkedMass σ M + energy w p := by
  rw [flowVec, norm_sq_ofR, energy_eq hw hp]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  · have hg := sum_supp (σ := σ) (fun u => s * if u ∈ M then 0 else σ u) (fun u h => by simp [h])
    rw [unmarkedMass, Finset.mul_sum, ← hg]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp
    · rw [mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (hσ.nonneg _)]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [neg_sq, div_pow, Real.sq_sqrt (hw.nonneg _ _)]

/-! ## The vector of the negative case -/

/-- `Bel13` proof of Theorem 4: `w = √s (∑_{u ∈ S} √(σ_u/s) |u⟩ + ∑_e √w_e |e⟩)`. -/
def wVec (w : V → V → ℝ) (σ : V → ℝ) (partA : Finset V) (s : ℝ) : WalkSpace w σ partA :=
  ofR (Sum.elim (fun y => Real.sqrt (σ y.1)) fun e => Real.sqrt s * Real.sqrt (w e.1.1 e.1.2))

lemma coord_sum_star (T : Finset V) (c s : ℝ) (x : Site w σ partA) :
    (∑ u ∈ T, (c : ℂ) • starState w σ partA s u) x = ((∑ u ∈ T, c * starR s u x : ℝ) : ℂ) := by
  have h : (∑ u ∈ T, (c : ℂ) • starState w σ partA s u) x =
      ∑ u ∈ T, (c : ℂ) * starState w σ partA s u x := by
    simp [Finset.sum_apply]
  rw [h]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [starState_eq, ofR_apply]

/-- `w = √s ∑_{u ∈ A} ψ_u`: it lies in the span of the star states of `A`, so `Π_A w = 0`. -/
theorem wVec_eq_A (hw : IsNetwork w partA) (hσ : IsInitial σ partA) {s : ℝ} (hs : 0 < s) :
    wVec w σ partA s = ∑ u ∈ partA, ((Real.sqrt s : ℝ) : ℂ) • starState w σ partA s u := by
  ext x
  rw [coord_sum_star, wVec, ofR_apply]
  congr 1
  rcases x with y | e
  · have hy : y.1 ∈ partA := hσ.supp _ y.2
    rw [Finset.sum_eq_single y.1]
    · simp only [Sum.elim_inl, starR, if_true]
      rw [← Real.sqrt_mul hs.le, mul_div_cancel₀ _ hs.ne']
    · intro u _ hu
      simp [starR, Ne.symm hu]
    · exact fun h => absurd hy h
  · have he : e.1.1 ∈ partA := e.2.1
    have he' : e.1.2 ∉ partA := (hw.bipartite _ _ e.2.2).1 he
    rw [Finset.sum_eq_single e.1.1]
    · simp [starR]
    · intro u hu hne
      have : e.1.2 ≠ u := fun h => he' (h ▸ hu)
      simp [starR, Ne.symm hne, this]
    · exact fun h => absurd he h

/-- `w - ς = √s ∑_{v ∈ B} ψ_v`. -/
theorem wVec_sub (hw : IsNetwork w partA) (hσ : IsInitial σ partA) (s : ℝ) :
    wVec w σ partA s - initState w σ partA =
      ∑ u ∈ Finset.univ.filter (fun u => u ∉ partA),
        ((Real.sqrt s : ℝ) : ℂ) • starState w σ partA s u := by
  ext x
  rw [coord_sum_star, wVec, initState_eq, PiLp.sub_apply, ofR_apply, ofR_apply]
  rcases x with y | e
  · have hy : y.1 ∈ partA := hσ.supp _ y.2
    have : ∀ u ∈ Finset.univ.filter (fun u => u ∉ partA),
        Real.sqrt s * starR s u (Sum.inl y : Site w σ partA) = 0 := fun u hu => by
      have : y.1 ≠ u := fun h => (Finset.mem_filter.1 hu).2 (h ▸ hy)
      simp [starR, this]
    rw [Finset.sum_eq_zero this]
    simp
  · have he : e.1.1 ∈ partA := e.2.1
    have he' : e.1.2 ∉ partA := (hw.bipartite _ _ e.2.2).1 he
    rw [Finset.sum_eq_single e.1.2]
    · simp [starR]
    · intro u hu hne
      have : e.1.1 ≠ u := fun h => (Finset.mem_filter.1 hu).2 (h ▸ he)
      simp [starR, this, Ne.symm hne]
    · intro h
      simp [he'] at h

/-- `ς` is orthogonal to the star states of `B`. -/
theorem init_perp_B (hσ : IsInitial σ partA) (s : ℝ) {v : V} (hv : v ∉ partA) :
    ⟪starState w σ partA s v, initState w σ partA⟫_ℂ = 0 := by
  rw [starState_eq, initState_eq, inner_ofR]
  have : ∀ y : {u : V // σ u ≠ 0}, starR (w := w) (partA := partA) s v (Sum.inl y) *
      Sum.elim (fun y : {u : V // σ u ≠ 0} => Real.sqrt (σ y.1)) (fun _ => 0)
        (Sum.inl y : Site w σ partA) = 0 := fun y => by
    have : y.1 ≠ v := fun h => hv (h ▸ hσ.supp _ y.2)
    simp [starR, this]
  rw [Finset.sum_eq_zero fun y _ => this y]
  simp

lemma norm_sq_wVec (hw : IsNetwork w partA) (hσ : IsInitial σ partA) {s : ℝ} (hs : 0 < s) :
    ‖wVec w σ partA s‖ ^ 2 = 1 + s * totalWeight w := by
  rw [wVec, norm_sq_ofR, totalWeight_eq hw, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  · have hg := sum_supp (σ := σ) σ (fun _ h => h)
    rw [← hσ.sum_one, ← hg]
    exact Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hσ.nonneg _)
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (hw.nonneg _ _)]

end

end QCertBench.ELECWALK
