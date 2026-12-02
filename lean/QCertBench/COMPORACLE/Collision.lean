import QCertBench.COMPORACLE.Steps

/-!
# COMPORACLE: Theorem 5.29 (proofs)

`CFHL20` Theorem 5.29 through Theorem 5.7: "increasing `q` by `1` to allow for the additional query for
`𝒜` to learn (what he claims to be) `H(x₁) = H(x₂)`". The additional query is a `1`-parallel query on
the response register `|0⟩` at the point `x₁` of the output (`emb1`), applied to the final state of
`𝒜`, as in the proof of Theorem 5.9 (`ITEM.md`, proof route P6). Then
Corollary 4.2's argument with `ℓ = 2` (Lemma 4.1 and the averaging step), the collision bound of
`Steps` for the `q` queries of `𝒜`, and the one-query bound for the additional query.
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped ComplexConjugate Kronecker

noncomputable section

set_option linter.unusedSectionVars false

-- The nested workspace `Work X Y 1 (Work X Y k Z)` of the additional query needs larger instance terms.
set_option synthInstance.maxSize 1024

section Collision

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {k : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]

lemma opAct_oracleQuery_apply (Ψ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y)))
    (w' : Work X Y k Z) (D' : X → Option Y) :
    opAct (oracleQuery k Z) Ψ (w', D') =
      ∑ w : Work X Y k Z, if w' = (w.1, w.2.1 + resp w.1 D', w.2.2) then Ψ (w, D') else 0 := by
  rw [opAct_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single D']
  · rw [oracleQuery_apply]
    simp
  · intro D _ hD
    rw [oracleQuery_apply]
    simp [Ne.symm hD]
  · simp

/-! ## The additional query -/

variable (out : Work X Y k Z → X × X)

/-- The workspace `w` with the input register of the additional query set to `x₁ = (out w).1` and
its response register to `0`. -/
def emb1 (χ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) :
    EuclideanSpace ℂ (Work X Y 1 (Work X Y k Z) × (X → Option Y)) :=
  WithLp.toLp 2 fun p =>
    if p.1.1 = (fun _ => (out p.1.2.2).1) ∧ p.1.2.1 = 0 then χ (p.1.2.2, p.2) else 0

lemma emb1_apply (χ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y)))
    (p : Work X Y 1 (Work X Y k Z) × (X → Option Y)) :
    emb1 out χ p =
      if p.1.1 = (fun _ => (out p.1.2.2).1) ∧ p.1.2.1 = 0 then χ (p.1.2.2, p.2) else 0 :=
  rfl

/-- The map `(w, D) ↦ ((x₁(w), 0, w), D)`. -/
def mapEmb (q : Work X Y k Z × (X → Option Y)) : Work X Y 1 (Work X Y k Z) × (X → Option Y) :=
  (((fun _ => (out q.1).1), 0, q.1), q.2)

lemma mapEmb_injective : Function.Injective (mapEmb out (X := X) (Y := Y) (k := k) (Z := Z)) := by
  rintro ⟨w, D⟩ ⟨w', D'⟩ h
  simp only [mapEmb, Prod.mk.injEq] at h
  obtain ⟨⟨-, -, rfl⟩, rfl⟩ := h
  rfl

lemma sum_emb1 (g : Work X Y 1 (Work X Y k Z) × (X → Option Y) → ℝ)
    (hg : ∀ p, ¬ (p.1.1 = (fun _ => (out p.1.2.2).1) ∧ p.1.2.1 = 0) → g p = 0) :
    ∑ p, g p = ∑ q : Work X Y k Z × (X → Option Y), g (mapEmb out q) := by
  rw [← Finset.sum_image (f := g) fun q _ q' _ h => mapEmb_injective out h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hg p ?_).symm
  rintro ⟨h1, h2⟩
  apply hp
  rw [Finset.mem_image]
  refine ⟨(p.1.2.2, p.2), Finset.mem_univ _, ?_⟩
  obtain ⟨⟨a, b, w⟩, D⟩ := p
  simp only at h1 h2
  simp [mapEmb, h1, h2]

lemma norm_emb1 (χ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) :
    ‖emb1 out χ‖ = ‖χ‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
  rw [norm_sq_eq_sum, norm_sq_eq_sum, sum_emb1 out]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [emb1_apply, if_pos ⟨rfl, rfl⟩]
    rfl
  · intro p hp
    rw [emb1_apply, if_neg hp, norm_zero]
    simp

lemma restrict_emb1 (S : (X → Option Y) → Prop) [DecidablePred S]
    (χ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) :
    restrict S (emb1 out χ) = emb1 out (restrict S χ) := by
  ext p
  rw [restrict_apply, emb1_apply, emb1_apply, restrict_apply]
  split_ifs <;> simp

lemma compOn_emb1 (χ : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) :
    opAct (compOn 1 (Work X Y k Z)) (emb1 out χ) = emb1 out (opAct (compOn k Z) χ) := by
  ext ⟨w', D⟩
  rw [opAct_compOn_apply, emb1_apply]
  simp only [emb1_apply]
  split_ifs with h
  · rw [opAct_compOn_apply]
  · simp

/-- The slice `|Π_{w,h}⟩`: the purified run at `w`, post-selected on `H(x₁) = h`. -/
def sliceH (A : Algorithm (Work X Y k Z)) (w : Work X Y k Z) (h : Y) : EuclideanSpace ℂ (X → Y) :=
  WithLp.toLp 2 fun H => if H (out w).1 = h then purRun A A.queries (w, tableDB H) else 0

/-- **The additional query on the compressed oracle** produces `Comp|Π_{w,h}⟩` at the response `h`. -/
lemma extra_query_apply (A : Algorithm (Work X Y k Z)) (w : Work X Y k Z) (h : Y)
    (D : X → Option Y) :
    opAct (cO 1 (Work X Y k Z)) (emb1 out (compRun A A.queries))
        (((fun _ => (out w).1), (fun _ => h), w), D) =
      compress (sliceH out A w h) D := by
  have hφ : emb1 out (compRun A A.queries) =
      opAct (compOn 1 (Work X Y k Z)) (emb1 out (purRun A A.queries)) := by
    rw [compOn_emb1, compRun_eq]
  rw [hφ, ← opAct_mul_apply, cO_mul_compOn, opAct_mul_apply, opAct_compOn_apply]
  have hO : ∀ D' : X → Option Y,
      opAct (oracleQuery 1 (Work X Y k Z)) (emb1 out (purRun A A.queries))
          (((fun _ => (out w).1), (fun _ => h), w), D') =
        if h = (D' (out w).1).getD 0 then purRun A A.queries (w, D') else 0 := by
    intro D'
    rw [opAct_oracleQuery_apply, Finset.sum_eq_single
      ((fun _ => (out w).1), (fun _ => h) - resp (fun _ => (out w).1) D', w)]
    · rw [if_pos (by simp), emb1_apply]
      simp only [true_and]
      congr 1
      apply propext
      constructor
      · intro e
        have := congrFun e 0
        simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, resp] at this
        exact this
      · intro e
        funext i
        simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, resp]
        exact e
    · rintro ⟨a, b, c⟩ _ hne
      rw [if_neg]
      intro e
      apply hne
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, hb, rfl⟩ := e
      simp only [Prod.mk.injEq, true_and, and_true]
      rw [hb]
      abel
    · simp
  simp only [hO]
  rw [sum_tables (fun D' => (comp : Matrix (X → Option Y) (X → Option Y) ℂ) D D' *
    (if h = (D' (out w).1).getD 0 then purRun A A.queries (w, D') else 0)) fun D' hD' => by
      simp only
      rw [purRun_bot A _ w hD']
      simp]
  refine Finset.sum_congr rfl fun H _ => ?_
  simp only [sliceH, tableDB, Option.getD_some]
  congr 1
  exact if_congr ⟨Eq.symm, Eq.symm⟩ rfl rfl

/-! ## The numbers -/

lemma exp_one_ge_one : (1 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ)
  linarith

lemma T_eq (k q : ℕ) (M : ℝ) :
    2 * Real.exp 1 * k * Real.sqrt (10 * (q + 1) / M) =
      Real.sqrt ((2 * Real.exp 1 * k) ^ 2 * (10 * (q + 1) / M)) := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma beta_le_T {k s q : ℕ} (hs : s < q) :
    beta Y k (k * s) ≤ 2 * Real.exp 1 * k * Real.sqrt (10 * (q + 1) / Fintype.card Y) := by
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast card_pos_Y
  rw [T_eq, beta]
  apply Real.sqrt_le_sqrt
  have he := exp_one_ge_one
  have hs' : (s : ℝ) + 1 ≤ q := by exact_mod_cast hs
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hM]
  push_cast
  have hk : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
  have he2 : (1 : ℝ) ≤ Real.exp 1 ^ 2 := one_le_pow₀ he
  nlinarith [mul_le_mul_of_nonneg_left he2 hk, mul_nonneg hk (Nat.cast_nonneg (α := ℝ) s)]

lemma beta1_le_T {k q : ℕ} (hk : 1 ≤ k) :
    beta Y 1 (k * q) ≤ 2 * Real.exp 1 * k * Real.sqrt (10 * (q + 1) / Fintype.card Y) := by
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast card_pos_Y
  rw [T_eq, beta]
  apply Real.sqrt_le_sqrt
  have he := exp_one_ge_one
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hM]
  push_cast
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he2 : (1 : ℝ) ≤ Real.exp 1 ^ 2 := one_le_pow₀ he
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have h1 : (k : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 * (k : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right (hkk.trans h1) hq]

/-! ## Theorem 5.29 -/

lemma inj_pair {a b : X} (hab : a ≠ b) : Function.Injective ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- `‖P_{x,(h,h)}|Π_{w,h}⟩‖` for an output `x = (x₁, x₂)` with `x₁ ≠ x₂`, else `0`. -/
def aT (A : Algorithm (Work X Y k Z)) (p : Work X Y k Z × Y) : ℝ :=
  if (out p.1).1 ≠ (out p.1).2 then
    ‖projH ![(out p.1).1, (out p.1).2] ![p.2, p.2] (sliceH out A p.1 p.2)‖ else 0

/-- `‖P_{x,(h,h)} Comp|Π_{w,h}⟩‖` for an output with `x₁ ≠ x₂`, else `0`. -/
def bT (A : Algorithm (Work X Y k Z)) (p : Work X Y k Z × Y) : ℝ :=
  if (out p.1).1 ≠ (out p.1).2 then
    ‖projD ![(out p.1).1, (out p.1).2] ![p.2, p.2] (compress (sliceH out A p.1 p.2))‖ else 0

lemma probStd_coll_eq (A : Algorithm (Work X Y k Z)) :
    probStd A (fun H v => (out v).1 ≠ (out v).2 ∧ H (out v).1 = H (out v).2) =
      ∑ p : Work X Y k Z × Y, aT out A p ^ 2 := by
  rw [probStd_eq]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hx : (out w).1 = (out w).2
  · simp [aT, hx]
  · have e : ∀ h : Y, aT out A (w, h) ^ 2 = ∑ H : X → Y,
        if H (out w).1 = h ∧ H (out w).2 = h then ‖purRun A A.queries (w, tableDB H)‖ ^ 2
        else 0 := by
      intro h
      simp only [aT, if_pos hx, norm_sq_projH, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine Finset.sum_congr rfl fun H _ => ?_
      by_cases hH : H (out w).1 = h ∧ H (out w).2 = h
      · rw [if_pos hH, if_pos hH]
        simp [sliceH, hH.1]
      · rw [if_neg hH, if_neg hH]
    rw [Finset.sum_congr rfl fun h _ => e h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hH : H (out w).1 = H (out w).2
    · rw [if_pos ⟨hx, hH⟩, Finset.sum_eq_single (H (out w).1)]
      · rw [if_pos ⟨rfl, hH.symm⟩]
      · intro h _ hh
        rw [if_neg]
        rintro ⟨h1, -⟩
        exact hh h1.symm
      · simp
    · rw [if_neg (fun h => hH h.2)]
      refine (Finset.sum_eq_zero fun h _ => ?_).symm
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hH (h1.trans h2.symm)

lemma sum_norm_sliceH (A : Algorithm (Work X Y k Z)) :
    ∑ p : Work X Y k Z × Y, ‖sliceH out A p.1 p.2‖ ^ 2 = 1 := by
  rw [← sum_norm_slice A]
  conv_lhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [norm_sq_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (H (out w).1)]
  · simp [sliceH, slice]
  · intro h _ hh
    simp [sliceH, Ne.symm hh]
  · simp

lemma aT_le (A : Algorithm (Work X Y k Z)) (p : Work X Y k Z × Y) :
    aT out A p ≤ bT out A p + Real.sqrt (2 / Fintype.card Y) * ‖sliceH out A p.1 p.2‖ := by
  simp only [aT, bT]
  split_ifs with hx
  · have := lemma41_hom ![(out p.1).1, (out p.1).2] (inj_pair hx) ![p.2, p.2]
      (sliceH out A p.1 p.2)
    simpa using this
  · rw [zero_add]
    positivity

lemma bT_sq_le (A : Algorithm (Work X Y k Z)) (p : Work X Y k Z × Y) :
    bT out A p ^ 2 ≤ ∑ D : X → Option Y, if coll D then
      ‖opAct (cO 1 (Work X Y k Z)) (emb1 out (compRun A A.queries))
        (((fun _ => (out p.1).1), (fun _ => p.2), p.1), D)‖ ^ 2 else 0 := by
  simp only [bT]
  split_ifs with hx
  · rw [norm_sq_projD]
    refine Finset.sum_le_sum fun D _ => ?_
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    by_cases h1 : D (out p.1).1 = some p.2 ∧ D (out p.1).2 = some p.2
    · have hc : coll D := ⟨(out p.1).1, (out p.1).2, hx, by rw [h1.1]; simp,
        by rw [h1.1, h1.2]⟩
      rw [if_pos h1, if_pos hc, extra_query_apply]
    · rw [if_neg h1]
      split_ifs <;> positivity
  · rw [ne_eq, not_not] at hx
    rw [zero_pow two_ne_zero]
    positivity

lemma sum_bT_sq_le (A : Algorithm (Work X Y k Z)) :
    ∑ p : Work X Y k Z × Y, bT out A p ^ 2 ≤
      ‖restrict coll (opAct (cO 1 (Work X Y k Z)) (emb1 out (compRun A A.queries)))‖ ^ 2 := by
  set G := opAct (cO 1 (Work X Y k Z)) (emb1 out (compRun A A.queries)) with hG
  set m : (Work X Y k Z × Y) × (X → Option Y) → Work X Y 1 (Work X Y k Z) × (X → Option Y) :=
    fun r => (((fun _ => (out r.1.1).1), (fun _ => r.1.2), r.1.1), r.2) with hm
  have hinj : Function.Injective m := by
    rintro ⟨⟨w, h⟩, D⟩ ⟨⟨w', h'⟩, D'⟩ e
    simp only [hm, Prod.mk.injEq] at e
    obtain ⟨⟨-, hh, rfl⟩, rfl⟩ := e
    have := congrFun hh 0
    rw [this]
  have e1 : ∀ r : (Work X Y k Z × Y) × (X → Option Y),
      (if coll r.2 then ‖G (((fun _ => (out r.1.1).1), (fun _ => r.1.2), r.1.1), r.2)‖ ^ 2
        else 0) = ‖restrict coll G (m r)‖ ^ 2 := by
    intro r
    rw [restrict_apply]
    show _ = ‖if coll r.2 then G (m r) else 0‖ ^ 2
    split_ifs
    · rfl
    · simp
  calc ∑ p : Work X Y k Z × Y, bT out A p ^ 2
      ≤ ∑ p : Work X Y k Z × Y, ∑ D : X → Option Y,
          (if coll D then ‖G (((fun _ => (out p.1).1), (fun _ => p.2), p.1), D)‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun p _ => bT_sq_le out A p
    _ = ∑ r : (Work X Y k Z × Y) × (X → Option Y), ‖restrict coll G (m r)‖ ^ 2 := by
        rw [← Fintype.sum_prod_type']
        exact Finset.sum_congr rfl fun r _ => e1 r
    _ = ∑ p' ∈ Finset.univ.image m, ‖restrict coll G p'‖ ^ 2 :=
        (Finset.sum_image (f := fun p' => ‖restrict coll G p'‖ ^ 2) (s := Finset.univ)
          fun r _ r' _ e => hinj e).symm
    _ ≤ ∑ p', ‖restrict coll G p'‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = _ := (norm_sq_eq_sum _).symm

lemma restrict_G_le (A : Algorithm (Work X Y k Z)) :
    ‖restrict coll (opAct (cO 1 (Work X Y k Z)) (emb1 out (compRun A A.queries)))‖ ≤
      (∑ s ∈ Finset.range A.queries, beta Y k (k * s)) + beta Y 1 (k * A.queries) := by
  conv_lhs => rw [← restrict_add_not coll (emb1 out (compRun A A.queries)), map_add, restrict_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ ‖opAct (cO 1 (Work X Y k Z)) (restrict coll (emb1 out (compRun A A.queries)))‖ :=
          norm_restrict_le _ _
      _ = ‖restrict coll (compRun A A.queries)‖ := by
          rw [norm_opAct cO_mem, restrict_emb1, norm_emb1]
      _ ≤ _ := compRun_coll_le A le_rfl
  · refine (cO_coll_le (k * A.queries) _ ?_).trans ?_
    · intro p hp
      rw [restrict_apply]
      by_cases hc : coll p.2
      · simp [hc]
      · rw [if_pos hc, emb1_apply]
        split_ifs with he
        · by_contra hne
          exact hp ⟨hc, compRun_sizeLE A le_rfl _ hne⟩
        · rfl
    · calc beta Y 1 (k * A.queries) *
            ‖restrict (fun D => ¬ coll D) (emb1 out (compRun A A.queries))‖
          ≤ beta Y 1 (k * A.queries) * ‖emb1 out (compRun A A.queries)‖ :=
            mul_le_mul_of_nonneg_left (norm_restrict_le _ _) (beta_nonneg _ _)
        _ = beta Y 1 (k * A.queries) := by rw [norm_emb1, norm_compRun, mul_one]

lemma beta_sum_le {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    (∑ s ∈ Finset.range q, beta Y k (k * s)) + beta Y 1 (k * q) ≤
      2 * (q + 1) * Real.exp 1 * k * Real.sqrt (10 * (q + 1) / Fintype.card Y) := by
  calc (∑ s ∈ Finset.range q, beta Y k (k * s)) + beta Y 1 (k * q)
      ≤ (∑ _s ∈ Finset.range q, 2 * Real.exp 1 * k * Real.sqrt (10 * (q + 1) / Fintype.card Y)) +
          2 * Real.exp 1 * k * Real.sqrt (10 * (q + 1) / Fintype.card Y) := by
        refine add_le_add (Finset.sum_le_sum fun s hs => ?_) (beta1_le_T hk)
        exact beta_le_T (Finset.mem_range.1 hs)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **`CFHL20` Theorem 5.29**. -/
theorem theorem529 (A : Algorithm (Work X Y k Z)) (hk : 1 ≤ k) :
    probStd A (fun H v => (out v).1 ≠ (out v).2 ∧ H (out v).1 = H (out v).2) ≤
      (2 * (A.queries + 1) * Real.exp 1 * k *
          Real.sqrt (10 * (A.queries + 1) / Fintype.card Y) +
        Real.sqrt (2 / Fintype.card Y)) ^ 2 := by
  have h1 := sqrt_sum_le (aT out A) (bT out A) (fun p => ‖sliceH out A p.1 p.2‖)
    (Real.sqrt (2 / Fintype.card Y)) (Real.sqrt_nonneg _)
    (fun p => by simp only [aT]; split_ifs <;> positivity) (aT_le out A)
  rw [sum_norm_sliceH, Real.sqrt_one, mul_one, ← probStd_coll_eq] at h1
  have h2 : Real.sqrt (∑ p, bT out A p ^ 2) ≤
      ‖restrict coll (opAct (cO 1 (Work X Y k Z)) (emb1 out (compRun A A.queries)))‖ :=
    Real.sqrt_le_iff.2 ⟨norm_nonneg _, sum_bT_sq_le out A⟩
  have h3 := restrict_G_le out A
  have h4 := beta_sum_le (Y := Y) hk A.queries
  have h0 : 0 ≤ probStd A (fun H v => (out v).1 ≠ (out v).2 ∧ H (out v).1 = H (out v).2) := by
    unfold probStd
    positivity
  rw [← Real.sq_sqrt h0]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2

/-- **`CFHL20` Theorem 5.29, the `O(k²q³/M)` form**, with `C = 640e² + 4`. -/
theorem theorem529_bigO (A : Algorithm (Work X Y k Z)) (hk : 1 ≤ k) (hq : 1 ≤ A.queries) :
    probStd A (fun H v => (out v).1 ≠ (out v).2 ∧ H (out v).1 = H (out v).2) ≤
      (640 * Real.exp 1 ^ 2 + 4) * k ^ 2 * A.queries ^ 3 / Fintype.card Y := by
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast card_pos_Y
  refine (theorem529 out A hk).trans ?_
  set q : ℝ := (A.queries : ℝ) with hqdef
  have hq1 : (1 : ℝ) ≤ q := by rw [hqdef]; exact_mod_cast hq
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set u := 2 * (q + 1) * Real.exp 1 * k * Real.sqrt (10 * (q + 1) / Fintype.card Y)
  set v := Real.sqrt (2 / Fintype.card Y)
  have hu : u ^ 2 = 40 * Real.exp 1 ^ 2 * k ^ 2 * (q + 1) ^ 3 / Fintype.card Y := by
    simp only [u]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hv : v ^ 2 = 2 / Fintype.card Y := Real.sq_sqrt (by positivity)
  have hsq : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
  refine hsq.trans ?_
  rw [hu, hv]
  have he : (0 : ℝ) ≤ Real.exp 1 ^ 2 := by positivity
  have hq3 : (q + 1) ^ 3 ≤ 8 * q ^ 3 := by nlinarith [sq_nonneg (q - 1), sq_nonneg q]
  have hkq : (1 : ℝ) ≤ k ^ 2 * q ^ 3 := by
    have : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ hk1
    have : (1 : ℝ) ≤ q ^ 3 := one_le_pow₀ hq1
    nlinarith
  have key : 2 * (40 * Real.exp 1 ^ 2 * (k : ℝ) ^ 2 * (q + 1) ^ 3) + 2 * 2 ≤
      (640 * Real.exp 1 ^ 2 + 4) * (k : ℝ) ^ 2 * q ^ 3 := by
    have h1 : 80 * Real.exp 1 ^ 2 * (k : ℝ) ^ 2 * (q + 1) ^ 3 ≤
        80 * Real.exp 1 ^ 2 * (k : ℝ) ^ 2 * (8 * q ^ 3) :=
      mul_le_mul_of_nonneg_left hq3 (by positivity)
    nlinarith
  calc 2 * (40 * Real.exp 1 ^ 2 * (k : ℝ) ^ 2 * (q + 1) ^ 3 / Fintype.card Y) +
        2 * (2 / Fintype.card Y)
      = (2 * (40 * Real.exp 1 ^ 2 * (k : ℝ) ^ 2 * (q + 1) ^ 3) + 2 * 2) / Fintype.card Y := by
        ring
    _ ≤ _ := div_le_div_of_nonneg_right key hM.le

end Collision

end

end QCertBench.COMPORACLE
