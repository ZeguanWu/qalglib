import QCertBench.COMPORACLE.Lemma41

/-!
# COMPORACLE: Lemma 4.1 for any points, and Corollary 4.2 (proofs)

* `lemma41_any`: Lemma 4.1 when the points `x` may repeat (issue COMPORACLE-4): inconsistent values
  make `P_x = 0`, consistent ones reduce to the distinct points (`dedup`), and `√(ℓ'/M) ≤ √(ℓ/M)`.
* `probStd_eq`, `compRun_eq_compress`, `sum_norm_slice`: the standard-oracle probability through the
  purified run, and the compressed run as `Comp` of the purified run's slices `|Π_w⟩`.
* `sqrt_sum_le`: the averaging step of the proof of Corollary 4.2 (the source's Jensen step), as the
  triangle inequality in `ℓ²`.
* `corollary42`.
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped ComplexConjugate Kronecker

noncomputable section

set_option linter.unusedSectionVars false

section Dedup

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

lemma dedup {ℓ : ℕ} (xs : Fin ℓ → X) (ys : Fin ℓ → Y)
    (hcons : ∀ i j, xs i = xs j → ys i = ys j) :
    ∃ (ℓ' : ℕ) (xs' : Fin ℓ' → X) (ys' : Fin ℓ' → Y), Function.Injective xs' ∧ ℓ' ≤ ℓ ∧
      ∀ P : X → Y → Prop, (∀ i, P (xs i) (ys i)) ↔ ∀ j, P (xs' j) (ys' j) := by
  have hmem : ∀ j : Fin #(univ.image xs), ∃ i, xs i = (((univ.image xs).equivFin).symm j : X) := by
    intro j
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (((univ.image xs).equivFin).symm j).2
    exact ⟨i, hi⟩
  refine ⟨#(univ.image xs), fun j => (((univ.image xs).equivFin).symm j : X),
    fun j => ys (Classical.choose (hmem j)), ?_, ?_, ?_⟩
  · intro j1 j2 h
    exact ((univ.image xs).equivFin).symm.injective (Subtype.ext h)
  · calc #(univ.image xs) ≤ #(univ : Finset (Fin ℓ)) := Finset.card_image_le
      _ = ℓ := by simp
  · intro P
    constructor
    · intro h j
      have := h (Classical.choose (hmem j))
      rw [Classical.choose_spec (hmem j)] at this
      exact this
    · intro h i
      have hi : xs i ∈ univ.image xs := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
      have hj : (((univ.image xs).equivFin).symm ((univ.image xs).equivFin ⟨xs i, hi⟩) : X) =
          xs i := by simp
      have hc := Classical.choose_spec (hmem ((univ.image xs).equivFin ⟨xs i, hi⟩))
      have := h ((univ.image xs).equivFin ⟨xs i, hi⟩)
      simp only at this
      rw [hcons _ _ (hc.trans hj)] at this
      rw [hj] at this
      exact this

/-- **`CFHL20` Lemma 4.1** for any points (repeated points allowed; issue COMPORACLE-4). -/
lemma lemma41_any {ℓ : ℕ} (xs : Fin ℓ → X) (ys : Fin ℓ → Y) (Pi : EuclideanSpace ℂ (X → Y)) :
    ‖projH xs ys Pi‖ ≤ ‖projD xs ys (compress Pi)‖ + Real.sqrt (ℓ / Fintype.card Y) * ‖Pi‖ := by
  by_cases hcons : ∀ i j, xs i = xs j → ys i = ys j
  · obtain ⟨ℓ', xs', ys', hinj, hle, hP⟩ := dedup xs ys hcons
    have hH : projH xs ys Pi = projH xs' ys' Pi := by
      ext H
      have h := hP (fun x y => H x = y)
      simp only [projH]
      by_cases h1 : ∀ i, H (xs i) = ys i
      · rw [if_pos h1, if_pos (h.1 h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (h.2 h2))]
    have hD : projD xs ys (compress Pi) = projD xs' ys' (compress Pi) := by
      ext D
      have h := hP (fun x y => D x = some y)
      simp only [projD]
      by_cases h1 : ∀ i, D (xs i) = some (ys i)
      · rw [if_pos h1, if_pos (h.1 h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (h.2 h2))]
    rw [hH, hD]
    refine (lemma41_hom xs' hinj ys' Pi).trans ?_
    gcongr
  · have h0 : projH xs ys Pi = 0 := by
      ext H
      simp only [projH, PiLp.zero_apply]
      rw [if_neg]
      intro h
      apply hcons
      intro i j hij
      rw [← h i, ← h j, hij]
    rw [h0, norm_zero]
    positivity

end Dedup

/-! ## The probabilities through the purified run -/

section Probs

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {k : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- A sum over databases of a function that vanishes off the function tables. -/
lemma sum_tables {M : Type*} [AddCommMonoid M] (g : (X → Option Y) → M)
    (hg : ∀ D, (∃ x, D x = none) → g D = 0) : ∑ D, g D = ∑ H : X → Y, g (tableDB H) := by
  rw [← Finset.sum_image (f := g) (fun H _ H' _ h => tableDB_injective h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun D _ hD => hg D ?_).symm
  rcases exists_table_or_bot D with ⟨H, rfl⟩ | hb
  · exact absurd (Finset.mem_image.2 ⟨H, Finset.mem_univ _, rfl⟩) hD
  · exact hb

lemma norm_sq_purRun_table (A : Algorithm (Work X Y k Z)) (t : ℕ) (H : X → Y)
    (v : Work X Y k Z) :
    ‖purRun A t (v, tableDB H)‖ ^ 2 =
      ‖A.stateAfter (stdQuery k Z H) t v‖ ^ 2 / Fintype.card (X → Y) := by
  rw [purRun_eq, purMix_table, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

lemma purRun_bot (A : Algorithm (Work X Y k Z)) (t : ℕ) (v : Work X Y k Z) {D : X → Option Y}
    (hD : ∃ x, D x = none) : purRun A t (v, D) = 0 := by
  rw [purRun_eq]
  exact purMix_bot _ v hD

/-- The standard-oracle probability through the purified run. -/
lemma probStd_eq (A : Algorithm (Work X Y k Z)) (succ : (X → Y) → Work X Y k Z → Prop)
    [∀ H v, Decidable (succ H v)] :
    probStd A succ = ∑ v, ∑ H : X → Y,
      if succ H v then ‖purRun A A.queries (v, tableDB H)‖ ^ 2 else 0 := by
  unfold probStd
  rw [Finset.sum_div, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [norm_sq_purRun_table, Algorithm.finalState]
  split_ifs <;> simp

/-- The purified run's slice at the workspace label `v`, a vector of `ℂ[𝔥]`. -/
def slice (A : Algorithm (Work X Y k Z)) (v : Work X Y k Z) : EuclideanSpace ℂ (X → Y) :=
  WithLp.toLp 2 fun H => purRun A A.queries (v, tableDB H)

lemma compRun_eq_compress (A : Algorithm (Work X Y k Z)) (v : Work X Y k Z) (D : X → Option Y) :
    compRun A A.queries (v, D) = compress (slice A v) D := by
  rw [compRun_eq, opAct_compOn_apply]
  rw [sum_tables (fun D' => (comp : Matrix (X → Option Y) (X → Option Y) ℂ) D D' *
    purRun A A.queries (v, D')) fun D' hD' => by
      simp only
      rw [purRun_bot A _ v hD', mul_zero]]
  rfl

lemma stdQuery_mem (H : X → Y) : stdQuery k Z H ∈ Matrix.unitaryGroup (Work X Y k Z) ℂ :=
  xorQuery_mem_unitaryGroup Z _

lemma sum_norm_slice (A : Algorithm (Work X Y k Z)) : ∑ v, ‖slice A v‖ ^ 2 = 1 := by
  simp only [slice, norm_sq_eq_sum, norm_sq_purRun_table]
  rw [Finset.sum_comm]
  have h1 : ∀ H : X → Y, ∑ v, ‖A.stateAfter (stdQuery k Z H) A.queries v‖ ^ 2 /
      Fintype.card (X → Y) = 1 / Fintype.card (X → Y) := by
    intro H
    rw [← Finset.sum_div, ← norm_sq_eq_sum, Algorithm.norm_stateAfter A (stdQuery_mem H)]
    simp
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (X → Y) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

end Probs

/-! ## Averaging -/

/-- If `aᵢ ≤ bᵢ + c dᵢ` then `√(∑ aᵢ²) ≤ √(∑ bᵢ²) + c √(∑ dᵢ²)` (the triangle inequality in `ℓ²`). -/
lemma sqrt_sum_le {ι : Type*} [Fintype ι] (a b d : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i + c * d i) :
    Real.sqrt (∑ i, a i ^ 2) ≤ Real.sqrt (∑ i, b i ^ 2) + c * Real.sqrt (∑ i, d i ^ 2) := by
  have hn : ∀ f : ι → ℝ, ‖(WithLp.toLp 2 f : EuclideanSpace ℝ ι)‖ = Real.sqrt (∑ i, f i ^ 2) := by
    intro f
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  calc Real.sqrt (∑ i, a i ^ 2) ≤ Real.sqrt (∑ i, (b i + c * d i) ^ 2) := by
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ (ha i) (hab i) 2
    _ = ‖(WithLp.toLp 2 b : EuclideanSpace ℝ ι) + c • (WithLp.toLp 2 d : EuclideanSpace ℝ ι)‖ := by
        rw [← hn]
        rfl
    _ ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ ι)‖ + ‖c • (WithLp.toLp 2 d : EuclideanSpace ℝ ι)‖ :=
        norm_add_le _ _
    _ = _ := by
        rw [norm_smul, hn, hn, Real.norm_eq_abs, abs_of_nonneg hc]

/-! ## Corollary 4.2 -/

section Cor

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable {k : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]

lemma norm_sq_projH (ℓ : ℕ) (xs : Fin ℓ → X) (ys : Fin ℓ → Y) (Pi : EuclideanSpace ℂ (X → Y)) :
    ‖projH xs ys Pi‖ ^ 2 = ∑ H : X → Y, if ∀ i, H (xs i) = ys i then ‖Pi H‖ ^ 2 else 0 := by
  rw [norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hc : ∀ i, H (xs i) = ys i <;> simp [projH, hc]

lemma norm_sq_projD (ℓ : ℕ) (xs : Fin ℓ → X) (ys : Fin ℓ → Y)
    (Δ : EuclideanSpace ℂ (X → Option Y)) :
    ‖projD xs ys Δ‖ ^ 2 = ∑ D, if ∀ i, D (xs i) = some (ys i) then ‖Δ D‖ ^ 2 else 0 := by
  rw [norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hc : ∀ i, D (xs i) = some (ys i) <;> simp [projD, hc]

/-- **`CFHL20` Corollary 4.2**. -/
theorem corollary42 (ℓ : ℕ) (A : Algorithm (Work X Y k Z))
    (out : Work X Y k Z → (Fin ℓ → X) × (Fin ℓ → Y))
    (R : (Fin ℓ → X) × (Fin ℓ → Y) → Prop) [DecidablePred R] :
    Real.sqrt (probStd A fun H v => (∀ i, (out v).2 i = H ((out v).1 i)) ∧ R (out v)) ≤
      Real.sqrt (probComp A fun D v => (∀ i, D ((out v).1 i) = some ((out v).2 i)) ∧ R (out v)) +
        Real.sqrt (ℓ / Fintype.card Y) := by
  have hp : (probStd A fun H v => (∀ i, (out v).2 i = H ((out v).1 i)) ∧ R (out v)) =
      ∑ v, (if R (out v) then ‖projH (out v).1 (out v).2 (slice A v)‖ else 0) ^ 2 := by
    rw [probStd_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hR : R (out v)
    · rw [if_pos hR, norm_sq_projH]
      refine Finset.sum_congr rfl fun H _ => ?_
      simp only [hR, and_true, slice, eq_comm (a := (out v).2 _)]
    · simp [hR]
  have hp' : (probComp A fun D v => (∀ i, D ((out v).1 i) = some ((out v).2 i)) ∧ R (out v)) =
      ∑ v, (if R (out v) then ‖projD (out v).1 (out v).2 (compress (slice A v))‖ else 0) ^ 2 := by
    unfold probComp
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hR : R (out v)
    · rw [if_pos hR, norm_sq_projD]
      refine Finset.sum_congr rfl fun D _ => ?_
      simp only [hR, and_true]
      rw [compRun_eq_compress]
    · simp [hR]
  rw [hp, hp']
  have hs := sum_norm_slice A
  calc _ ≤ Real.sqrt (∑ v, (if R (out v) then ‖projD (out v).1 (out v).2
          (compress (slice A v))‖ else 0) ^ 2) +
        Real.sqrt (ℓ / Fintype.card Y) * Real.sqrt (∑ v, ‖slice A v‖ ^ 2) := by
        apply sqrt_sum_le _ _ _ _ (Real.sqrt_nonneg _)
        · intro v
          split_ifs <;> simp
        · intro v
          split_ifs
          · exact lemma41_any _ _ _
          · rw [zero_add]
            positivity
    _ = _ := by rw [hs, Real.sqrt_one, mul_one]

/-- **`CFHL20` Lemma 4.1** as stated (normalized `|Π⟩`, distinct points). -/
theorem lemma41 (ℓ : ℕ) (xs : Fin ℓ → X) (ys : Fin ℓ → Y) (Pi : EuclideanSpace ℂ (X → Y))
    (hxs : Function.Injective xs) (hPi : ‖Pi‖ = 1) :
    ‖projH xs ys Pi‖ ≤ ‖projD xs ys (compress Pi)‖ + Real.sqrt (ℓ / Fintype.card Y) := by
  have := lemma41_hom xs hxs ys Pi
  rwa [hPi, mul_one] at this

end Cor

end

end QCertBench.COMPORACLE
