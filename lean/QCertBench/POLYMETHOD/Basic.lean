import QCertBench.POLYMETHOD.Statement
import QCertBench.QUERYPOLY.Main
import QCertBench.SYMMPOLY.Statement

/-!
# POLYMETHOD: probabilities, multilinear polynomials, weights, symmetrization

* `sum_norm_sq_final`, `accProb_add_compl`, `accProb_le_one`: the final state is a unit vector;
* `amp_eq_zero_of_accProb_eq_zero`, `exists_amp_ne_zero`: amplitudes in a set of probability `0`
  vanish, and a set of positive probability has a nonzero amplitude;
* `isMultilinear_iff`: multilinear iff every `degreeOf` is at most `1`, with the closure lemmas;
* `orPoly`, `parityPoly`: `1 − ∏(1 − x_i)` and `(1 − ∏(1 − 2x_i))/2`, multilinear of degree at most
  `N`, representing OR and PARITY;
* `weight_comp`, `weight_ptW`: `|π(X)| = |X|`, and a point of each weight `k ≤ N`;
* `sym_avg`: item SYMMPOLY's `SymValue` and `Lemma32` give a single-variate `q` of degree at most
  `deg p` with `q(|X|)` the average of `p` over the permutations of `X`; `avg_eq`, `avg_gt`,
  `avg_mem_Icc` bound such averages; `card_le_natDegree`: roots against degree.
-/

namespace QCertBench.POLYMETHOD

open MvPolynomial QCertBench.ADVPOS QCertBench.QUERYPOLY QCertBench.SYMMPOLY Finset

noncomputable section

/-! ## Probabilities -/

section Prob

variable {N : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]

lemma accProb_nonneg (A : Algorithm (Fin N × Fin 2 × Z)) (B : Finset (Fin N × Fin 2 × Z))
    (x : Fin N → Fin 2) : 0 ≤ accProb A B x :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma sum_norm_sq_final (A : Algorithm (Fin N × Fin 2 × Z)) (x : Fin N → Fin 2) :
    ∑ k, ‖A.finalState (bitQuery Z x) k‖ ^ 2 = 1 := by
  have h := A.norm_stateAfter (xorQuery_mem_unitaryGroup Z x) A.queries
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  exact h

lemma accProb_add_compl (A : Algorithm (Fin N × Fin 2 × Z)) (B : Finset (Fin N × Fin 2 × Z))
    (x : Fin N → Fin 2) : accProb A B x + accProb A Bᶜ x = 1 := by
  rw [accProb, accProb, probIn, probIn, Finset.sum_add_sum_compl]
  exact sum_norm_sq_final A x

lemma accProb_le_one (A : Algorithm (Fin N × Fin 2 × Z)) (B : Finset (Fin N × Fin 2 × Z))
    (x : Fin N → Fin 2) : accProb A B x ≤ 1 := by
  linarith [accProb_add_compl A B x, accProb_nonneg A Bᶜ x]

lemma amp_eq_zero_of_accProb_eq_zero {A : Algorithm (Fin N × Fin 2 × Z)}
    {B : Finset (Fin N × Fin 2 × Z)} {x : Fin N → Fin 2} (h : accProb A B x = 0) {k}
    (hk : k ∈ B) : A.finalState (bitQuery Z x) k = 0 := by
  rw [accProb, probIn, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h
  have := h k hk
  simpa using this

lemma exists_amp_ne_zero {A : Algorithm (Fin N × Fin 2 × Z)} {B : Finset (Fin N × Fin 2 × Z)}
    {x : Fin N → Fin 2} (h : 0 < accProb A B x) :
    ∃ k ∈ B, A.finalState (bitQuery Z x) k ≠ 0 := by
  by_contra hne
  push_neg at hne
  have : accProb A B x = 0 := by
    rw [accProb, probIn]
    exact Finset.sum_eq_zero fun k hk => by rw [hne k hk]; simp
  linarith

/-- **Lemma 4.2** (item QUERYPOLY) for the networks of this item. -/
lemma lemma42_fin (A : Algorithm (Fin N × Fin 2 × Z)) (B : Finset (Fin N × Fin 2 × Z)) :
    ∃ Q : MvPolynomial (Fin N) ℝ, IsMultilinear Q ∧ Q.totalDegree ≤ 2 * A.queries ∧
      ∀ x : Fin N → Fin 2, eval (cube ℝ x) Q = accProb A B x :=
  lemma42_claim (Fin N) Z A B

end Prob

/-! ## Multilinear polynomials -/

section Multilinear

variable {σ R : Type*} [CommRing R]

lemma isMultilinear_iff (p : MvPolynomial σ R) : IsMultilinear p ↔ ∀ i, degreeOf i p ≤ 1 := by
  constructor
  · intro h i
    exact degreeOf_le_iff.2 fun m hm => h m hm i
  · intro h m hm i
    exact (monomial_le_degreeOf i hm).trans (h i)

lemma ml_add {p q : MvPolynomial σ R} (hp : IsMultilinear p) (hq : IsMultilinear q) :
    IsMultilinear (p + q) := by
  rw [isMultilinear_iff] at *
  exact fun i => (degreeOf_add_le i p q).trans (max_le (hp i) (hq i))

lemma ml_sub {p q : MvPolynomial σ R} (hp : IsMultilinear p) (hq : IsMultilinear q) :
    IsMultilinear (p - q) := by
  rw [isMultilinear_iff] at *
  exact fun i => (degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))

lemma ml_C_mul {p : MvPolynomial σ R} (hp : IsMultilinear p) (c : R) :
    IsMultilinear (C c * p) := by
  rw [isMultilinear_iff] at *
  exact fun i => (degreeOf_C_mul_le p i c).trans (hp i)

lemma ml_C (c : R) : IsMultilinear (C c : MvPolynomial σ R) := by
  rw [isMultilinear_iff]
  intro i
  rw [degreeOf_C]
  exact Nat.zero_le _

lemma ml_one : IsMultilinear (1 : MvPolynomial σ R) := by
  have := ml_C (σ := σ) (1 : R)
  rwa [C_1] at this

lemma ml_prod_affine [DecidableEq σ] [Fintype σ] [Nontrivial R] (a b : R) :
    IsMultilinear (∏ j : σ, (C a - C b * X j) : MvPolynomial σ R) := by
  rw [isMultilinear_iff]
  intro i
  refine (degreeOf_prod_le i _ _).trans ?_
  have hle : ∀ j, degreeOf i (C a - C b * X j : MvPolynomial σ R) ≤ if j = i then 1 else 0 := by
    intro j
    refine (degreeOf_sub_le i _ _).trans (max_le ?_ ?_)
    · rw [degreeOf_C]
      exact Nat.zero_le _
    · refine (degreeOf_C_mul_le _ i b).trans ?_
      rw [degreeOf_le_iff]
      intro m hm
      rw [support_X, Finset.mem_singleton] at hm
      subst hm
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji, Finsupp.single_apply]
  calc ∑ j, degreeOf i (C a - C b * X j : MvPolynomial σ R)
      ≤ ∑ j, (if j = i then 1 else 0) := Finset.sum_le_sum fun j _ => hle j
    _ = 1 := by simp

lemma totalDegree_prod_affine_le [Fintype σ] [Nontrivial R] (a b : R) :
    (∏ j : σ, (C a - C b * X j) : MvPolynomial σ R).totalDegree ≤ Fintype.card σ := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ j : σ, (C a - C b * X j : MvPolynomial σ R).totalDegree ≤ ∑ _j : σ, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · simp
        · refine (totalDegree_mul _ _).trans ?_
          simp only [totalDegree_C, zero_add]
          exact (totalDegree_X j).le
    _ = Fintype.card σ := by simp

end Multilinear

/-! ## OR and PARITY as polynomials -/

section Polys

variable {N : ℕ}

lemma cube_eq (x : Fin N → Fin 2) (i : Fin N) : cube ℝ x i = if x i = 1 then 1 else 0 := by
  unfold cube
  rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]

/-- `1 − ∏(1 − x_i)`, which represents OR (§3.1). -/
def orPoly (N : ℕ) : MvPolynomial (Fin N) ℝ := 1 - ∏ j : Fin N, (C 1 - C 1 * X j)

lemma orPoly_ml (N : ℕ) : IsMultilinear (orPoly N) := ml_sub ml_one (ml_prod_affine 1 1)

lemma orPoly_deg (N : ℕ) : (orPoly N).totalDegree ≤ N := by
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  have := totalDegree_prod_affine_le (σ := Fin N) (R := ℝ) 1 1
  simpa using this

lemma orPoly_rep (N : ℕ) : Represents (orPoly N) (orFun N) := by
  intro x
  rw [orPoly, eval_sub, map_one, eval_prod]
  simp only [eval_sub, eval_mul, eval_C, eval_X, one_mul, cube_eq]
  by_cases h : ∃ i, x i = 1
  · obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_pos hi]; ring), orFun,
      if_pos ⟨i, hi⟩, bitR]
    simp
  · push_neg at h
    rw [Finset.prod_eq_one fun i _ => by rw [if_neg (h i)]; ring, orFun, if_neg (by push_neg; exact h),
      bitR]
    simp

/-- `(1 − ∏(1 − 2x_i))/2`, which represents PARITY. -/
def parityPoly (N : ℕ) : MvPolynomial (Fin N) ℝ :=
  C (1 / 2) * (1 - ∏ j : Fin N, (C 1 - C 2 * X j))

lemma parityPoly_ml (N : ℕ) : IsMultilinear (parityPoly N) :=
  ml_C_mul (ml_sub ml_one (ml_prod_affine 1 2)) _

lemma parityPoly_deg (N : ℕ) : (parityPoly N).totalDegree ≤ N := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  have := totalDegree_prod_affine_le (σ := Fin N) (R := ℝ) 1 2
  simpa using this

lemma parityPoly_rep (N : ℕ) : Represents (parityPoly N) (parityFun N) := by
  intro x
  rw [parityPoly, eval_mul, eval_C, eval_sub, map_one, eval_prod]
  simp only [eval_sub, eval_mul, eval_C, eval_X, cube_eq]
  have hp : ∏ i : Fin N, (1 - 2 * (if x i = 1 then (1 : ℝ) else 0)) =
      (-1) ^ (Finset.univ.filter fun i => x i = 1).card := by
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> norm_num
  rw [hp, parityFun, bitR]
  change _ = (((if Odd (SYMMPOLY.weight x) then (1 : Fin 2) else 0 : Fin 2) : ℕ) : ℝ)
  rw [SYMMPOLY.weight]
  rcases Nat.even_or_odd (Finset.univ.filter fun i => x i = 1).card with he | ho
  · rw [he.neg_one_pow, if_neg (Nat.not_odd_iff_even.2 he)]
    norm_num
  · rw [ho.neg_one_pow, if_pos ho]
    norm_num

end Polys

/-! ## Weights -/

section Weights

variable {N : ℕ}

lemma weight_comp (x : Fin N → Fin 2) (π : Equiv.Perm (Fin N)) :
    SYMMPOLY.weight (x ∘ π) = SYMMPOLY.weight x := by
  simp only [SYMMPOLY.weight, Finset.card_filter]
  exact Equiv.sum_comp π (fun i => if x i = 1 then 1 else 0)

/-- A point of weight `k`: `x_i = 1` iff `i < k`. -/
def ptW (N k : ℕ) : Fin N → Fin 2 := fun i => if (i : ℕ) < k then 1 else 0

lemma weight_ptW {k : ℕ} (hk : k ≤ N) : SYMMPOLY.weight (ptW N k) = k := by
  rw [SYMMPOLY.weight]
  have e : (Finset.univ.filter fun i : Fin N => ptW N k i = 1) =
      Finset.univ.filter fun i : Fin N => (i : ℕ) < k := by
    ext i
    by_cases h : (i : ℕ) < k <;> simp [ptW, h]
  rw [e, Fin.card_filter_val_lt, min_eq_right hk]

lemma weight_le (x : Fin N → Fin 2) : SYMMPOLY.weight x ≤ N := by
  rw [SYMMPOLY.weight]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- A symmetric function is its value at `ptW N |X|`. -/
lemma sym_eq_ptW {f : BoolFun N} (hf : IsSymmetricFn f) (x : Fin N → Fin 2) :
    f x = f (ptW N (SYMMPOLY.weight x)) :=
  hf _ _ (weight_ptW (weight_le x)).symm

end Weights

/-! ## Symmetrization -/

section Sym

variable {N : ℕ}

/-- Item SYMMPOLY's Lemma 3.2 with the definition of `p^{sym}`: `q(|X|)` is the average of `p` over
the permutations of `X`. -/
lemma sym_avg (hSV : SymValue) (hL : SYMMPOLY.Lemma32) (p : MvPolynomial (Fin N) ℝ)
    (hp : IsMultilinear p) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ p.totalDegree ∧ ∀ x : Fin N → Fin 2,
      q.eval (SYMMPOLY.weight x : ℝ) =
        (∑ π : Equiv.Perm (Fin N), eval (cube ℝ (x ∘ π)) p) / (N.factorial : ℝ) := by
  obtain ⟨q, hq, hqx⟩ := hL N p hp
  refine ⟨q, hq, fun x => ?_⟩
  rw [← hqx x, hSV]
  rfl

lemma card_perm_fin : (Finset.univ : Finset (Equiv.Perm (Fin N))).card = N.factorial := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

lemma avg_eq {g : Equiv.Perm (Fin N) → ℝ} {c : ℝ} (h : ∀ π, g π = c) :
    (∑ π, g π) / (N.factorial : ℝ) = c := by
  have hf : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  rw [Finset.sum_congr rfl fun π _ => h π, Finset.sum_const, card_perm_fin, nsmul_eq_mul]
  field_simp

lemma avg_gt {g : Equiv.Perm (Fin N) → ℝ} {a : ℝ} (h : ∀ π, a < g π) :
    a < (∑ π, g π) / (N.factorial : ℝ) := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [lt_div_iff₀ hf]
  have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Equiv.Perm (Fin N)))
    (fun π _ => h π)
  rw [Finset.sum_const, card_perm_fin, nsmul_eq_mul] at this
  linarith

lemma avg_mem_Icc {g : Equiv.Perm (Fin N) → ℝ} {a b : ℝ} (h : ∀ π, a ≤ g π ∧ g π ≤ b) :
    a ≤ (∑ π, g π) / (N.factorial : ℝ) ∧ (∑ π, g π) / (N.factorial : ℝ) ≤ b := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h1 := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => (h π).1
  have h2 := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => (h π).2
  rw [Finset.sum_const, card_perm_fin, nsmul_eq_mul] at h1 h2
  constructor
  · rw [le_div_iff₀ hf]
    linarith
  · rw [div_le_iff₀ hf]
    linarith

lemma card_le_natDegree {q : Polynomial ℝ} (hq : q ≠ 0) (S : Finset ℝ)
    (h : ∀ s ∈ S, q.eval s = 0) : S.card ≤ q.natDegree :=
  Polynomial.card_le_degree_of_subset_roots fun s hs => (Polynomial.mem_roots hq).2 (h s hs)

end Sym

end

end QCertBench.POLYMETHOD
