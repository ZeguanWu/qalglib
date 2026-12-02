import QCertBench.SYMMPOLY.Statement
import QCertBench.QUERYPOLY.Multilin

/-!
# SYMMPOLY: sanity checks

Not part of the proof. These show that the hypotheses of the claims can hold and that the definitions
mean what `BBCMW01` p. 3 says:

* `hyps`: the hypothesis of `SymExpansion` and `Lemma32` (a multilinear `p`) holds for OR's polynomial
  `1 − (1 − x₀)(1 − x₁)` on `N = 2`, for every constant, and for `0`.
* `or_values`, `sym_orPoly`, `or_example`: on `N = 2`, OR's polynomial represents OR, is its own
  symmetrization, and `p^{sym}(X) = q(|X|)` with `q = chooseP 1 − chooseP 2`, `q(k) = k − (k choose 2)`
  (degree `2`, the degree of `p`).
* `sym_C`, `const_example`: a constant polynomial (the constant Boolean function) is its own
  symmetrization, with `q` the same constant.
* `sym_X_sub_X`, `lower_example`: the source's example "if `p = x₀ − x₁`, then `p^{sym} = 0`", for every
  `N ≥ 2`; there the degree drops from `1` to `0`.
* `weight_zero`, `weight_one`: `|0…0| = 0` and `|1…1| = N`.
-/

namespace QCertBench.SYMMPOLY.Sanity

open MvPolynomial QCertBench.QUERYPOLY QCertBench.SYMMPOLY

noncomputable section

/-- OR's polynomial on `N = 2` (`BBCMW01` p. 3: "`1 − (1 − x₀)(1 − x₁)…(1 − x_{N−1})` represents
OR"). -/
def orPoly : MvPolynomial (Fin 2) ℝ :=
  1 - (1 - X 0) * (1 - X 1)

/-- `orPoly` as a sum of three monomials with exponents at most `1`. -/
lemma orPoly_eq : orPoly =
    monomial (Finsupp.single 0 1) 1 + monomial (Finsupp.single 1 1) 1 +
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (-1) := by
  have hx0 : (X 0 : MvPolynomial (Fin 2) ℝ) = monomial (Finsupp.single 0 1) 1 := rfl
  have hx1 : (X 1 : MvPolynomial (Fin 2) ℝ) = monomial (Finsupp.single 1 1) 1 := rfl
  have h : (monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (-1 : ℝ)) = -(X 0 * X 1) := by
    rw [hx0, hx1, monomial_mul_monomial, mul_one, ← map_neg]
  rw [h, ← hx0, ← hx1, orPoly]
  ring

/-- **The hypothesis of `SymExpansion` and `Lemma32` holds**: OR's polynomial, every constant and `0`
are multilinear. -/
theorem hyps : IsMultilinear orPoly ∧ (∀ (N : ℕ) (c : ℝ), IsMultilinear (C c : MvPolynomial (Fin N) ℝ)) ∧
    ∀ N : ℕ, IsMultilinear (0 : MvPolynomial (Fin N) ℝ) := by
  refine ⟨?_, fun N c => ?_, fun N => isMultilinear_zero⟩
  · rw [orPoly_eq]
    refine IsMultilinear.add (IsMultilinear.add ?_ ?_) ?_ <;> refine isMultilinear_monomial _ _ ?_ <;>
      intro i <;> fin_cases i <;> simp
  · rw [← monomial_zero']
    exact isMultilinear_monomial _ _ fun i => by simp

/-- The values of `cube ℝ x` are `0` or `1`. -/
lemma cube_apply {N : ℕ} (x : Fin N → Fin 2) (i : Fin N) : cube ℝ x i = ((x i : ℕ) : ℝ) := rfl

/-- `x : Fin 2 → Fin 2` is `![x 0, x 1]`. -/
lemma eq_vec (x : Fin 2 → Fin 2) : x = ![x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

/-- On `N = 2`, `|X| = x₀ + x₁`. -/
lemma weight_two (x : Fin 2 → Fin 2) : weight x = (x 0 : ℕ) + (x 1 : ℕ) := by
  rw [weight, Finset.card_filter, Fin.sum_univ_two]
  generalize x 0 = a
  generalize x 1 = b
  fin_cases a <;> fin_cases b <;> rfl

/-- **`orPoly` represents OR** on `{0, 1}²`. -/
theorem or_values (x : Fin 2 → Fin 2) :
    eval (cube ℝ x) orPoly = if weight x = 0 then 0 else 1 := by
  rw [weight_two]
  simp only [orPoly, map_sub, map_mul, map_one, eval_X, cube]
  generalize x 0 = a
  generalize x 1 = b
  fin_cases a <;> fin_cases b <;> norm_num

/-- Every permutation of `Fin 2` is the identity or the swap. -/
lemma perm_two (π : Equiv.Perm (Fin 2)) : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
  have h : π 0 ≠ π 1 := fun h => absurd (π.injective h) (by decide)
  rcases Fin.exists_fin_two.mp ⟨π 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨π 1, rfl⟩ with h1 | h1 <;> simp_all

/-- A polynomial fixed by every permutation is its own symmetrization. -/
lemma sym_of_fixed {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (h : ∀ π : Equiv.Perm (Fin N), rename π p = p) :
    sym p = p := by
  rw [sym, Finset.sum_congr rfl fun π _ => h π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast N.factorial_ne_zero), one_smul]

/-- **OR's polynomial is its own symmetrization.** -/
theorem sym_orPoly : sym orPoly = orPoly := by
  refine sym_of_fixed _ fun π => ?_
  rcases perm_two π with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp only [orPoly, map_sub, map_mul, map_one, rename_X, h0, h1] <;> ring

/-- `chooseP 1 = k`. -/
lemma chooseP_one : chooseP 1 = Polynomial.X := by
  simp [chooseP]

/-- `chooseP 2 = k(k − 1)/2`. -/
lemma chooseP_two :
    chooseP 2 = Polynomial.C (1 / 2 : ℝ) * (Polynomial.X * (Polynomial.X - Polynomial.C 1)) := by
  simp [chooseP, Finset.prod_range_succ]

/-- **Lemma 3.2 on OR, `N = 2`**: `p^{sym}(X) = q(|X|)` with `q(k) = k − (k choose 2)`, of degree `2`,
the degree of OR's polynomial. -/
theorem or_example (x : Fin 2 → Fin 2) :
    eval (cube ℝ x) (sym orPoly) = (chooseP 1 - chooseP 2).eval (weight x : ℝ) := by
  rw [sym_orPoly, or_values, Polynomial.eval_sub, chooseP_one, chooseP_two, weight_two]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub]
  generalize x 0 = a
  generalize x 1 = b
  fin_cases a <;> fin_cases b <;> norm_num

/-- `q = chooseP 1 − chooseP 2` has degree `2`. -/
theorem or_example_degree : (chooseP 1 - chooseP 2).natDegree = 2 := by
  rw [chooseP_one, chooseP_two]
  compute_degree!

/-- OR's polynomial has degree `2`. -/
theorem orPoly_totalDegree : orPoly.totalDegree = 2 := by
  set m : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 with hm
  have hm2 : (m.sum fun _ e => e) = 2 := by
    rw [hm, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
  have hs (i : Fin 2) : ((Finsupp.single i 1 : Fin 2 →₀ ℕ).sum fun _ e => e) = 1 :=
    Finsupp.sum_single_index rfl
  apply le_antisymm
  · rw [orPoly_eq]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_monomial _ one_ne_zero, hs]
      norm_num
    · rw [totalDegree_monomial _ one_ne_zero, hs]
      norm_num
    · rw [totalDegree_monomial _ (by norm_num), ← hm, hm2]
  · have hne0 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ m := by
      intro h
      have := DFunLike.congr_fun h 1
      simp [hm] at this
    have hne1 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ m := by
      intro h
      have := DFunLike.congr_fun h 0
      simp [hm] at this
    have hc : orPoly.coeff m = -1 := by
      rw [orPoly_eq, MvPolynomial.coeff_add, MvPolynomial.coeff_add, coeff_monomial, coeff_monomial, coeff_monomial,
        if_neg hne0, if_neg hne1, ← hm, if_pos rfl]
      ring
    have hmem : m ∈ orPoly.support := by
      rw [mem_support_iff, hc]
      norm_num
    have h := le_totalDegree hmem
    rwa [hm2] at h

/-- **A constant is its own symmetrization.** -/
theorem sym_C (N : ℕ) (c : ℝ) : sym (C c : MvPolynomial (Fin N) ℝ) = C c :=
  sym_of_fixed _ fun _ => rename_C _ _

/-- **Lemma 3.2 on a constant** (the constant Boolean function): `q` is the same constant. -/
theorem const_example (N : ℕ) (c : ℝ) (x : Fin N → Fin 2) :
    eval (cube ℝ x) (sym (C c : MvPolynomial (Fin N) ℝ)) = (Polynomial.C c).eval (weight x : ℝ) := by
  rw [sym_C, eval_C, Polynomial.eval_C]

/-- **The source's example**: "if `p = x₀ − x₁`, then `p^{sym} = 0`", for every pair of variables and
every `N`. -/
theorem sym_X_sub_X {N : ℕ} (i j : Fin N) : sym (X i - X j : MvPolynomial (Fin N) ℝ) = 0 := by
  set S := ∑ π : Equiv.Perm (Fin N), rename π (X i - X j : MvPolynomial (Fin N) ℝ) with hS
  have hneg : S = -S := by
    conv_lhs => rw [hS, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))]
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have h2 : (2 : ℝ) • S = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hneg]
    exact add_neg_cancel S
  have h0 : S = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [sym, ← hS, h0, smul_zero]

/-- On `N = 2`, `x₀ − x₁` has degree `1` and its symmetrization has degree `0`: "Symmetrizing may
actually lower the degree". -/
theorem lower_example :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 1 ∧
      (sym (X 0 - X 1 : MvPolynomial (Fin 2) ℝ)).totalDegree = 0 := by
  refine ⟨?_, by rw [sym_X_sub_X, totalDegree_zero]⟩
  apply le_antisymm
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · have : (X 0 - X 1 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 1) = 1 := by
      simp [coeff_X', Finsupp.single_eq_single_iff]
    have hm : Finsupp.single (0 : Fin 2) 1 ∈ (X 0 - X 1 : MvPolynomial (Fin 2) ℝ).support := by
      rw [mem_support_iff, this]
      exact one_ne_zero
    simpa using le_totalDegree hm

/-- `|0…0| = 0`. -/
theorem weight_zero (N : ℕ) : weight (fun _ : Fin N => (0 : Fin 2)) = 0 := by
  simp [weight]

/-- `|1…1| = N`. -/
theorem weight_one (N : ℕ) : weight (fun _ : Fin N => (1 : Fin 2)) = N := by
  simp [weight]

end

end QCertBench.SYMMPOLY.Sanity
