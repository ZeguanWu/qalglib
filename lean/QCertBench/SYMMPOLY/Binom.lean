import QCertBench.SYMMPOLY.Statement

/-!
# SYMMPOLY: binomial coefficients

* `EsymmValue`: `V_j(X) = ∑_{|t| = j} ∏_{i ∈ t} x_i`, and on `X ∈ {0, 1}^N` the product is `1` exactly when
  `t` lies in the set of ones of `X`. So `V_j(X)` counts the `j`-subsets of that set, `(|X| choose j)`
  (Mathlib's `Finset.card_powersetCard`).
* `ChoosePoly`: `∏_{i < j} (k − i)` is Mathlib's `descPochhammer ℝ j`, of degree `j`, whose value at a
  natural number `k` is `k.descFactorial j = j! (k choose j)`.
-/

namespace QCertBench.SYMMPOLY

open MvPolynomial QCertBench.QUERYPOLY Finset

noncomputable section

/-- **`EsymmValue`**: `V_j(X) = (|X| choose j)` on `{0, 1}^N`. -/
theorem esymmValue : EsymmValue := by
  intro N j x
  classical
  set ones := univ.filter fun i : Fin N => x i = 1 with hones
  have hprod : ∀ t : Finset (Fin N), ∏ i ∈ t, cube ℝ x i = if t ⊆ ones then 1 else 0 := by
    intro t
    split_ifs with ht
    · refine Finset.prod_eq_one fun i hi => ?_
      have h1 : x i = 1 := by simpa [hones] using ht hi
      simp [cube, h1]
    · obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp ht
      refine Finset.prod_eq_zero hi ?_
      have h0 : x i = 0 := by
        have hne : x i ≠ 1 := by simpa [hones] using hni
        revert hne
        generalize x i = a
        fin_cases a <;> simp
      simp [cube, h0]
  rw [esymm, map_sum]
  simp only [map_prod, eval_X, hprod]
  rw [Finset.sum_boole]
  have hfilter : (powersetCard j univ).filter (fun t => t ⊆ ones) = powersetCard j ones := by
    ext t
    simp [mem_powersetCard, and_comm]
  rw [hfilter, Finset.card_powersetCard]
  rfl

/-- `∏_{i < j} (X − i)` is the falling factorial `descPochhammer ℝ j`. -/
lemma prod_eq_descPochhammer (j : ℕ) :
    ∏ i ∈ range j, (Polynomial.X - Polynomial.C (i : ℝ)) = descPochhammer ℝ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ih, descPochhammer_succ_right]
    simp

/-- **`ChoosePoly`**: `chooseP j` has degree `j` and value `(k choose j)` at every natural `k`. -/
theorem choosePoly : ChoosePoly := by
  intro j
  have hc : ((j.factorial : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast j.factorial_ne_zero)
  refine ⟨?_, fun k => ?_⟩
  · rw [chooseP, Polynomial.natDegree_C_mul hc, prod_eq_descPochhammer, descPochhammer_natDegree]
  · rw [chooseP, Polynomial.eval_mul, Polynomial.eval_C, prod_eq_descPochhammer,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast j.factorial_ne_zero), one_mul]

end

end QCertBench.SYMMPOLY
