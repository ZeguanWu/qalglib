import QCertBench.QUERYPOLY.Model

/-!
# QUERYPOLY: making a polynomial multilinear, and real and imaginary parts

Two local steps of the proofs of `BBCMW01` Lemmas 4.1 and 4.2 (§4.1, p. 5):

* "We can make these polynomials multilinear without affecting their values on `X ∈ {0, 1}^N`, by
  replacing all `x_i^k` by `x_i`." `mlin p` replaces, in every monomial of `p`, every exponent
  `k ≥ 1` by `1`. It is multilinear (`isMultilinear_mlin`), its degree is at most that of `p`
  (`totalDegree_mlin_le`, a local derivation: each monomial's degree can only drop), and it has the
  values of `p` at every point with coordinates in `{0, 1}` (`eval_mlin`).
* "If we split `p_k` into its real and imaginary parts as `p_k(X) = pr_k(X) + i · pi_k(X)`, where
  `pr_k` and `pi_k` are real-valued polynomials of degree `≤ T` …". `reP p` and `imP p` take the real
  and imaginary parts of the coefficients; at real points they give the real and imaginary parts of
  the value (`eval_reP`, `eval_imP`), and their degree is at most that of `p`.
-/

namespace QCertBench.QUERYPOLY

open MvPolynomial

noncomputable section

/-! ## Multilinear closure facts -/

section Closure

variable {σ R : Type*} [CommSemiring R]

lemma isMultilinear_monomial (s : σ →₀ ℕ) (c : R) (hs : ∀ i, s i ≤ 1) :
    IsMultilinear (monomial s c) := by
  intro m hm i
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  exact hs i

lemma IsMultilinear.add [DecidableEq σ] {p q : MvPolynomial σ R} (hp : IsMultilinear p)
    (hq : IsMultilinear q) : IsMultilinear (p + q) := by
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hp m h
  · exact hq m h

lemma isMultilinear_zero : IsMultilinear (0 : MvPolynomial σ R) := by
  intro m hm
  simp at hm

lemma isMultilinear_sum {ι : Type*} [DecidableEq σ] (t : Finset ι) (f : ι → MvPolynomial σ R)
    (hf : ∀ j ∈ t, IsMultilinear (f j)) : IsMultilinear (∑ j ∈ t, f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isMultilinear_zero
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

end Closure

/-! ## `mlin`: replacing all `x_i^k` by `x_i` -/

section Mlin

variable {σ R : Type*} [CommSemiring R]

/-- The exponents `min (m i) 1`: every `x_i^k` with `k ≥ 1` becomes `x_i`. -/
def sqfree (m : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.mapRange (fun n => min n 1) (by simp) m

lemma sqfree_apply (m : σ →₀ ℕ) (i : σ) : sqfree m i = min (m i) 1 :=
  Finsupp.mapRange_apply (hf := by simp)

/-- **`BBCMW01` §4.1, p. 5**: "replacing all `x_i^k` by `x_i`" in every monomial of `p`. -/
def mlin (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ p.support, monomial (sqfree m) (p.coeff m)

theorem isMultilinear_mlin (p : MvPolynomial σ R) : IsMultilinear (mlin p) := by
  classical
  exact isMultilinear_sum _ _ fun m _ =>
    isMultilinear_monomial _ _ fun i => by rw [sqfree_apply]; exact min_le_right _ _

lemma degree_sqfree_le (m : σ →₀ ℕ) :
    ((sqfree m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [sqfree, Finsupp.sum_mapRange_index (fun _ => rfl)]
  exact Finsupp.sum_le_sum fun _ _ => min_le_left _ _

theorem totalDegree_mlin_le (p : MvPolynomial σ R) : (mlin p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((degree_sqfree_le m).trans (le_totalDegree hm))

/-- At a point with coordinates in `{0, 1}`, `mlin p` and `p` have the same value. -/
theorem eval_mlin (x : σ → R) (hx : ∀ i, x i = 0 ∨ x i = 1) (p : MvPolynomial σ R) :
    eval x (mlin p) = eval x p := by
  conv_rhs => rw [p.as_sum]
  rw [mlin, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, eval_monomial, sqfree, Finsupp.prod_mapRange_index (h := fun n e => x n ^ e) (fun _ => pow_zero _)]
  congr 1
  refine Finsupp.prod_congr fun i hi => ?_
  have hm : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  rw [min_eq_right (Nat.one_le_iff_ne_zero.mpr hm), pow_one]
  rcases hx i with h | h
  · rw [h, zero_pow hm]
  · rw [h, one_pow]

end Mlin

/-! ## Real and imaginary parts of the coefficients -/

section Parts

variable {σ : Type*}

/-- The real parts of the coefficients, the source's `pr_k`. -/
def reP (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ p.support, monomial m (p.coeff m).re

/-- The imaginary parts of the coefficients, the source's `pi_k`. -/
def imP (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ p.support, monomial m (p.coeff m).im

lemma coeff_reP (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) : (reP p).coeff m = (p.coeff m).re := by
  classical
  rw [reP, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, Complex.zero_re]

lemma coeff_imP (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) : (imP p).coeff m = (p.coeff m).im := by
  classical
  rw [imP, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, Complex.zero_im]

lemma support_reP_subset (p : MvPolynomial σ ℂ) : (reP p).support ⊆ p.support := by
  intro m hm
  rw [mem_support_iff] at hm ⊢
  intro h
  exact hm (by rw [coeff_reP, h, Complex.zero_re])

lemma support_imP_subset (p : MvPolynomial σ ℂ) : (imP p).support ⊆ p.support := by
  intro m hm
  rw [mem_support_iff] at hm ⊢
  intro h
  exact hm (by rw [coeff_imP, h, Complex.zero_im])

theorem totalDegree_reP_le (p : MvPolynomial σ ℂ) : (reP p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_reP_subset p)

theorem totalDegree_imP_le (p : MvPolynomial σ ℂ) : (imP p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_imP_subset p)

lemma prod_ofReal (x : σ → ℝ) (m : σ →₀ ℕ) :
    (∏ i ∈ m.support, ((x i : ℂ)) ^ m i) = ((∏ i ∈ m.support, x i ^ m i : ℝ) : ℂ) := by
  push_cast
  rfl

/-- At a real point, `reP p` gives the real part of the value of `p`. -/
theorem eval_reP (x : σ → ℝ) (p : MvPolynomial σ ℂ) :
    eval x (reP p) = (eval (fun i => (x i : ℂ)) p).re := by
  rw [eval_eq, eval_eq, Complex.re_sum,
    Finset.sum_subset (support_reP_subset p) fun m _ hm => by
      rw [notMem_support_iff.mp hm, zero_mul]]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_reP, prod_ofReal, Complex.re_mul_ofReal]

/-- At a real point, `imP p` gives the imaginary part of the value of `p`. -/
theorem eval_imP (x : σ → ℝ) (p : MvPolynomial σ ℂ) :
    eval x (imP p) = (eval (fun i => (x i : ℂ)) p).im := by
  rw [eval_eq, eval_eq, Complex.im_sum,
    Finset.sum_subset (support_imP_subset p) fun m _ hm => by
      rw [notMem_support_iff.mp hm, zero_mul]]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_imP, prod_ofReal, Complex.im_mul_ofReal]

end Parts

end

end QCertBench.QUERYPOLY
