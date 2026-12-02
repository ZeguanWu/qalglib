import QCertBench.QUERYPOLY.Statement
import QCertBench.ADVPOS.Basic
import QCertBench.ADVPOS.Sanity

/-!
# QUERYPOLY: sanity checks for the statement

AGENTS.md §3 step 2.3. The statement's hypotheses are only "a network" (and a set `B` of labels), so
they can always hold together. These checks show that the conclusions are not empty or weaker than
printed, on small networks computed by hand:

* **The probability** `probIn ψ B` is the Born probability `outcomeProb` of items `HELSTROM` and
  `ADVPOS` for the measurement of the labels, outcome "in `B`" (`probIn_eq_outcomeProb`).
* **`T = 0`.** With no query the final amplitudes do not depend on the black box, and the conclusion
  of Lemma 4.1 holds with constant polynomials of degree `0` (`noQuery_constant`,
  `noQuery_lemma41`).
* **`N = 1`, one query.** The network `oneQuery` reads the bit into `b`. Its final amplitudes are
  `1 - x₀` and `x₀` (`oneQuery_final`), the conclusion of Lemma 4.1 holds with these degree-`1`
  multilinear polynomials (`oneQuery_lemma41`), and no polynomial of degree `0` gives the amplitude
  `x₀` (`oneQuery_degree_attained`), so the bound `T` cannot be lowered. The probability of reading
  `b = 1` is `x₀`, the one-bit OR (`oneQuery_prob`).
* **Two bits, the definitions.** `x₀x₁` (AND) is multilinear of degree `2`; `x₀²` is not multilinear
  (`and_multilinear`, `and_totalDegree`, `and_eval`, `sq_not_multilinear`).
* **Two bits, one query.** The network `twoBit` rotates the position register by the rotation with
  cosine `3/5`, queries, and rotates again. The probability that the position register is then `0`
  is `49/625 + (288/625)x₀ + (288/625)x₁ - (576/625)x₀x₁` (`twoBit_prob`), a multilinear polynomial
  of degree `2 = 2T` (`twoBit_lemma42`), and no polynomial of degree at most `1` gives it
  (`twoBit_degree_attained`), so the bound `2T` of Lemma 4.2 cannot be lowered to `T`.
-/

namespace QCertBench.QUERYPOLY

open MvPolynomial QCertBench.ADVPOS QCertBench.DENSITY QCertBench.HELSTROM
open scoped Matrix Kronecker

noncomputable section

/-! ## Multilinear polynomials: closure facts used below -/

section Closure

variable {σ R : Type*} [CommSemiring R]

lemma isMultilinear_C (c : R) : IsMultilinear (C c : MvPolynomial σ R) := by
  classical
  intro m hm i
  rw [support_C] at hm
  split_ifs at hm with h
  · simp at hm
  · rw [Finset.mem_singleton] at hm
    simp [hm]

lemma isMultilinear_X [Nontrivial R] (n : σ) : IsMultilinear (X n : MvPolynomial σ R) := by
  classical
  intro m hm i
  rw [support_X, Finset.mem_singleton] at hm
  rw [hm, Finsupp.single_apply]
  split_ifs <;> simp

lemma IsMultilinear.add [DecidableEq σ] {p q : MvPolynomial σ R} (hp : IsMultilinear p)
    (hq : IsMultilinear q) : IsMultilinear (p + q) := by
  intro m hm
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hp m h
  · exact hq m h

lemma IsMultilinear.sub {R : Type*} [CommRing R] [DecidableEq σ] {p q : MvPolynomial σ R}
    (hp : IsMultilinear p) (hq : IsMultilinear q) : IsMultilinear (p - q) := by
  intro m hm
  rcases Finset.mem_union.mp (support_sub σ p q hm) with h | h
  · exact hp m h
  · exact hq m h

lemma IsMultilinear.C_mul {p : MvPolynomial σ R} (hp : IsMultilinear p) (c : R) :
    IsMultilinear (C c * p) := by
  intro m hm
  rw [C_mul'] at hm
  exact hp m (support_smul hm)

lemma totalDegree_C_mul_le (c : R) (p : MvPolynomial σ R) :
    (C c * p).totalDegree ≤ p.totalDegree := by
  rw [C_mul']
  exact totalDegree_smul_le c p

end Closure

/-! ## The probability is the Born rule of `HELSTROM` and `ADVPOS` -/

/-- `probIn ψ B` is the probability `outcomeProb` (item `HELSTROM`, TQI (2.201)) of the outcome
`true` of the measurement of the labels that reports whether the label is in `B` (item `ADVPOS`'s
`labelMeasurement`), performed on the pure state `|ψ⟩⟨ψ|`. -/
theorem probIn_eq_outcomeProb {W : Type*} [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ W)
    (B : Finset W) :
    probIn ψ B = outcomeProb (labelMeasurement (fun w => decide (w ∈ B))) (ketbra ψ) true := by
  have hterm : ∀ w, (star (if decide (w ∈ B) = true then (1 : ℂ) else 0) *
      (ψ w * star (ψ w))).re = if w ∈ B then ‖ψ w‖ ^ 2 else 0 := by
    intro w
    by_cases h : w ∈ B
    · simp only [h, decide_true, ite_true, star_one, one_mul]
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · simp [h]
  simp only [outcomeProb, hsInner, labelMeasurement, Matrix.diagonal_conjTranspose, Matrix.trace,
    Matrix.diag, Matrix.diagonal_mul, ketbra, Matrix.of_apply, Pi.star_apply, Complex.re_sum,
    hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, probIn]

/-! ## No query: constant amplitudes -/

section NoQuery

variable {P Z : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

/-- With `T = 0` the final state is `U₀|0⟩`, the same for every black box. -/
theorem noQuery_constant (A : Algorithm (P × Fin 2 × Z)) (hA : A.queries = 0) (x y : P → Fin 2) :
    A.finalState (bitQuery Z x) = A.finalState (bitQuery Z y) := by
  rw [Algorithm.finalState, Algorithm.finalState, hA, Algorithm.stateAfter_zero,
    Algorithm.stateAfter_zero]

/-- The conclusion of Lemma 4.1 for `T = 0`: constant polynomials, multilinear and of degree `0`. -/
theorem noQuery_lemma41 (A : Algorithm (P × Fin 2 × Z)) (hA : A.queries = 0) :
    ∃ p : P × Fin 2 × Z → MvPolynomial P ℂ,
      (∀ k, IsMultilinear (p k) ∧ (p k).totalDegree ≤ A.queries) ∧
      ∀ (x : P → Fin 2) (k : P × Fin 2 × Z),
        A.finalState (bitQuery Z x) k = eval (cube ℂ x) (p k) := by
  refine ⟨fun k => C (A.finalState (bitQuery Z 0) k), fun k => ⟨isMultilinear_C _, ?_⟩, ?_⟩
  · simp [totalDegree_C]
  · intro x k
    rw [eval_C, noQuery_constant A hA x 0]

end NoQuery

/-! ## One bit, one query -/

/-- The network with `N = 1`, workspace `|i, b⟩` (`Z` a point), start `|0, 0⟩`, `U₀ = U₁ = I`: it
queries the bit into `b`, so it computes `x₀`, the OR (and the identity) of one bit. -/
def oneQuery : Algorithm (Fin 1 × Fin 2 × Unit) where
  zero := (0, 0, ())
  first := 1
  rest := [1]

theorem oneQuery_queries : oneQuery.queries = 1 := rfl

lemma opAct_one {W : Type*} [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ W) :
    opAct (1 : Matrix W W ℂ) ψ = ψ := by
  rw [opAct, map_one]
  rfl

/-- The final state of `oneQuery` is `|0, x₀⟩`. -/
theorem oneQuery_final (x : Fin 1 → Fin 2) (b : Fin 2) :
    oneQuery.finalState (bitQuery Unit x) (0, b, ()) = if b = x 0 then 1 else 0 := by
  rw [Algorithm.finalState, oneQuery_queries, Algorithm.stateAfter_eq]
  simp only [oneQuery, List.take_one, List.head?_cons, Option.toList_some, List.foldl_cons,
    List.foldl_nil, OneMemClass.coe_one, opAct_one]
  rw [xorQuery_single]
  simp [EuclideanSpace.single, Prod.ext_iff]

lemma cube_fin_two {P R : Type*} [Semiring R] (x : P → Fin 2) (i : P) :
    cube R x i = if x i = 1 then 1 else 0 := by
  unfold cube
  rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]

/-- The conclusion of Lemma 4.1 for `oneQuery`: the amplitudes are `1 - x₀` (at `b = 0`) and `x₀`
(at `b = 1`), multilinear polynomials of degree at most `T = 1`. -/
theorem oneQuery_lemma41 :
    ∃ p : Fin 1 × Fin 2 × Unit → MvPolynomial (Fin 1) ℂ,
      (∀ k, IsMultilinear (p k) ∧ (p k).totalDegree ≤ oneQuery.queries) ∧
      ∀ (x : Fin 1 → Fin 2) (k : Fin 1 × Fin 2 × Unit),
        oneQuery.finalState (bitQuery Unit x) k = eval (cube ℂ x) (p k) := by
  refine ⟨fun k => if k.2.1 = 0 then 1 - X 0 else X 0, fun k => ?_, ?_⟩
  · rw [oneQuery_queries]
    dsimp only
    split_ifs
    · refine ⟨(isMultilinear_C 1).sub (isMultilinear_X 0), ?_⟩
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · simp
      · simp [totalDegree_X]
    · exact ⟨isMultilinear_X 0, by simp [totalDegree_X]⟩
  · rintro x ⟨i, b, u⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [oneQuery_final]
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h <;>
      simp [cube, h]

/-- The bound `T = 1` is attained: no polynomial of degree `0` gives the amplitude `x₀` of
`|0, 1⟩`. -/
theorem oneQuery_degree_attained :
    ¬ ∃ p : MvPolynomial (Fin 1) ℂ, p.totalDegree ≤ 0 ∧
      ∀ x : Fin 1 → Fin 2, oneQuery.finalState (bitQuery Unit x) (0, 1, ()) = eval (cube ℂ x) p := by
  rintro ⟨p, hp, hx⟩
  have hC : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hp)
  have h0 := hx (fun _ => 0)
  have h1 := hx (fun _ => 1)
  rw [oneQuery_final, hC, eval_C] at h0 h1
  simp at h0 h1
  rw [← h1] at h0
  exact one_ne_zero h0.symm

/-- The probability of observing `b = 1` is `x₀`, a polynomial of degree `1 ≤ 2T`. -/
theorem oneQuery_prob (x : Fin 1 → Fin 2) :
    probIn (oneQuery.finalState (bitQuery Unit x)) {(0, 1, ())} = eval (cube ℝ x) (X 0) := by
  rw [probIn, Finset.sum_singleton, oneQuery_final, eval_X]
  rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h <;> simp [cube, h]

/-! ## Two bits: the definitions -/

lemma X0X1_eq : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) =
    monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

/-- `x₀x₁` is multilinear. -/
theorem and_multilinear : IsMultilinear (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) := by
  intro m hm i
  rw [X0X1_eq] at hm
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  fin_cases i <;> simp

/-- `x₀x₁` has degree `2`. -/
theorem and_totalDegree : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 2 := by
  rw [X0X1_eq, totalDegree_monomial _ one_ne_zero,
    Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  simp

/-- `x₀x₁` represents AND. -/
theorem and_eval (x : Fin 2 → Fin 2) :
    eval (cube ℝ x) (X 0 * X 1) = if x 0 = 1 ∧ x 1 = 1 then 1 else 0 := by
  rw [eval_mul, eval_X, eval_X, cube_fin_two, cube_fin_two]
  split_ifs <;> simp_all

/-- `x₀²` is not multilinear. -/
theorem sq_not_multilinear : ¬ IsMultilinear (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
  intro h
  have hm : (Finsupp.single (0 : Fin 2) 2) ∈ (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).support := by
    rw [X_pow_eq_monomial, support_monomial]
    simp
  have := h _ hm 0
  simp at this

/-! ## Two bits, one query: the bound `2T` is attained -/

/-- The rotation with cosine `3/5` and sine `4/5`. -/
def rot : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]

lemma rot_mem : rot ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_div₀, map_neg, map_ofNat] <;>
    norm_num

/-- The rotation on the position register, the identity on `b`. -/
def rotIdx : Matrix (Fin 2 × Fin 2 × Unit) (Fin 2 × Fin 2 × Unit) ℂ :=
  rot ⊗ₖ (1 : Matrix (Fin 2 × Unit) (Fin 2 × Unit) ℂ)

lemma rotIdx_mem : rotIdx ∈ Matrix.unitaryGroup (Fin 2 × Fin 2 × Unit) ℂ :=
  Matrix.kronecker_mem_unitary rot_mem (one_mem _)

/-- The network with `N = 2`: start `|0, 0⟩`, rotate the position register, query, rotate again. -/
def twoBit : Algorithm (Fin 2 × Fin 2 × Unit) where
  zero := (0, 0, ())
  first := ⟨rotIdx, rotIdx_mem⟩
  rest := [⟨rotIdx, rotIdx_mem⟩]

theorem twoBit_queries : twoBit.queries = 1 := rfl

/-- The labels with position register `0`. -/
def twoBitB : Finset (Fin 2 × Fin 2 × Unit) := {(0, 0, ()), (0, 1, ())}

/-- The amplitude of `|0, b⟩` at the end of `twoBit`, `(9[x₀ = b] - 16[x₁ = b])/25`. -/
def twoAmp (x : Fin 2 → Fin 2) (b : Fin 2) : ℝ :=
  (9 * (if x 0 = b then 1 else 0) - 16 * (if x 1 = b then 1 else 0)) / 25

theorem twoBit_amp (x : Fin 2 → Fin 2) (b : Fin 2) :
    twoBit.finalState (bitQuery Unit x) (0, b, ()) = (twoAmp x b : ℂ) := by
  rw [Algorithm.finalState, twoBit_queries, Algorithm.stateAfter_eq]
  simp only [twoBit, List.take_one, List.head?_cons, Option.toList_some, List.foldl_cons,
    List.foldl_nil]
  rw [opAct_apply]
  simp only [opAct_apply, opAct_single, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton, rotIdx, Matrix.kronecker_apply, xorQuery,
    Matrix.of_apply, twoAmp]
  generalize x 0 = a
  generalize x 1 = c
  fin_cases a <;> fin_cases c <;> fin_cases b <;>
    simp [rot, Matrix.one_apply, Prod.ext_iff] <;> norm_num

/-- The polynomial `49/625 + (288/625)x₀ + (288/625)x₁ - (576/625)x₀x₁`. -/
def q2 : MvPolynomial (Fin 2) ℝ :=
  C (49 / 625) + C (288 / 625) * X 0 + C (288 / 625) * X 1 - C (576 / 625) * (X 0 * X 1)

theorem twoBit_prob (x : Fin 2 → Fin 2) :
    probIn (twoBit.finalState (bitQuery Unit x)) twoBitB = eval (cube ℝ x) q2 := by
  rw [probIn, twoBitB, Finset.sum_pair (by decide), twoBit_amp, twoBit_amp, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [twoAmp, q2, cube, eval_sub, eval_add, eval_mul, eval_C, eval_X]
  generalize x 0 = a
  generalize x 1 = c
  fin_cases a <;> fin_cases c <;> norm_num

theorem q2_multilinear : IsMultilinear q2 :=
  ((((isMultilinear_C _).add ((isMultilinear_X 0).C_mul _)).add
    ((isMultilinear_X 1).C_mul _)).sub (and_multilinear.C_mul _))

theorem q2_totalDegree : q2.totalDegree ≤ 2 := by
  unfold q2
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp
      · exact (totalDegree_C_mul_le _ _).trans (by simp [totalDegree_X])
    · exact (totalDegree_C_mul_le _ _).trans (by simp [totalDegree_X])
  · exact (totalDegree_C_mul_le _ _).trans and_totalDegree.le

/-- The conclusion of Lemma 4.2 for `twoBit` and `B = twoBitB`, with the polynomial `q2`. -/
theorem twoBit_lemma42 :
    ∃ Q : MvPolynomial (Fin 2) ℝ, IsMultilinear Q ∧ Q.totalDegree ≤ 2 * twoBit.queries ∧
      ∀ x : Fin 2 → Fin 2, eval (cube ℝ x) Q = probIn (twoBit.finalState (bitQuery Unit x)) twoBitB :=
  ⟨q2, q2_multilinear, by rw [twoBit_queries]; exact q2_totalDegree,
    fun x => (twoBit_prob x).symm⟩

/-- On `{0, 1}²`, a polynomial of degree at most `1` has second difference `0`. -/
lemma second_diff (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ 1) :
    eval (cube ℝ ![1, 1]) Q - eval (cube ℝ ![1, 0]) Q - eval (cube ℝ ![0, 1]) Q +
      eval (cube ℝ ![0, 0]) Q = 0 := by
  rw [eval_eq', eval_eq', eval_eq', eval_eq', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdeg : d 0 + d 1 ≤ 1 := by
    have h := (le_totalDegree hd).trans hQ
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  rcases (by omega : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1)) with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [Fin.prod_univ_two, cube, h0, h1]

/-- The bound `2T = 2` of Lemma 4.2 is attained: no polynomial of degree at most `T = 1` gives the
probability of `twoBitB` for every black box. -/
theorem twoBit_degree_attained :
    ¬ ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 1 ∧
      ∀ x : Fin 2 → Fin 2,
        eval (cube ℝ x) Q = probIn (twoBit.finalState (bitQuery Unit x)) twoBitB := by
  rintro ⟨Q, hQ, hx⟩
  have h := second_diff Q hQ
  rw [hx, hx, hx, hx, twoBit_prob, twoBit_prob, twoBit_prob, twoBit_prob] at h
  simp [q2, cube] at h
  norm_num at h

end

end QCertBench.QUERYPOLY
