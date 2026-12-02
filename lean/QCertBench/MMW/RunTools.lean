import QCertBench.MMW.Regret
import QCertBench.MMW.Failure

/-!
# MMW: tools for the primal-dual runs (BS16 Theorem 8, AGGW17 Theorem 5)

The slack `Σ_j y_j A_j − C` is affine in `y`; the output `ȳ = c e_{j₀} + (1/T) Σ_t y_t` has slack
`cI + (1/T) Σ_t (Σ_j y_{t,j} A_j − C)` and objective `cR + (1/T) Σ_t b · y_t`; a matrix `aI + bS` with
`a + bλ_i(S) ≥ 0` for every eigenvalue is positive semidefinite; and the case of Lemma 3 with an empty
`D_α` (`ITEM.md`, R5's dated note, R15).
-/

namespace QCertBench.MMW

open Matrix QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

/-! ## Matrices -/

section Mat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma real_smul_eq (r : ℝ) (X : Matrix ι ι ℂ) : r • X = ((r : ℝ) : ℂ) • X := by
  ext i j
  simp [Complex.real_smul]

/-- `aI + bS ⪰ 0` when `a + bλ_i(S) ≥ 0` for every eigenvalue. -/
lemma psd_affine {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (a b : ℝ)
    (h : ∀ i, 0 ≤ a + b * hS.eigenvalues i) :
    (((a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((b : ℝ) : ℂ) • S).PosSemidef := by
  have e : ((a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((b : ℝ) : ℂ) • S =
      specFun hS (fun x => a + b * x) := by
    rw [specFun_add hS (fun _ => a) (fun x => b * x), specFun_const, specFun_smul hS b (fun x => x),
      specFun_id]
  rw [e]
  exact specFun_psd hS _ h

/-- If `A − cI ⪰ 0` then every eigenvalue of `A` is at least `c`. -/
lemma le_eigenvalues_of_psd_sub {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ)
    (h : (A - ((c : ℝ) : ℂ) • 1).PosSemidef) (i : ι) : c ≤ hA.eigenvalues i := by
  have e : A - ((c : ℝ) : ℂ) • 1 = specFun hA (fun x => x - c) := by
    rw [specFun_sub, specFun_id, specFun_const]
  rw [e] at h
  have := nonneg_of_specFun_psd hA _ h i
  linarith

omit [Fintype ι] in
/-- `Σ_{t<T} (M_t − aI) ⪰ 0` gives `Σ_{t<T} M_t − TaI ⪰ 0`. -/
lemma accLoss_sub_psd {M : ℕ → Matrix ι ι ℂ} (a : ℝ) (T : ℕ)
    (h : ∀ t < T, (M t - ((a : ℝ) : ℂ) • 1).PosSemidef) :
    (accLoss M T - (((T * a : ℝ)) : ℂ) • 1).PosSemidef := by
  induction T with
  | zero => simpa [accLoss] using PosSemidef.zero
  | succ T ih =>
    have e : accLoss M (T + 1) - ((((T + 1 : ℕ) * a : ℝ)) : ℂ) • 1 =
        (accLoss M T - (((T * a : ℝ)) : ℂ) • 1) + (M T - ((a : ℝ) : ℂ) • 1) := by
      rw [accLoss, Finset.sum_range_succ, ← accLoss]
      push_cast
      rw [add_mul, one_mul, add_smul]
      abel
    rw [e]
    exact (ih fun t ht => h t (Nat.lt_succ_of_lt ht)).add (h T (Nat.lt_succ_self T))

/-- `I − M² ⪰ 0` when `−I ⪯ M ⪯ I`. -/
lemma one_sub_sq_psd {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (h : InInterval A (-1) 1) :
    (1 - A ^ 2).PosSemidef := by
  have e : 1 - A ^ 2 = specFun hA (fun x => 1 - x ^ 2) := by
    rw [specFun_sub hA (fun _ => 1) (fun x => x ^ 2), specFun_const, specFun_sq]
    simp
  rw [e]
  refine specFun_psd hA _ fun i => ?_
  obtain ⟨h1, h2⟩ := eigenvalues_mem_of_inInterval hA h i
  nlinarith

end Mat

/-! ## The slack, the output and its objective -/

namespace SDP

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (P : SDP ι κ)

/-- The linear part `Σ_j y_j A_j` of the slack. -/
def lin (z : κ → ℝ) : Matrix ι ι ℂ := ∑ j, ((z j : ℝ) : ℂ) • P.A j

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma slack_eq_lin (z : κ → ℝ) : P.slack z = P.lin z - P.C := rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma lin_add (y z : κ → ℝ) : P.lin (y + z) = P.lin y + P.lin z := by
  simp [lin, add_smul, Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma lin_smul (c : ℝ) (z : κ → ℝ) : P.lin (c • z) = ((c : ℝ) : ℂ) • P.lin z := by
  simp only [lin, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul, Finset.smul_sum]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma lin_sum (s : Finset ℕ) (y : ℕ → κ → ℝ) :
    P.lin (∑ t ∈ s, y t) = ∑ t ∈ s, P.lin (y t) := by
  simp only [lin, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_smul]
  exact Finset.sum_comm

omit [Fintype ι] [DecidableEq ι] in
lemma lin_single (j₀ : κ) : P.lin (Pi.single j₀ 1) = P.A j₀ := by
  rw [lin, Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_slack (hP : P.IsHermitianData) (z : κ → ℝ) : (P.slack z).IsHermitian := by
  rw [slack_eq_lin]
  refine IsHermitian.sub ?_ hP.1
  unfold lin
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (isHermitian_real_smul (hP.2 j) (z j)).add ih

omit [DecidableEq ι] [DecidableEq κ] in
lemma gap_eq_ip (y : κ → ℝ) (X : Matrix ι ι ℂ) : P.gap y X = ip (P.slack y) X := by
  simp [gap, slack, ip, Matrix.sub_mul, Matrix.sum_mul, Matrix.trace_sub, Matrix.trace_sum,
    Matrix.smul_mul, Matrix.trace_smul, Complex.re_sum]

omit [Fintype ι] in
/-- The slack of `ȳ = c e_{j₀} + (1/T) Σ_{t<T} y_t` is `cI + (1/T) Σ_{t<T} (Σ_j y_{t,j} A_j − C)`. -/
lemma slack_avgDual {j₀ : κ} (hA0 : P.A j₀ = 1) (c : ℝ) (y : ℕ → κ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    P.slack (avgDual j₀ c y T) =
      ((c : ℝ) : ℂ) • 1 + ((1 / T : ℝ) : ℂ) • ∑ t ∈ Finset.range T, P.slack (y t) := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  simp only [slack_eq_lin, avgDual, lin_add, lin_smul, lin_single, hA0, lin_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have : ((1 / T : ℝ) : ℂ) * (T : ℂ) = 1 := by
    push_cast
    field_simp
  rw [this, one_smul]
  abel

omit [Fintype ι] [DecidableEq ι] in
/-- The objective of `ȳ` is `cR + (1/T) Σ_{t<T} b · y_t`. -/
lemma dualValue_avgDual {j₀ : κ} {R : ℝ} (hb0 : P.b j₀ = R) (c : ℝ) (y : ℕ → κ → ℝ) (T : ℕ) :
    P.dualValue (avgDual j₀ c y T) =
      c * R + 1 / T * ∑ t ∈ Finset.range T, P.dualValue (y t) := by
  simp only [dualValue, avgDual, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_eq_single j₀]
    · simp [hb0]
      ring
    · intro j _ hj
      simp [hj]
    · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
    ring

omit [DecidableEq ι] [Fintype κ] in
lemma avgDual_nonneg {j₀ : κ} {c : ℝ} (hc : 0 ≤ c) (y : ℕ → κ → ℝ) (T : ℕ)
    (hy : ∀ t < T, ∀ j, 0 ≤ y t j) (j : κ) : 0 ≤ avgDual j₀ c y T j := by
  simp only [avgDual, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  refine add_nonneg (mul_nonneg hc ?_) (mul_nonneg (by positivity) ?_)
  · by_cases h : j = j₀
    · subst h
      simp
    · simp [h]
  · exact Finset.sum_nonneg fun t ht => hy t (Finset.mem_range.1 ht) j

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Lemma 3 with an empty `D_α`**: every `b_j ≥ 0` and `α < 0`, so `0 · X` is primal feasible with
objective `0 > α`. -/
theorem primalFromFailure_emptyBox (α : ℝ) (X : Matrix ι ι ℂ) (h : P.dualBox α = ∅) :
    P.PrimalFeasible ((0 : ℝ) • X) ∧ α ≤ P.primalValue ((0 : ℝ) • X) := by
  classical
  have hα : α < 0 := by
    by_contra hα
    push Not at hα
    have : (0 : κ → ℝ) ∈ P.dualBox α := ⟨fun _ => le_rfl, by simp [dualValue, hα]⟩
    rw [h] at this
    exact this
  have hb : ∀ j, 0 ≤ P.b j := by
    intro j
    by_contra hj
    push Not at hj
    have ht : 0 ≤ α / P.b j := div_nonneg_of_nonpos hα.le hj.le
    have : (Pi.single j (α / P.b j) : κ → ℝ) ∈ P.dualBox α := by
      refine ⟨fun k => ?_, ?_⟩
      · by_cases hk : k = j
        · subst hk
          simpa using ht
        · simp [hk]
      · simp [dualValue, Pi.single_apply, mul_div_cancel₀ _ hj.ne]
    rw [h] at this
    exact this
  refine ⟨⟨by simpa using PosSemidef.zero, fun j => ?_⟩, ?_⟩
  · simp [ip, hb j]
  · simp [primalValue, ip]
    exact hα.le

end SDP

end

end QCertBench.MMW
