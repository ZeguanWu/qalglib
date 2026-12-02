import QCertBench.APPROXERF.Regroup
import QCertBench.APPROXEXP.Main

/-!
# APPROXERF: Eqs. (61)–(63), (68), Lemmas 13 and 14

* (61) from `regroup` with `g(k) = T_k(y)`: the left side is the Taylor series of `e^{βy}`, since
  `∑_σ T_{D_σ}(y) = 2^s y^s` (`APPROXMONO.sum_eval_T`, `SV14` Theorem 3.1); with `y = −x`.
* (62)–(63): `f_{exp,β} − p_{exp,β,n} = 2e^{−β} ∑_{j>n} I_j(β) T_j(−x)`, bounded by `|T_j| ≤ 1`, with equality at
  `x = −1` when every `I_j(β) ≥ 0`.
* (68), the comparison of Lemma 14's proof, at the extremal point `x = −1` (APPROXERF-3): there,
  `e^β q_{β,t,n}(−1) = ∑_{s≤t} β^s/s! · P(|D_s| ≤ n)` is a partial sum of the series that `regroup` (with
  `g = 1_{|k|≤n}`) sums to `I_0 + 2∑_{j=1}^n I_j = e^β p_{exp,β,n}(−1)`; so `q(−1) ≤ p_{exp}(−1)` and
  `ε_{exp,β,n} = 1 − p_{exp}(−1) ≤ 1 − q(−1) ≤ |q(−1) − f(−1)|`.
* Lemma 13 is `SV14` Lemma 4.2 with its proof's choice (`APPROXEXP.lemma42Choice`), and Lemma 14 is (68) at
  that choice.
-/

namespace QCertBench.APPROXERF

open Polynomial QCertBench.APPROXMONO
open scoped Nat

noncomputable section

/-! ### (61) -/

/-- The Jacobi–Anger expansion in the variable `y`: for `|y| ≤ 1`,
`e^{βy} = I_0(β) + 2 ∑_{j≥0} I_{j+1}(β) T_{j+1}(y)`, the series converging. -/
theorem expansion (β y : ℝ) (hy : |y| ≤ 1) :
    Summable (fun j : ℕ => besselI (j + 1) β * (Chebyshev.T ℝ ((j : ℤ) + 1)).eval y) ∧
      Real.exp (β * y) =
        besselI 0 β + 2 * ∑' j : ℕ, besselI (j + 1) β * (Chebyshev.T ℝ ((j : ℤ) + 1)).eval y := by
  have hg : ∀ k : ℤ, |(Chebyshev.T ℝ k).eval y| ≤ 1 := fun k => Chebyshev.abs_eval_T_real_le_one k hy
  obtain ⟨hs1, hs2, hR⟩ := regroup β (fun k => (Chebyshev.T ℝ k).eval y) 1 hg
  have hL : HasSum (fun s : ℕ => β ^ s / (s ! : ℝ) *
      (((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool, (Chebyshev.T ℝ (patternSum σ)).eval y))
      (Real.exp (β * y)) := by
    convert APPROXEXP.hasSum_exp (β * y) using 1
    funext s
    rw [sum_eval_T]
    have h2 : ((2 : ℝ) ^ s) ≠ 0 := by positivity
    field_simp
    ring
  have hE := hL.unique hR
  have hneg : ∀ j : ℕ, (Chebyshev.T ℝ (-((j : ℤ) + 1))).eval y = (Chebyshev.T ℝ ((j : ℤ) + 1)).eval y :=
    fun j => by rw [Chebyshev.T_neg]
  simp only [hneg] at hs2 hE
  refine ⟨hs2, ?_⟩
  rw [hE, hs1.tsum_eq_zero_add]
  push_cast
  simp only [Chebyshev.T_zero, eval_one, mul_one]
  ring

/-- **`LC17a` (61).** -/
theorem eq61 : Eq61 := by
  intro β x hx
  have hy : |-x| ≤ 1 := by rw [abs_neg, abs_le]; exact ⟨hx.1, hx.2⟩
  obtain ⟨hs, hE⟩ := expansion β (-x) hy
  refine ⟨hs, ?_⟩
  rw [fExp, ← hE, ← Real.exp_add]
  congr 1
  ring

/-! ### (62)–(63) -/

theorem sum_Icc_one (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- The value of `p_{exp,β,n}` (62), with the sum shifted to start at `0`. -/
theorem eval_pExp (β : ℝ) (n : ℕ) (x : ℝ) :
    (pExp β n).eval x = Real.exp (-β) * (besselI 0 β +
      2 * ∑ j ∈ Finset.range n, besselI (j + 1) β * (Chebyshev.T ℝ ((j : ℤ) + 1)).eval (-x)) := by
  simp only [pExp, eval_mul, eval_C, eval_add, eval_ofNat, eval_finsetSum, eval_comp, eval_neg, eval_X]
  rw [sum_Icc_one (fun j => besselI j β * (Chebyshev.T ℝ (j : ℤ)).eval (-x))]
  push_cast
  ring

/-- **`LC17a` (62):** `p_{exp,β,n}` has degree at most `n`. -/
theorem expDegree : ExpDegree := by
  intro β n
  refine (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le (by simp) ?_)
  refine natDegree_mul_le.trans ?_
  rw [← map_ofNat Polynomial.C 2, natDegree_C, zero_add]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  rw [Chebyshev.natDegree_T, natDegree_neg, natDegree_X, mul_one]
  simpa using (Finset.mem_Icc.1 hj).2

/-- The truncation error: `f_{exp,β}(x) − p_{exp,β,n}(x) = 2e^{−β} ∑_{j≥0} I_{n+1+j}(β) T_{n+1+j}(−x)`. -/
theorem fExp_sub_pExp (β : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun j : ℕ => besselI (n + 1 + j) β * (Chebyshev.T ℝ ((n + 1 + j : ℕ) : ℤ)).eval (-x)) ∧
      fExp β x - (pExp β n).eval x = 2 * Real.exp (-β) *
        ∑' j : ℕ, besselI (n + 1 + j) β * (Chebyshev.T ℝ ((n + 1 + j : ℕ) : ℤ)).eval (-x) := by
  obtain ⟨hs, hE⟩ := eq61 β x hx
  have hs' := (summable_nat_add_iff n).2 hs
  have hsplit := hs.sum_add_tsum_nat_add n
  simp only [Nat.cast_add] at hs' hsplit
  refine ⟨?_, ?_⟩
  · refine hs'.congr fun j => ?_
    have h1 : j + n + 1 = n + 1 + j := by ring
    have h2 : ((j : ℤ) + n + 1) = ((n + 1 + j : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2]
  · rw [hE, eval_pExp, ← hsplit]
    have : ∑' j : ℕ, besselI (j + n + 1) β * (Chebyshev.T ℝ ((j : ℤ) + n + 1)).eval (-x) =
        ∑' j : ℕ, besselI (n + 1 + j) β * (Chebyshev.T ℝ ((n + 1 + j : ℕ) : ℤ)).eval (-x) := by
      refine tsum_congr fun j => ?_
      have h1 : j + n + 1 = n + 1 + j := by ring
      have h2 : ((j : ℤ) + n + 1) = ((n + 1 + j : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2]
    rw [this]
    ring

theorem summable_abs_tail (β : ℝ) (n : ℕ) : Summable fun j : ℕ => |besselI (n + 1 + j) β| := by
  have h := (summable_nat_add_iff (n + 1)).2 (summable_abs_besselI β)
  convert h using 2 with j
  rw [add_comm]

/-- `ε_{exp,β,n} = f_{exp,β}(−1) − p_{exp,β,n}(−1)` for `β ≥ 0`. -/
theorem epsExp_eq (β : ℝ) (n : ℕ) (hβ : 0 ≤ β) :
    epsExp β n = fExp β (-1) - (pExp β n).eval (-1) := by
  obtain ⟨-, hE⟩ := fExp_sub_pExp β n (x := -1) ⟨le_rfl, by norm_num⟩
  rw [hE, epsExp]
  congr 1
  congr 1
  funext j
  rw [neg_neg, Chebyshev.T_eval_one, mul_one, abs_of_nonneg (besselI_nonneg _ hβ)]

/-- **`LC17a` (63).** -/
theorem eq63 : Eq63 := by
  intro β n hβ
  refine ⟨summable_abs_tail β n, ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩, ?_⟩
  · show |(pExp β n).eval (-1) - fExp β (-1)| = epsExp β n
    rw [abs_sub_comm, epsExp_eq β n hβ, abs_of_nonneg]
    rw [← epsExp_eq β n hβ, epsExp]
    have : 0 ≤ ∑' j : ℕ, |besselI (n + 1 + j) β| := tsum_nonneg fun j => abs_nonneg _
    positivity
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hs, hE⟩ := fExp_sub_pExp β n hx
    show |(pExp β n).eval x - fExp β x| ≤ epsExp β n
    rw [abs_sub_comm, hE, epsExp, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have habs : Summable fun j : ℕ =>
        ‖besselI (n + 1 + j) β * (Chebyshev.T ℝ ((n + 1 + j : ℕ) : ℤ)).eval (-x)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (summable_abs_tail β n)
      rw [Real.norm_eq_abs, abs_mul]
      have hT : |(Chebyshev.T ℝ ((n + 1 + j : ℕ) : ℤ)).eval (-x)| ≤ 1 :=
        Chebyshev.abs_eval_T_real_le_one _ (by rw [abs_neg, abs_le]; exact ⟨hx.1, hx.2⟩)
      exact mul_le_of_le_one_right (abs_nonneg _) hT
    refine (norm_tsum_le_tsum_norm habs).trans ?_
    refine hasSum_le (fun j => ?_) habs.hasSum (summable_abs_tail β n).hasSum
    rw [Real.norm_eq_abs, abs_mul]
    have hT : |(Chebyshev.T ℝ ((n + 1 + j : ℕ) : ℤ)).eval (-x)| ≤ 1 :=
      Chebyshev.abs_eval_T_real_le_one _ (by rw [abs_neg, abs_le]; exact ⟨hx.1, hx.2⟩)
    exact mul_le_of_le_one_right (abs_nonneg _) hT

/-! ### (68) -/

/-- The indicator `1_{|k| ≤ n}`. -/
def ind (n : ℕ) (k : ℤ) : ℝ := if |k| ≤ (n : ℤ) then 1 else 0

theorem abs_ind_le (n : ℕ) (k : ℤ) : |ind n k| ≤ 1 := by
  unfold ind
  split_ifs <;> simp

/-- The terms of `q_{β,t,n}(−1)`: `(−β)^s/s! · p_{s,n}(−1) = β^s/s! · 2^{−s} ∑_σ 1_{|D_σ| ≤ n}`. -/
theorem q_term_neg_one (β : ℝ) (s n : ℕ) :
    (-β) ^ s / (s ! : ℝ) * (p s n).eval (-1) =
      β ^ s / (s ! : ℝ) * (((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool, ind n (patternSum σ)) := by
  rw [eval_p]
  have h : ∀ σ : Fin s → Bool, (Chebyshev.T ℝ (patternSum σ)).eval (-1) *
      (if |patternSum σ| ≤ (n : ℤ) then 1 else 0) = (-1) ^ s * ind n (patternSum σ) := by
    intro σ
    rw [Chebyshev.T_eval_neg_one, ind]
    have := negOnePow_patternSum σ
    have h2 : ((((patternSum σ).negOnePow : ℤˣ) : ℤ) : ℝ) = (-1) ^ s := by
      rw [this]; push_cast; ring
    rw [h2]
  simp only [h, ← Finset.mul_sum]
  rw [neg_pow]
  have h1 : ((-1 : ℝ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
  calc (-1) ^ s * β ^ s / (s ! : ℝ) * (((2 : ℝ) ^ s)⁻¹ *
        ((-1) ^ s * ∑ σ : Fin s → Bool, ind n (patternSum σ)))
      = ((-1) ^ s * (-1) ^ s) * (β ^ s / (s ! : ℝ) * (((2 : ℝ) ^ s)⁻¹ *
        ∑ σ : Fin s → Bool, ind n (patternSum σ))) := by ring
    _ = _ := by rw [h1, one_mul]

/-- `∑_j I_j(β) 1_{j ≤ n} + ∑_j I_{j+1}(β) 1_{j+1 ≤ n} = e^β p_{exp,β,n}(−1)`. -/
theorem tsum_ind (β : ℝ) (n : ℕ) :
    (∑' j : ℕ, besselI j β * ind n j) + ∑' j : ℕ, besselI (j + 1) β * ind n (-((j : ℤ) + 1)) =
      Real.exp β * (pExp β n).eval (-1) := by
  have h1 : ∑' j : ℕ, besselI j β * ind n j = ∑ j ∈ Finset.range (n + 1), besselI j β := by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : |(j : ℤ)| ≤ n := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [ind]; simp only [this, ite_true, mul_one]
    · intro j hj
      have : ¬ |(j : ℤ)| ≤ n := by
        rw [abs_of_nonneg (by positivity)]
        have := Finset.mem_range.not.1 hj
        omega
      rw [ind]; simp only [this, ite_false, mul_zero]
  have h2 : ∑' j : ℕ, besselI (j + 1) β * ind n (-((j : ℤ) + 1)) =
      ∑ j ∈ Finset.range n, besselI (j + 1) β := by
    rw [tsum_eq_sum (s := Finset.range n)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : |(-((j : ℤ) + 1))| ≤ n := by
        rw [abs_neg, abs_of_nonneg (by positivity)]
        have := Finset.mem_range.1 hj
        omega
      rw [ind]; simp only [this, ite_true, mul_one]
    · intro j hj
      have : ¬ |(-((j : ℤ) + 1))| ≤ n := by
        rw [abs_neg, abs_of_nonneg (by positivity)]
        have := Finset.mem_range.not.1 hj
        omega
      rw [ind]; simp only [this, ite_false, mul_zero]
  rw [h1, h2, eval_pExp, Finset.sum_range_succ', ← mul_assoc, Real.exp_neg,
    mul_inv_cancel₀ (Real.exp_pos β).ne', one_mul]
  simp only [neg_neg, Chebyshev.T_eval_one, mul_one]
  ring

/-- **The comparison at `x = −1`:** for `β ≥ 0`, `q_{β,t,n}(−1) ≤ p_{exp,β,n}(−1)`. -/
theorem q_le_pExp (β : ℝ) (hβ : 0 ≤ β) (t n : ℕ) :
    (APPROXEXP.q β t n).eval (-1) ≤ (pExp β n).eval (-1) := by
  obtain ⟨-, -, hR⟩ := regroup β (ind n) 1 (abs_ind_le n)
  rw [tsum_ind] at hR
  have hnn : ∀ s : ℕ, 0 ≤ β ^ s / (s ! : ℝ) *
      (((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool, ind n (patternSum σ)) := by
    intro s
    have : 0 ≤ ∑ σ : Fin s → Bool, ind n (patternSum σ) :=
      Finset.sum_nonneg fun σ _ => by unfold ind; split_ifs <;> norm_num
    positivity
  have hle := sum_le_hasSum (Finset.range (t + 1)) (fun s _ => hnn s) hR
  rw [APPROXEXP.eval_q]
  simp only [q_term_neg_one] at *
  have he := Real.exp_pos (-β)
  calc Real.exp (-β) * ∑ s ∈ Finset.range (t + 1), β ^ s / (s ! : ℝ) *
        (((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool, ind n (patternSum σ))
      ≤ Real.exp (-β) * (Real.exp β * (pExp β n).eval (-1)) :=
        mul_le_mul_of_nonneg_left hle he.le
    _ = (pExp β n).eval (-1) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **`LC17a` (68), the inequality.** -/
theorem eq68 : Eq68 := by
  intro β t n hβ B hB
  have h := hB (-1) ⟨le_rfl, by norm_num⟩
  have hf : fExp β (-1) = 1 := by simp [fExp]
  rw [epsExp_eq β n hβ, hf]
  rw [hf] at h
  have hq := q_le_pExp β hβ t n
  have := (abs_le.1 h).1
  linarith

/-! ### Lemmas 13 and 14 -/

/-- **`LC17a` Lemma 13** (with `e^{−β(x+1)}`): `SV14`'s `q_{β,t,n}` at its proof's choice. -/
theorem lemma13 : Lemma13 := by
  intro β ε hβ h0 h1
  refine ⟨APPROXEXP.q β (APPROXEXP.chosenT β ε) (APPROXEXP.chosenD β ε),
    APPROXEXP.natDegree_q_le _ _ _, fun x hx => ?_⟩
  have h := APPROXEXP.lemma42Choice β ε hβ h0 h1 x hx
  rw [abs_sub_comm, fExp, show -β * (x + 1) = -β - β * x by ring]
  exact h

/-- **`LC17a` Lemma 14.** -/
theorem lemma14 : Lemma14 := by
  intro β ε hβ h0 h1
  refine eq68 β (APPROXEXP.chosenT β ε) (APPROXEXP.chosenD β ε) hβ.le ε fun x hx => ?_
  have h := APPROXEXP.lemma42Choice β ε hβ h0 h1 x hx
  rw [abs_sub_comm, fExp, show -β * (x + 1) = -β - β * x by ring]
  exact h

/-- **`LC17a` Lemma 14, the `O`**, with `C = 20` (`APPROXEXP.chosenD_le_max`). -/
theorem lemma14BigO : Lemma14BigO := by
  refine ⟨20, fun β ε hβ h0 h1 => (APPROXEXP.chosenD_le_max hβ h0 h1).trans ?_⟩
  have hL : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) hL

end

end QCertBench.APPROXERF
