import QCertBench.VTAAPORT.Schedule

/-!
# Stopping profile and dyadic blocks

Cumulative costs `tN`, the dyadic block ends `blockEnd`, and the inequality
`∑_i Δ_i √(s(e_i)) ≤ √n · 2 t_avg` (Abel summation + Cauchy–Schwarz,
using that every stopping time is rounded up by at most a factor two).
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ}

/-- Cumulative cost of the first `J` stages. -/
def tN (t : Fin m → ℕ) (J : ℕ) : ℕ := ∑ d ∈ Finset.range J, stageCostN t d

lemma tN_zero (t : Fin m → ℕ) : tN t 0 = 0 := rfl

lemma tN_mono (t : Fin m → ℕ) : Monotone (tN t) := by
  intro a b hab
  unfold tN
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hab)

lemma tN_add (t : Fin m → ℕ) (a n : ℕ) :
    tN t (a + n) = tN t a + ∑ d ∈ Finset.range n, stageCostN t (a + d) := by
  unfold tN; rw [Finset.sum_range_add]

lemma tN_succ_val {t : Fin m → ℕ} (ht : Monotone t) : ∀ (j : ℕ) (hj : j < m),
    tN t (j + 1) = t ⟨j, hj⟩
  | 0, hj => by
    simp [tN, stageCostN, hj, stageCost]
  | j + 1, hj => by
    rw [tN, Finset.sum_range_succ, ← tN, tN_succ_val ht j (by omega)]
    simp only [stageCostN, hj, dite_eq_left, stageCost]
    have hle : t ⟨j, by omega⟩ ≤ t ⟨j + 1, hj⟩ := ht (Fin.mk_le_mk.2 (Nat.le_succ j))
    simp only [Nat.add_sub_cancel, show j + 1 ≠ 0 from Nat.succ_ne_zero j, dite_eq_right, not_false_eq_true]
    omega

lemma tN_succ {t : Fin m → ℕ} (ht : Monotone t) (j : Fin m) : tN t (j.val + 1) = t j :=
  tN_succ_val ht j.val j.isLt

lemma tN_ge_m (t : Fin m → ℕ) {J : ℕ} (hJ : m ≤ J) : tN t J = tN t m := by
  unfold tN
  rw [← Nat.add_sub_cancel' hJ, Finset.sum_range_add]
  have : ∑ x ∈ Finset.range (J - m), stageCostN t (m + x) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [stageCostN]
  rw [this, add_zero]

lemma tN_m {t : Fin m → ℕ} (ht : Monotone t) : tN t m = tMax t := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp [tN, tMax]
  · have hm : m - 1 + 1 = m := Nat.sub_add_cancel h
    have := tN_succ_val ht (m - 1) (by omega)
    rw [hm] at this
    rw [this]
    apply le_antisymm
    · exact Finset.le_sup (f := t) (Finset.mem_univ _)
    · exact Finset.sup_le fun j _ => ht (Fin.mk_le_mk.2 (by omega))

/-! ### Dyadic blocks -/

/-- Block thresholds: `0, 1, 2, 4, …`. -/
def thr : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 ^ i

/-- Block ends: `e 0 = 0`, `e (i+1)` = the largest `J ≤ m` with `tN J ≤ thr i`. -/
def blockEnd (t : Fin m → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.findGreatest (fun J => tN t J ≤ thr i) m

/-- Number of blocks. -/
def numBlocks (t : Fin m → ℕ) : ℕ := Nat.clog 2 (tMax t) + 2

lemma thr_mono : Monotone thr := by
  intro a b hab
  rcases a with _ | a
  · exact Nat.zero_le _
  · rcases b with _ | b
    · omega
    · exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma blockEnd_le (t : Fin m → ℕ) : ∀ i, blockEnd t i ≤ m
  | 0 => Nat.zero_le _
  | i + 1 => Nat.findGreatest_le _

lemma blockEnd_mono (t : Fin m → ℕ) : Monotone (blockEnd t) := by
  apply monotone_nat_of_le_succ
  intro i
  rcases i with _ | i
  · exact Nat.zero_le _
  · show Nat.findGreatest (fun J => tN t J ≤ thr i) m ≤ Nat.findGreatest (fun J => tN t J ≤ thr (i + 1)) m
    apply Nat.findGreatest_mono_left
    intro J hJ; exact le_trans hJ (thr_mono (Nat.le_succ i))

lemma tN_blockEnd_le (t : Fin m → ℕ) (i : ℕ) : tN t (blockEnd t (i + 1)) ≤ thr i := by
  show tN t (Nat.findGreatest (fun J => tN t J ≤ thr i) m) ≤ thr i
  have h := Nat.findGreatest_spec (P := fun J => tN t J ≤ thr i) (Nat.zero_le m) (by simp [tN_zero])
  exact h

lemma blockEnd_last {t : Fin m → ℕ} (ht : Monotone t) : blockEnd t (numBlocks t) = m := by
  show Nat.findGreatest (fun J => tN t J ≤ thr (Nat.clog 2 (tMax t) + 1)) m = m
  apply Nat.findGreatest_eq_iff.2
  refine ⟨le_rfl, fun _ => ?_, fun n hn hnm => absurd hnm (by omega)⟩
  show tN t m ≤ 2 ^ Nat.clog 2 (tMax t)
  rw [tN_m ht]; exact Nat.le_pow_clog (by norm_num) _

/-- Rounding: within block `i`, the block-end cost is at most twice the stage cost. -/
lemma blockEnd_round {t : Fin m → ℕ} (ht : Monotone t) (i j : ℕ)
    (hj1 : blockEnd t i ≤ j) (hj2 : j < blockEnd t (i + 1)) :
    tN t (blockEnd t (i + 1)) ≤ 2 * tN t (j + 1) := by
  have hle := tN_blockEnd_le t i
  rcases i with _ | i
  · simp only [thr] at hle; omega
  · -- `j + 1 > blockEnd t (i+1)`, so `tN (j+1) > thr i`
    have hjm : j + 1 ≤ m := by have := blockEnd_le t (i + 1 + 1); omega
    have hgt : ¬ tN t (j + 1) ≤ thr i :=
      Nat.findGreatest_is_greatest (P := fun J => tN t J ≤ thr i) (by
        show Nat.findGreatest (fun J => tN t J ≤ thr i) m < j + 1
        exact Nat.lt_succ_of_le hj1) hjm
    push Not at hgt
    rcases i with _ | i
    · simp only [thr] at hle hgt; omega
    · simp only [thr] at hle hgt
      have : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
      omega

/-! ### The profile inequality -/

lemma sqrt_sub_sqrt_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) : √a - √b ≤ √(a - b) := by
  have h1 : √a ≤ √b + √(a - b) := by
    have hsq : a ≤ (√b + √(a - b)) ^ 2 := by
      have := Real.sq_sqrt hb
      have := Real.sq_sqrt (sub_nonneg.2 hab)
      nlinarith [Real.sqrt_nonneg b, Real.sqrt_nonneg (a - b)]
    calc √a ≤ √((√b + √(a - b)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √b + √(a - b) := Real.sqrt_sq (by positivity)
  linarith

/-- Abel summation identity. -/
lemma abel_sum (T S : ℕ → ℝ) : ∀ n,
    ∑ i ∈ Finset.range n, (T (i + 1) - T i) * S i =
      ∑ i ∈ Finset.range n, T (i + 1) * (S i - S (i + 1)) + T n * S n - T 0 * S 0
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, abel_sum T S n]; ring

/-- `∑_{i<n} ∑_{j ∈ [e i, e (i+1))} f j = ∑_{j ∈ [e 0, e n)} f j`. -/
lemma sum_blocks (e : ℕ → ℕ) (he : Monotone e) (f : ℕ → ℝ) : ∀ n,
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (e i) (e (i + 1)), f j = ∑ j ∈ Finset.Ico (e 0) (e n), f j
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_blocks e he f n,
      Finset.sum_Ico_consecutive _ (he (Nat.zero_le n)) (he (Nat.le_succ n))]

/-- **Profile inequality.** -/
theorem profile_bound (T : ℕ → ℕ) (hT : Monotone T) (hT0 : T 0 = 0) (p : ℕ → ℝ)
    (hp : ∀ j, 0 ≤ p j) (e : ℕ → ℕ) (n M : ℕ) (he0 : e 0 = 0) (he : Monotone e) (hen : e n = M)
    (hround : ∀ i < n, ∀ j, e i ≤ j → j < e (i + 1) → (T (e (i + 1)) : ℝ) ≤ 2 * T (j + 1)) :
    ∑ i ∈ Finset.range n, ((T (e (i + 1)) : ℝ) - T (e i)) * √(∑ j ∈ Finset.Ico (e i) M, p j) ≤
      √n * (2 * √(∑ j ∈ Finset.range M, p j * (T (j + 1) : ℝ) ^ 2)) := by
  set S : ℕ → ℝ := fun i => √(∑ j ∈ Finset.Ico (e i) M, p j)
  set P : ℕ → ℝ := fun i => ∑ j ∈ Finset.Ico (e i) (e (i + 1)), p j
  have hPnn : ∀ i, 0 ≤ P i := fun i => Finset.sum_nonneg fun j _ => hp j
  have hSn : S n = 0 := by simp [S, hen]
  have hdiff : ∀ i < n, S i - S (i + 1) ≤ √(P i) := by
    intro i hi
    have hcons : ∑ j ∈ Finset.Ico (e i) M, p j = P i + ∑ j ∈ Finset.Ico (e (i + 1)) M, p j := by
      rw [Finset.sum_Ico_consecutive _ (he (Nat.le_succ i))]
      rw [← hen]; exact he (by omega)
    have h0 : 0 ≤ ∑ j ∈ Finset.Ico (e (i + 1)) M, p j := Finset.sum_nonneg fun j _ => hp j
    have := sqrt_sub_sqrt_le (a := ∑ j ∈ Finset.Ico (e i) M, p j) h0 (by rw [hcons]; linarith [hPnn i])
    simp only [S]
    rw [hcons] at this ⊢
    simpa using this
  have habel := abel_sum (fun i => (T (e i) : ℝ)) S n
  simp only [he0, hT0, Nat.cast_zero, zero_mul, sub_zero, hSn, mul_zero, add_zero] at habel
  rw [habel]
  -- each term `T(e_{i+1}) (S_i - S_{i+1}) ≤ T(e_{i+1}) √(P_i)`
  have step1 : ∑ i ∈ Finset.range n, (T (e (i + 1)) : ℝ) * (S i - S (i + 1)) ≤
      ∑ i ∈ Finset.range n, (T (e (i + 1)) : ℝ) * √(P i) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hdiff i (Finset.mem_range.1 hi))
      (Nat.cast_nonneg _)
  -- Cauchy–Schwarz
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun i => (T (e (i + 1)) : ℝ) * √(P i)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcs
  have hsq : ∀ i, ((T (e (i + 1)) : ℝ) * √(P i)) ^ 2 = (T (e (i + 1)) : ℝ) ^ 2 * P i := by
    intro i; rw [mul_pow, Real.sq_sqrt (hPnn i)]
  simp only [hsq] at hcs
  -- rounding
  have hround' : ∑ i ∈ Finset.range n, (T (e (i + 1)) : ℝ) ^ 2 * P i ≤
      4 * ∑ j ∈ Finset.range M, p j * (T (j + 1) : ℝ) ^ 2 := by
    calc ∑ i ∈ Finset.range n, (T (e (i + 1)) : ℝ) ^ 2 * P i
        = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (e i) (e (i + 1)), (T (e (i + 1)) : ℝ) ^ 2 * p j := by
          simp only [P, Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (e i) (e (i + 1)), 4 * (p j * (T (j + 1) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
          have hr := hround i (Finset.mem_range.1 hi) j hj1 hj2
          have h0 : (0 : ℝ) ≤ T (e (i + 1)) := Nat.cast_nonneg _
          have : (T (e (i + 1)) : ℝ) ^ 2 ≤ 4 * (T (j + 1) : ℝ) ^ 2 := by nlinarith
          nlinarith [hp j]
      _ = 4 * ∑ j ∈ Finset.range M, p j * (T (j + 1) : ℝ) ^ 2 := by
          rw [sum_blocks e he (fun j => 4 * (p j * (T (j + 1) : ℝ) ^ 2)) n, he0, hen,
            ← Finset.mul_sum, Finset.range_eq_Ico]
  have hQ : 0 ≤ ∑ j ∈ Finset.range M, p j * (T (j + 1) : ℝ) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _)
  have hA : 0 ≤ ∑ i ∈ Finset.range n, (T (e (i + 1)) : ℝ) * √(P i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  calc ∑ i ∈ Finset.range n, (T (e (i + 1)) : ℝ) * (S i - S (i + 1))
      ≤ ∑ i ∈ Finset.range n, (T (e (i + 1)) : ℝ) * √(P i) := step1
    _ ≤ √n * (2 * √(∑ j ∈ Finset.range M, p j * (T (j + 1) : ℝ) ^ 2)) := by
        rw [← Real.sqrt_sq hA]
        have h4 : √(4 * ∑ j ∈ Finset.range M, p j * (T (j + 1) : ℝ) ^ 2) =
            2 * √(∑ j ∈ Finset.range M, p j * (T (j + 1) : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← h4, ← Real.sqrt_mul (Nat.cast_nonneg n)]
        apply Real.sqrt_le_sqrt
        calc (∑ i ∈ Finset.range n, (T (e (i + 1)) : ℝ) * √(P i)) ^ 2
            ≤ (∑ i ∈ Finset.range n, (T (e (i + 1)) : ℝ) ^ 2 * P i) * n := hcs
          _ ≤ (4 * ∑ j ∈ Finset.range M, p j * (T (j + 1) : ℝ) ^ 2) * n :=
              mul_le_mul_of_nonneg_right hround' (Nat.cast_nonneg n)
          _ = n * (4 * ∑ j ∈ Finset.range M, p j * (T (j + 1) : ℝ) ^ 2) := by ring

/-- `numBlocks t ≤ 6 log(t_m + 2)`. -/
lemma numBlocks_le_log (t : Fin m → ℕ) :
    (numBlocks t : ℝ) ≤ 6 * Real.log ((tMax t : ℝ) + 2) := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL : Real.log 2 ≤ Real.log ((tMax t : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [(Nat.cast_nonneg (tMax t) : (0 : ℝ) ≤ tMax t)])
  set T := tMax t
  -- `2^(clog T - 1) < T + 2`, so `(clog T - 1) log 2 ≤ log (T + 2)`
  have hc : (Nat.clog 2 T : ℝ) ≤ Real.log ((T : ℝ) + 2) / Real.log 2 + 1 := by
    rcases Nat.lt_or_ge T 2 with hT | hT
    · have : Nat.clog 2 T = 0 ∨ Nat.clog 2 T = 1 := by
        interval_cases T <;> simp [Nat.clog]
      have hpos : 0 ≤ Real.log ((T : ℝ) + 2) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)])) (by linarith)
      rcases this with h | h <;> rw [h] <;> push_cast <;> linarith
    · have hlt : 2 ^ (Nat.clog 2 T - 1) < T := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have hpos : 0 < Nat.clog 2 T := Nat.clog_pos (by norm_num) (by omega)
      have hR : (2 : ℝ) ^ (Nat.clog 2 T - 1) < (T : ℝ) + 2 := by
        have : ((2 ^ (Nat.clog 2 T - 1) : ℕ) : ℝ) < (T : ℝ) := by exact_mod_cast hlt
        push_cast at this; linarith
      have hlog := Real.log_lt_log (by positivity) hR
      rw [Real.log_pow] at hlog
      have hcast : ((Nat.clog 2 T - 1 : ℕ) : ℝ) = (Nat.clog 2 T : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast] at hlog
      have : (Nat.clog 2 T : ℝ) - 1 ≤ Real.log ((T : ℝ) + 2) / Real.log 2 := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
  have hdiv : Real.log ((T : ℝ) + 2) / Real.log 2 ≤ Real.log ((T : ℝ) + 2) / 0.69 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog2.le
  have h69 : Real.log ((T : ℝ) + 2) / 0.69 = Real.log ((T : ℝ) + 2) * (100 / 69) := by ring
  unfold numBlocks
  push_cast
  linarith

end

end QCertBench.VTAAPORT
