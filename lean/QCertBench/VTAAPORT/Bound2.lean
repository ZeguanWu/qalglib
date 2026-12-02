import QCertBench.VTAAPORT.Bound
import QCertBench.VTAAPORT.Sure

/-!
# Deterministic cost bound for the v2 block condition

`BlockGood2 a l`: block `l+1` has positive amplitude, the amplitude after it
is at least `a`, and (if amplified at all) its amplified angle is at most
`1/√n`.  If the first `j` blocks are good, then
`cost(A'_j) ≤ (2/a) (t_m + 2 √n t_avg / √p_succ)`.

This is `Bound.sched_cost_le` with the v1 condition replaced by `BlockGood2`
(which also covers skipped blocks, where `k = 0`).
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

/-- Block `l+1` (0-indexed `l`) is good: positive amplitude, amplitude at least `a`
afterwards, and amplified angle at most `x0` (or no amplification). -/
def BlockGood2 (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e kf : ℕ → ℕ) (a x0 : ℝ) (l : ℕ) :
    Prop :=
  0 < beta2 (W := W) e kf U l ∧
    a ^ 2 ≤ weight (mgSet (e (l + 1))) ((schedCirc e kf (l + 1) : Circuit m W).run U) ∧
    (kf (l + 1) = 0 ∨ (2 * kf (l + 1) + 1) * Real.arcsin (√(beta2 (W := W) e kf U l)) ≤ x0)

/-- All blocks before `j` are good. -/
def GoodPrefix2 (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e kf : ℕ → ℕ) (a x0 : ℝ) (j : ℕ) :
    Prop := ∀ l < j, BlockGood2 (W := W) U e kf a x0 l

variable {e : ℕ → ℕ}

lemma blockGood2_congr (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) {kf kf' : ℕ → ℕ}
    {a x0 : ℝ} {l : ℕ} (h : ∀ i ≤ l + 1, kf i = kf' i) :
    BlockGood2 (W := W) U e kf a x0 l ↔ BlockGood2 (W := W) U e kf' a x0 l := by
  unfold BlockGood2
  rw [beta2_congr U (fun i hi => h i (by omega)), h (l + 1) le_rfl,
    schedCirc_congr (l + 1) (fun i hi => h i hi)]

lemma goodPrefix2_update (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) {kf : ℕ → ℕ} {a x0 : ℝ}
    {j : ℕ} (hg : GoodPrefix2 (W := W) U e kf a x0 j) (k : ℕ)
    (hnew : BlockGood2 (W := W) U e (Function.update kf (j + 1) k) a x0 j) :
    GoodPrefix2 (W := W) U e (Function.update kf (j + 1) k) a x0 (j + 1) := by
  intro l hl
  rcases Nat.lt_or_ge l j with hlj | hlj
  · refine (blockGood2_congr U (fun i hi => ?_)).2 (hg l hlj)
    rw [Function.update_of_ne (by omega)]
  · have : l = j := by omega
    subst this; exact hnew

/-- **Deterministic cost bound** (v2 condition). -/
theorem sched_cost_le2 {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (hhalt : ∑ j, haltProb U j = 1) (hp : 0 < pSucc U) {t : Fin m → ℕ} (ht : Monotone t)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    {j : ℕ} (hj : j ≤ numBlocks t) (kf : ℕ → ℕ)
    (hg : GoodPrefix2 (W := W) U (blockEnd t) kf a (1 / √(numBlocks t : ℝ)) j) :
    ((schedCirc (blockEnd t) kf j : Circuit m W).cost t : ℝ) ≤
      2 / a * ((tMax t : ℝ) + 2 * √(numBlocks t : ℝ) * tAvg U t / √(pSucc U)) := by
  set n := numBlocks t with hn
  set e := blockEnd t with he
  set c := cSeq (W := W) e kf U
  have hn1 : 1 ≤ n := by simp [n, numBlocks]
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsq : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hnr
  have hsqpos : 0 < √(n : ℝ) := by linarith
  have he0 : e 0 = 0 := rfl
  have hmono : Monotone e := blockEnd_mono t
  have hen : e n = m := blockEnd_last ht
  have hem : ∀ i, e i ≤ m := blockEnd_le t
  have hsp : 0 < √(pSucc U) := Real.sqrt_pos.2 hp
  set K0 := 2 / a with hK0
  have hK0pos : 0 < K0 := by positivity
  have hK0a : K0 * a = 2 := by simp only [K0]; field_simp
  have hK02 : 2 ≤ K0 := by
    simp only [K0]; rw [le_div_iff₀ ha0]; linarith
  -- amplitude facts
  have hwc : ∀ i, (c i) ^ 2 * qMass U (e i) ≤ 1 := by
    intro i
    rw [← weight_sched hU he0 hmono i]
    exact weight_run_le_one hU _ _
  have hcj : |c j| * √(pSucc U) ≤ 1 := by
    have h1 := hwc j
    have h2 := qMass_ge_pSucc (W := W) hU (hem j)
    have h3 : (c j) ^ 2 * pSucc U ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) h1
    have : (|c j| * √(pSucc U)) ^ 2 ≤ 1 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hp.le]; exact h3
    nlinarith [abs_nonneg (c j), hsp]
  have hci : ∀ i ≤ j, 2 ≤ |c i| * K0 * √(qMass U (e i)) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp only [c, cSeq, abs_one, one_mul, he0, qMass_zero, Real.sqrt_one, mul_one]
      exact hK02
    · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      have hα := (hg l (by omega)).2.1
      rw [weight_sched hU he0 hmono] at hα
      have hq0 : 0 ≤ qMass U (e (l + 1)) := le_trans hp.le (qMass_ge_pSucc hU (hem _))
      have hprod : a ≤ |c (l + 1)| * √(qMass U (e (l + 1))) := by
        have : a ^ 2 ≤ (|c (l + 1)| * √(qMass U (e (l + 1)))) ^ 2 := by
          rw [mul_pow, sq_abs, Real.sq_sqrt hq0]; exact hα
        exact (pow_le_pow_iff_left₀ ha0.le (by positivity) two_ne_zero).1 this
      have := mul_le_mul_of_nonneg_left hprod hK0pos.le
      nlinarith
  -- per-step inequality
  have hstep : ∀ l < j, (2 * kf (l + 1) + 1 : ℝ) * |c l| ≤ (1 + 1 / (2 * (n : ℝ))) * |c (l + 1)| := by
    intro l hl
    obtain ⟨hb, _, hhi⟩ := hg l hl
    have hb1 : beta2 (W := W) e kf U l ≤ 1 := weight_run_le_one hU _ _
    have hx : kf (l + 1) = 0 ∨ (2 * kf (l + 1) + 1) * Real.arcsin (√(beta2 (W := W) e kf U l)) ≤ 1 := by
      rcases hhi with h | h
      · exact Or.inl h
      · right; exact h.trans (by rw [div_le_one hsqpos]; exact hsq)
    have hgain := gain_ineq hb hb1 (kf (l + 1)) hx
    have hob : (if kf (l + 1) = 0 then 1 else
        1 + ((2 * kf (l + 1) + 1) * Real.arcsin (√(beta2 (W := W) e kf U l))) ^ 2 / 2) ≤
        1 + 1 / (2 * (n : ℝ)) := by
      split_ifs with hk
      · have : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
        linarith
      · have hxle := hhi.resolve_left hk
        have hx0 : 0 ≤ (2 * kf (l + 1) + 1) * Real.arcsin (√(beta2 (W := W) e kf U l)) := by
          have := Real.arcsin_nonneg.2 (Real.sqrt_nonneg (beta2 (W := W) e kf U l)); positivity
        have hsq2 : ((2 * kf (l + 1) + 1) * Real.arcsin (√(beta2 (W := W) e kf U l))) ^ 2 ≤ 1 / n := by
          calc _ ≤ (1 / √(n : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 hxle 2
            _ = 1 / n := by rw [div_pow, Real.sq_sqrt (by linarith)]; ring
        have : 1 / (n : ℝ) / 2 = 1 / (2 * n) := by field_simp
        linarith
    have hcs : c (l + 1) = (aSeq (beta2 (W := W) e kf U l) (kf (l + 1))).1 * c l := rfl
    rw [hcs, abs_mul]
    calc (2 * kf (l + 1) + 1 : ℝ) * |c l|
        ≤ ((if kf (l + 1) = 0 then 1 else
            1 + ((2 * kf (l + 1) + 1) * Real.arcsin (√(beta2 (W := W) e kf U l))) ^ 2 / 2) *
            |(aSeq (beta2 (W := W) e kf U l) (kf (l + 1))).1|) * |c l| :=
          mul_le_mul_of_nonneg_right hgain (abs_nonneg _)
      _ ≤ ((1 + 1 / (2 * (n : ℝ))) * |(aSeq (beta2 (W := W) e kf U l) (kf (l + 1))).1|) * |c l| := by
          gcongr
      _ = (1 + 1 / (2 * (n : ℝ))) * (|(aSeq (beta2 (W := W) e kf U l) (kf (l + 1))).1| * |c l|) := by
          ring
  -- the product bound
  have hprodK : ∀ i < j, (prodK kf i j : ℝ) ≤ K0 * √(qMass U (e i)) / √(pSucc U) := by
    intro i hi
    have htel := prodK_telescope_le kf c (1 + 1 / (2 * (n : ℝ))) (by positivity) j hstep i j hi.le le_rfl
    have hpow := one_add_pow_le_two n hn1 (show j - i ≤ n by omega)
    have hcipos : 0 < |c i| := by
      have := hci i hi.le
      by_contra h; push Not at h
      have h0 : |c i| = 0 := le_antisymm h (abs_nonneg _)
      rw [h0] at this; simp at this; linarith
    have h1 : (prodK kf i j : ℝ) * |c i| ≤ 2 * |c j| :=
      htel.trans (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
    have h2 : (prodK kf i j : ℝ) * |c i| * √(pSucc U) ≤ 2 := by nlinarith [hcj]
    rw [le_div_iff₀ hsp]
    have h3 := hci i hi.le
    have hP : (0 : ℝ) ≤ prodK kf i j := Nat.cast_nonneg _
    nlinarith [mul_nonneg hP hsp.le]
  -- assemble
  rw [sched_cost]
  push_cast
  have hq : ∀ i, √(qMass U (e i)) ≤ √(pSucc U) + √(∑ l ∈ Finset.Ico (e i) m, pN U l) := by
    intro i
    have h1 := qMass_le hU hhalt (hem i)
    rw [sum_tail_eq] at h1
    calc √(qMass U (e i)) ≤ √(pSucc U + ∑ l ∈ Finset.Ico (e i) m, pN U l) := Real.sqrt_le_sqrt h1
      _ ≤ _ := sqrt_add_le hp.le (Finset.sum_nonneg fun l _ => pN_nonneg U l)
  have hprof := profile_bound (tN t) (tN_mono t) (tN_zero t) (pN U) (pN_nonneg U) e n m he0 hmono hen
    (fun i _ j hj1 hj2 => by exact_mod_cast blockEnd_round ht i j hj1 hj2)
  rw [← tAvg_sq_eq U ht] at hprof
  have htavg : √(∑ j, haltProb U j * (t j : ℝ) ^ 2) = tAvg U t := rfl
  rw [htavg] at hprof
  have hsumbc : ∑ i ∈ Finset.range n, (blockCost t e i : ℝ) = tMax t := by
    have := tN_blockEnd_sum t n
    rw [blockEnd_last ht, tN_m ht] at this
    exact_mod_cast this.symm
  set K := K0 / √(pSucc U)
  have hK : 0 ≤ K := by positivity
  calc ∑ i ∈ Finset.range j, (blockCost t e i : ℝ) * (prodK kf i j : ℝ)
      ≤ ∑ i ∈ Finset.range j, (blockCost t e i : ℝ) * (K * (√(pSucc U) + √(∑ l ∈ Finset.Ico (e i) m, pN U l))) := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 := hprodK i (Finset.mem_range.1 hi)
        calc (prodK kf i j : ℝ) ≤ K0 * √(qMass U (e i)) / √(pSucc U) := h1
          _ = K * √(qMass U (e i)) := by simp only [K]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hq i) hK
    _ ≤ ∑ i ∈ Finset.range n, (blockCost t e i : ℝ) * (K * (√(pSucc U) + √(∑ l ∈ Finset.Ico (e i) m, pN U l))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hj)
          (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hK (by positivity)))
    _ = K * √(pSucc U) * ∑ i ∈ Finset.range n, (blockCost t e i : ℝ) +
          K * ∑ i ∈ Finset.range n, (blockCost t e i : ℝ) * √(∑ l ∈ Finset.Ico (e i) m, pN U l) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ K * √(pSucc U) * tMax t + K * (√(n : ℝ) * (2 * tAvg U t)) := by
        rw [hsumbc]
        gcongr
        calc ∑ i ∈ Finset.range n, (blockCost t e i : ℝ) * √(∑ l ∈ Finset.Ico (e i) m, pN U l)
            = ∑ i ∈ Finset.range n, ((tN t (e (i + 1)) : ℝ) - tN t (e i)) *
                √(∑ l ∈ Finset.Ico (e i) m, pN U l) :=
              Finset.sum_congr rfl fun i _ => by rw [blockCost_cast]
          _ ≤ _ := hprof
    _ = K0 * ((tMax t : ℝ) + 2 * √(n : ℝ) * tAvg U t / √(pSucc U)) := by
        simp only [K]; field_simp

end

end QCertBench.VTAAPORT
