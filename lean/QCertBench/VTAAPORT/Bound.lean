import QCertBench.VTAAPORT.Algorithm

/-!
# Deterministic cost bound on good schedules

If the first `j` blocks are good, then
`cost(A'_j) ≤ 72 √n (t_m + 2 √n t_avg / √p_succ)`.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

/-- Halting probabilities indexed by `ℕ` (zero beyond `m`). -/
def pN (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (j : ℕ) : ℝ :=
  if h : j < m then haltProb U ⟨j, h⟩ else 0

lemma pN_nonneg (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (j : ℕ) : 0 ≤ pN U j := by
  unfold pN; split_ifs
  · exact weight_nonneg _ _
  · exact le_rfl

lemma sum_tail_eq (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => e ≤ j.val), haltProb U j =
      ∑ j ∈ Finset.Ico e m, pN U j := by
  rw [Finset.sum_filter]
  have h1 := Fin.sum_univ_eq_sum_range (fun j => if e ≤ j then pN U j else 0) m
  have h2 : ∀ j : Fin m, (if e ≤ j.val then haltProb U j else 0) =
      (fun j => if e ≤ j then pN U j else 0) j.val := by
    intro j; simp [pN, j.isLt]
  rw [Finset.sum_congr rfl fun j _ => h2 j, h1, ← Finset.sum_filter]
  congr 1
  ext j; simp [Finset.mem_Ico]; omega

lemma tAvg_sq_eq (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) {t : Fin m → ℕ}
    (ht : Monotone t) :
    ∑ j, haltProb U j * (t j : ℝ) ^ 2 = ∑ j ∈ Finset.range m, pN U j * (tN t (j + 1) : ℝ) ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => pN U j * (tN t (j + 1) : ℝ) ^ 2) m]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [pN, j.isLt, tN_succ ht]

lemma tN_blockEnd_sum (t : Fin m → ℕ) : ∀ k,
    tN t (blockEnd t k) = ∑ i ∈ Finset.range k, blockCost t (blockEnd t) i
  | 0 => rfl
  | k + 1 => by
    rw [Finset.sum_range_succ, ← tN_blockEnd_sum t k, blockCost, ← tN_add,
      Nat.add_sub_cancel' (blockEnd_mono t (Nat.le_succ k))]

lemma blockCost_cast (t : Fin m → ℕ) (i : ℕ) :
    (blockCost t (blockEnd t) i : ℝ) =
      (tN t (blockEnd t (i + 1)) : ℝ) - tN t (blockEnd t i) := by
  have := tN_add t (blockEnd t i) (blockEnd t (i + 1) - blockEnd t i)
  rw [Nat.add_sub_cancel' (blockEnd_mono t (Nat.le_succ i))] at this
  rw [this, blockCost]; push_cast; ring

lemma qMass_ge_pSucc {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    {e : ℕ} (he : e ≤ m) : pSucc U ≤ qMass U e := by
  rw [qMass_eq_final hU he]; exact weight_mono (flagSet_subset_mgSet e) _

lemma qMass_le_one {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U) (e : ℕ) :
    qMass U e ≤ 1 := by
  have := weight_le_nsq (mgSet e) (prefixOp U e *ᵥ ket0)
  rw [nsq_prefix hU] at this; exact this

lemma qMass_zero (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) : qMass U 0 = 1 := by
  have : (mgSet 0 : Set (Idx m W)) = Set.univ := by
    ext i; simp [mgSet, badSet, haltSet]
  rw [qMass, this, weight_univ]
  simp [prefixOp, nsq_ket0]

lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  have h : a + b ≤ (√a + √b) ^ 2 := by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  calc √(a + b) ≤ √((√a + √b) ^ 2) := Real.sqrt_le_sqrt h
    _ = √a + √b := Real.sqrt_sq (by positivity)

/-- Telescoping with a bounded number of good steps. -/
theorem prodK_telescope_le (k : ℕ → ℕ) (c : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (J : ℕ)
    (hstep : ∀ l < J, (2 * k (l + 1) + 1 : ℝ) * |c l| ≤ r * |c (l + 1)|) (i : ℕ) :
    ∀ n, i ≤ n → n ≤ J → (prodK k i n : ℝ) * |c i| ≤ r ^ (n - i) * |c n| := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _; simp [prodK]
  | succ n hin ih =>
    intro hJ
    have e1 : (prodK k i (n + 1) : ℝ) = (prodK k i n : ℝ) * (2 * k (n + 1) + 1) := by
      unfold prodK; rw [Finset.prod_Ioc_succ_top (by omega)]; push_cast; ring
    rw [e1, show n + 1 - i = (n - i) + 1 by omega, pow_succ]
    have ih' := ih (by omega)
    have hs := hstep n (by omega)
    calc (prodK k i n : ℝ) * (2 * k (n + 1) + 1) * |c i|
        = ((prodK k i n : ℝ) * |c i|) * (2 * k (n + 1) + 1) := by ring
      _ ≤ (r ^ (n - i) * |c n|) * (2 * k (n + 1) + 1) :=
          mul_le_mul_of_nonneg_right ih' (by positivity)
      _ = r ^ (n - i) * ((2 * k (n + 1) + 1) * |c n|) := by ring
      _ ≤ r ^ (n - i) * (r * |c (n + 1)|) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = r ^ (n - i) * r * |c (n + 1)| := by ring

lemma one_add_pow_le_two (n : ℕ) (hn : 1 ≤ n) {d : ℕ} (hd : d ≤ n) :
    (1 + 1 / (2 * (n : ℝ))) ^ d ≤ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 + 1 / (2 * (n : ℝ))) ^ d ≤ (1 + 1 / (2 * (n : ℝ))) ^ n :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hd
  have h2 : (1 + 1 / (2 * (n : ℝ))) ^ n ≤ Real.exp (1 / 2) := by
    have := Real.add_one_le_exp (1 / (2 * (n : ℝ)))
    calc (1 + 1 / (2 * (n : ℝ))) ^ n ≤ (Real.exp (1 / (2 * (n : ℝ)))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = Real.exp (n * (1 / (2 * (n : ℝ)))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (1 / 2) := by congr 1; field_simp
  have h3 : Real.exp (1 / 2) ≤ 2 := by
    have h := Real.exp_le_exp.2 (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    rwa [Real.exp_log (by norm_num)] at h
  linarith

/-- **Deterministic cost bound.** -/
theorem sched_cost_le {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (hhalt : ∑ j, haltProb U j = 1) (hp : 0 < pSucc U) {t : Fin m → ℕ} (ht : Monotone t)
    {j : ℕ} (hj : j ≤ numBlocks t) (kf : ℕ → ℕ)
    (hg : GoodPrefix (W := W) U (blockEnd t) kf (lamN (numBlocks t)) j) :
    ((schedCirc (blockEnd t) kf j : Circuit m W).cost t : ℝ) ≤
      72 * √(numBlocks t : ℝ) *
        ((tMax t : ℝ) + 2 * √(numBlocks t : ℝ) * tAvg U t / √(pSucc U)) := by
  set n := numBlocks t with hn
  set e := blockEnd t with he
  set lam := lamN n with hlam
  set c := cSeq (W := W) e kf U
  have hn1 : 1 ≤ n := by simp [n, numBlocks]
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsq : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hnr
  have hsqpos : 0 < √(n : ℝ) := by linarith
  have hlampos : 0 < lam := by simp only [lam, lamN]; positivity
  have hlam9 : 9 * lam = 1 / √(n : ℝ) := by simp only [lam, lamN]; field_simp
  have hlam_le : lam ≤ 1 / 9 := by
    simp only [lam, lamN]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have he0 : e 0 = 0 := rfl
  have hmono : Monotone e := blockEnd_mono t
  have hen : e n = m := blockEnd_last ht
  have hem : ∀ i, e i ≤ m := blockEnd_le t
  have hsp : 0 < √(pSucc U) := Real.sqrt_pos.2 hp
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
  have hci : ∀ i ≤ j, 2 ≤ |c i| * (72 * √(n : ℝ)) * √(qMass U (e i)) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp only [c, cSeq, abs_one, one_mul, he0, qMass_zero, Real.sqrt_one, mul_one]
      nlinarith
    · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      have hα := alpha_ge_of_blockGood hU hlampos hlam_le (hg l (by omega))
      rw [weight_sched hU he0 hmono] at hα
      have hq0 : 0 ≤ qMass U (e (l + 1)) := le_trans hp.le (qMass_ge_pSucc hU (hem _))
      have hprod : lam / 4 ≤ |c (l + 1)| * √(qMass U (e (l + 1))) := by
        have : (lam / 4) ^ 2 ≤ (|c (l + 1)| * √(qMass U (e (l + 1)))) ^ 2 := by
          rw [mul_pow, sq_abs, Real.sq_sqrt hq0]; exact hα
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
      have h72 : 72 * √(n : ℝ) * lam = 8 := by
        simp only [lam, lamN]; field_simp; ring
      nlinarith
  -- per-step inequality
  have hstep : ∀ l < j, (2 * kf (l + 1) + 1 : ℝ) * |c l| ≤ (1 + 1 / (2 * (n : ℝ))) * |c (l + 1)| := by
    intro l hl
    obtain ⟨hb, _, hhi⟩ := hg l hl
    have hb1 : beta2 (W := W) e kf U l ≤ 1 := weight_run_le_one hU _ _
    have hx : kf (l + 1) = 0 ∨ (2 * kf (l + 1) + 1) * Real.arcsin (√(beta2 (W := W) e kf U l)) ≤ 1 := by
      rcases hhi with h | h
      · exact Or.inl h
      · right; rw [hlam9] at h; exact h.trans (by rw [div_le_one hsqpos]; exact hsq)
    have hgain := gain_ineq hb hb1 (kf (l + 1)) hx
    have hob : (if kf (l + 1) = 0 then 1 else
        1 + ((2 * kf (l + 1) + 1) * Real.arcsin (√(beta2 (W := W) e kf U l))) ^ 2 / 2) ≤
        1 + 1 / (2 * (n : ℝ)) := by
      split_ifs with hk
      · have : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
        linarith
      · have hxle := hhi.resolve_left hk
        rw [hlam9] at hxle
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
  have hprodK : ∀ i < j, (prodK kf i j : ℝ) ≤
      72 * √(n : ℝ) * √(qMass U (e i)) / √(pSucc U) := by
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
  set K := 72 * √(n : ℝ) / √(pSucc U)
  have hK : 0 ≤ K := by positivity
  calc ∑ i ∈ Finset.range j, (blockCost t e i : ℝ) * (prodK kf i j : ℝ)
      ≤ ∑ i ∈ Finset.range j, (blockCost t e i : ℝ) * (K * (√(pSucc U) + √(∑ l ∈ Finset.Ico (e i) m, pN U l))) := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 := hprodK i (Finset.mem_range.1 hi)
        calc (prodK kf i j : ℝ) ≤ 72 * √(n : ℝ) * √(qMass U (e i)) / √(pSucc U) := h1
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
    _ = 72 * √(n : ℝ) * ((tMax t : ℝ) + 2 * √(n : ℝ) * tAvg U t / √(pSucc U)) := by
        simp only [K]; field_simp

end

end QCertBench.VTAAPORT
