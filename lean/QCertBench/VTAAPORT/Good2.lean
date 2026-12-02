import QCertBench.VTAAPORT.Algorithm2
import QCertBench.VTAAPORT.Main

/-!
# An attempt with enough budget succeeds with probability at least `4/5`

Constants (with `n = numBlocks t`, `λ = 1/(30√n)`, `N = 120 n`, `R = 720000 n`):
* `D = 240 √n (t_m + 2 √n τ/√p)` (or `0` if `t_m = 0`) bounds the cost of every
  good partial schedule;
* `SC = 600 √n N D` bounds the worst-case budget one search needs on the good
  event;
* `Btot = n·SC + R·D`.

If the budget is at least `Btot`, then with probability at least
`(1 - 18/N)^n (1 - 1/51) ≥ 4/5`, all searches return levels in their windows
and the output stage succeeds.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]
variable {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} {t : Fin m → ℕ}

lemma one_le_numBlocks (t : Fin m → ℕ) : 1 ≤ numBlocks t := by unfold numBlocks; omega

attribute [local irreducible] numBlocks

/-! ### Small facts -/

lemma gate_cost_zero (ht0 : tMax t = 0) (g : Gate m W) : g.cost t = 0 := by
  have hj : ∀ j : Fin m, stageCost t j = 0 := fun j => by
    have h1 : stageCost t j ≤ t j := Nat.sub_le _ _
    have h2 : t j ≤ tMax t := Finset.le_sup (f := t) (Finset.mem_univ j)
    omega
  cases g with
  | query j => exact hj j
  | queryInv j => exact hj j
  | free V => rfl

lemma circuit_cost_zero (ht0 : tMax t = 0) (C : Circuit m W) : C.cost t = 0 := by
  induction C with
  | nil => rfl
  | cons g C ih => rw [Circuit.cost_cons, gate_cost_zero ht0, ih]

lemma accLvl_anti {θ0 θ : ℝ} (h0 : 0 < θ0) (h02 : θ0 ≤ Real.pi / 2) (hθ : 0 < θ)
    (hθ2 : θ ≤ Real.pi / 2) (hle : θ0 ≤ θ) : accLvl θ hθ hθ2 ≤ accLvl θ0 h0 h02 := by
  unfold accLvl
  by_cases h6 : Real.pi / 6 ≤ θ
  · rw [dite_eq_left h6]; exact Nat.zero_le _
  · have h6' : ¬ Real.pi / 6 ≤ θ0 := fun h => h6 (h.trans hle)
    rw [dite_eq_right h6, dite_eq_right h6']
    apply Nat.find_mono
    intro ℓ hℓ
    push Not at h6
    have hs : Real.sin (2 * θ0) ≤ Real.sin (2 * θ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    have : (0 : ℝ) ≤ 2 ^ ℓ := by positivity
    nlinarith

lemma sin_sq_ge_of_window {lam x : ℝ} (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 30) (hlo : lam / 3 ≤ x)
    (hhi : x ≤ Real.pi / 2) : (lam / 4) ^ 2 ≤ Real.sin x ^ 2 := by
  have hy0 : 0 < lam / 3 := by positivity
  have hsin : Real.sin (lam / 3) ≤ Real.sin x :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhi hlo
  have hs3 := sin_gt_sub_cube_four hy0 (by linarith)
  have hl2 : lam ^ 2 ≤ 1 := by nlinarith
  have hcube : (lam / 3) ^ 3 / 4 ≤ lam / 12 := by
    have e1 : (lam / 3) ^ 3 / 4 = lam * lam ^ 2 / 108 := by ring
    rw [e1]; have := mul_le_mul_of_nonneg_left hl2 hlam0.le; linarith
  have h4 : lam / 4 ≤ Real.sin x := by linarith
  exact pow_le_pow_left₀ (by positivity) h4 2

lemma outC_good (hU : Unitaries U) (C : Circuit m W) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ weight flagSet (C.run U)) :
    ∀ (R : ℕ) (l : Option (State m W)) (c : ℕ),
      1 - (1 - s) ^ R ≤ wp U t (R + 1) (outC C R) (fun res _ _ => if res = some () then 1 else 0) l c
  | 0, l, c => by simp [outC, wp_ret]
  | R + 1, l, c => by
    simp only [outC]
    rw [wp_measure]
    simp only [ite_true, Bool.false_eq_true, ite_false, wp_ret]
    have hp1 : weight flagSet (C.run U) ≤ 1 := born_le_one hU C flagSet
    have ih := outC_good hU C s hs0 hs R (some (collapse flagSet false (C.run U))) (c + C.cost t)
    have hsle : s ≤ 1 := hs.trans hp1
    have hpow : 0 ≤ (1 - s) ^ R := pow_nonneg (by linarith) R
    have h1 : (1 - weight flagSet (C.run U)) * (1 - s) ^ R ≤ (1 - s) * (1 - s) ^ R :=
      mul_le_mul_of_nonneg_right (by linarith) hpow
    have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - weight flagSet (C.run U) by linarith)
    rw [pow_succ]
    simp only [mul_one]
    nlinarith

lemma capT_eq_of_le {R rb cc : ℕ} (h : R * cc ≤ rb) : capT R rb cc = R := by
  unfold capT
  split_ifs with h0
  · rfl
  · exact min_eq_left ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h0)).2 h)

lemma cumC_le_real (B : Circuit m W) (N : ℕ) (L : ℕ) :
    (cumC B N t L : ℝ) ≤ 4 * N * 2 ^ L * B.cost t := by
  unfold cumC lvlCost
  push_cast
  have hsum : ∑ i ∈ Finset.range (L + 1), ((2 ^ (i + 1) - 1 : ℕ) : ℝ) ≤ 4 * 2 ^ L := by
    calc ∑ i ∈ Finset.range (L + 1), ((2 ^ (i + 1) - 1 : ℕ) : ℝ)
        ≤ ∑ i ∈ Finset.range (L + 1), (2 : ℝ) * 2 ^ i :=
          Finset.sum_le_sum fun i _ => by
            have h1 : ((2 ^ (i + 1) - 1 : ℕ) : ℝ) ≤ ((2 ^ (i + 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_le _ _
            have h2 : ((2 ^ (i + 1) : ℕ) : ℝ) = 2 * 2 ^ i := by push_cast; ring
            linarith
      _ = 2 * (2 ^ (L + 1) - 1) := by
          rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
      _ ≤ 4 * 2 ^ L := by rw [pow_succ]; linarith
  have e : ∑ i ∈ Finset.range (L + 1), (N : ℝ) * (((2 ^ (i + 1) - 1 : ℕ) : ℝ) * B.cost t) =
      (N : ℝ) * B.cost t * ∑ i ∈ Finset.range (L + 1), ((2 ^ (i + 1) - 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have h0 : (0 : ℝ) ≤ N * B.cost t := by positivity
  nlinarith

/-! ### Constants -/

/-- Cost bound on good partial schedules: `240 √n (t_m + 2 √n τ/√p)`, or `0` if `t_m = 0`. -/
def D2 (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) (τ : ℝ) : ℝ :=
  if tMax t = 0 then 0 else
    240 * √(numBlocks t : ℝ) * ((tMax t : ℝ) + 2 * √(numBlocks t : ℝ) * τ / √(pSucc U))

/-- Worst-case budget of one search on the good event: `600 √n N D`. -/
def SC2 (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) (τ : ℝ) : ℝ :=
  600 * √(numBlocks t : ℝ) * (120 * numBlocks t) * D2 U t τ

/-- Budget an attempt needs: `n·SC + R·D`. -/
def Btot2 (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) (τ : ℝ) : ℝ :=
  numBlocks t * SC2 U t τ + (nOut (numBlocks t) : ℝ) * D2 U t τ

lemma lam2_pos (n : ℕ) (hn : 1 ≤ n) : 0 < lam2 n := by
  have : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  unfold lam2; positivity


/-- Lower bound for every angle on the good event (capped at `π/2`). -/
def thetaMin (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) : ℝ :=
  min (lam2 (numBlocks t) / 4 * √(pSucc U)) (Real.pi / 2)

lemma thetaMin_pos (hp : 0 < pSucc U) : 0 < thetaMin U t :=
  lt_min (mul_pos (div_pos (lam2_pos _ (one_le_numBlocks t)) (by norm_num)) (Real.sqrt_pos.2 hp))
    (by positivity)

/-- Uniform bound on the acceptance levels on the good event. -/
def L02 (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) (hp : 0 < pSucc U) : ℕ :=
  accLvl (thetaMin U t) (thetaMin_pos hp) (min_le_right _ _)

/-- Fuel for `r` remaining blocks and the output stage. -/
def fuelG (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) (hp : 0 < pSucc U)
    (r : ℕ) : ℕ :=
  r * (120 * numBlocks t * (L02 U t hp + 1) + L02 U t hp + 3) + (nOut (numBlocks t) + 1)

/-! ### The good event, block by block -/

theorem blocks_good2 (hU : Unitaries U) (hhalt : ∑ j, haltProb U j = 1) (hp : 0 < pSucc U)
    (ht : Monotone t) {τ : ℝ} (hτ : tAvg U t ≤ τ) :
    ∀ (r j : ℕ) (kf : ℕ → ℕ) (rb : ℕ) (l : Option (State m W)) (c : ℕ),
      j + r = numBlocks t →
      GoodPrefix2 (W := W) U (blockEnd t) kf (lam2 (numBlocks t) / 4) (1 / √(numBlocks t : ℝ)) j →
      (r : ℝ) * SC2 U t τ + (nOut (numBlocks t) : ℝ) * D2 U t τ ≤ rb →
      (1 - 18 / (120 * numBlocks t : ℝ)) ^ r * (50 / 51) ≤
        wp U t (fuelG U t hp r) (blocks2 t r j kf rb)
          (fun res _ _ => if res = some () then 1 else 0) l c := by
  set n := numBlocks t with hn
  set e := blockEnd t with he
  set lam := lam2 n with hlam
  set N := 120 * n with hN
  set D := D2 U t τ with hD
  set SC := SC2 U t τ with hSC
  set R := nOut n with hR
  set x0 := 1 / √(n : ℝ) with hx0
  set postS : Post (Option Unit) m W := fun res _ _ => if res = some () then 1 else 0 with hpostS
  have hpostS0 : ∀ a l c, 0 ≤ postS a l c := fun a l c => by
    simp only [postS]; split_ifs <;> norm_num
  have hn1 : 1 ≤ n := one_le_numBlocks t
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsq : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hnr
  have hsqpos : 0 < √(n : ℝ) := by linarith
  have hlampos : 0 < lam := lam2_pos n hn1
  have hlam30 : lam ≤ 1 / 30 := by
    simp only [lam, lam2]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hinvlam : 1 / lam = 30 * √(n : ℝ) := by simp only [lam, lam2]; field_simp
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hx0pos : 0 < x0 := by simp only [x0]; positivity
  have h8x0 : 8 * Real.pi * lam ≤ x0 := by
    have e1 : 8 * Real.pi * lam = (8 * Real.pi / 30) * x0 := by
      simp only [lam, lam2, x0]; field_simp
    rw [e1]
    have : 8 * Real.pi / 30 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    exact mul_le_of_le_one_left hx0pos.le this
  have h8pi : 8 * Real.pi * lam ≤ Real.pi / 2 := by
    have := mul_le_mul_of_nonneg_left hlam30 (by positivity : (0 : ℝ) ≤ 8 * Real.pi); linarith
  have hsp : 0 < √(pSucc U) := Real.sqrt_pos.2 hp
  have htavg0 : 0 ≤ tAvg U t := Real.sqrt_nonneg _
  have hτ0 : 0 ≤ τ := htavg0.trans hτ
  have hD0 : 0 ≤ D := by simp only [D, D2]; split_ifs <;> positivity
  have hSC0 : 0 ≤ SC := by simp only [SC, SC2]; positivity
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have he0 : e 0 = 0 := rfl
  have hmono : Monotone e := blockEnd_mono t
  have hen : e n = m := blockEnd_last ht
  have hem : ∀ i, e i ≤ m := blockEnd_le t
  have hN64 : 64 ≤ N := by simp only [N]; omega
  have hNr : (N : ℝ) = 120 * n := by simp [N]
  -- cost of good partial schedules
  have hcostD : ∀ j ≤ n, ∀ kf, GoodPrefix2 (W := W) U e kf (lam / 4) x0 j →
      ((schedCirc e kf j : Circuit m W).cost t : ℝ) ≤ D := by
    intro j hj kf hg
    by_cases hT : tMax t = 0
    · rw [circuit_cost_zero hT]; simp only [D, D2, ite_eq_left hT, Nat.cast_zero, le_refl]
    · simp only [D, D2, ite_eq_right hT]
      refine (sched_cost_le2 hU hhalt hp ht (by positivity) (by linarith) hj kf hg).trans ?_
      have e2 : 2 / (lam / 4) = 240 * √(n : ℝ) := by simp only [lam, lam2]; field_simp; ring
      rw [e2]
      gcongr
  intro r
  induction r with
  | zero =>
    intro j kf rb l c hj hg hrb
    simp only [add_zero] at hj
    subst hj
    simp only [pow_zero, one_mul]
    have hn0 : n - 1 + 1 = n := by omega
    have hα := (hg (n - 1) (by omega)).2.1
    rw [hn0, ← weight_flag_sched hU hhalt he0 hmono hen kf] at hα
    have hs : (lam / 4) ^ 2 = 1 / (14400 * n) := by
      simp only [lam, lam2]; rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hs] at hα
    have hcost := hcostD n le_rfl kf hg
    have hbud : R * (schedCirc e kf n : Circuit m W).cost t ≤ rb := by
      have h1 : ((R * (schedCirc e kf n : Circuit m W).cost t : ℕ) : ℝ) ≤ R * D := by
        push_cast; exact mul_le_mul_of_nonneg_left hcost hR0
      have h2 : (R : ℝ) * D ≤ rb := by simpa using hrb
      exact_mod_cast h1.trans h2
    have hcap := capT_eq_of_le hbud
    have hout := outC_good (t := t) hU (schedCirc e kf n) (1 / (14400 * n)) (by positivity) hα R l c
    have hpow := one_sub_pow_le (1 / (14400 * n)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith) R
    have h51 : (1 : ℝ) / (1 + (R : ℝ) * (1 / (14400 * n))) = 1 / 51 := by
      simp only [R, nOut]; push_cast; field_simp; ring
    rw [h51] at hpow
    have hfuel : fuelG U t hp 0 = R + 1 := by simp only [fuelG, zero_mul, zero_add, hn, hR]
    have hbody0 : (blocks2 t 0 n kf rb : Prog m W (Option Unit)) = outC (schedCirc e kf n) R := by
      rw [show (blocks2 t 0 n kf rb : Prog m W (Option Unit)) =
        outC (schedCirc e kf n) (capT R rb ((schedCirc e kf n : Circuit m W).cost t)) from rfl, hcap]
    rw [hfuel, hbody0]
    linarith
  | succ r ih =>
    intro j kf rb l c hj hg hrb
    have hjn : j < n := by omega
    -- positive amplitude (whether or not the block is empty)
    have hβeq := beta2_eq (k := kf) hU he0 hmono j
    have hq1 : pSucc U ≤ qMass U (e (j + 1)) := qMass_ge_pSucc hU (hem _)
    have hcj : (lam / 4) ^ 2 ≤ cSeq e kf U j ^ 2 := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp only [cSeq, one_pow]
        have : lam / 4 ≤ 1 := by linarith
        exact pow_le_one₀ (by positivity) this
      · obtain ⟨l', rfl⟩ : ∃ l', j = l' + 1 := ⟨j - 1, by omega⟩
        have hα := (hg l' (by omega)).2.1
        rw [weight_sched hU he0 hmono] at hα
        have hq : qMass U (e (l' + 1)) ≤ 1 := qMass_le_one hU _
        have hc2 : 0 ≤ cSeq e kf U (l' + 1) ^ 2 := sq_nonneg _
        exact hα.trans (mul_le_of_le_one_right hc2 hq)
    have hβlow : (lam / 4) ^ 2 * pSucc U ≤ beta2 (W := W) e kf U j := by
      rw [hβeq]; exact mul_le_mul hcj hq1 hp.le (sq_nonneg _)
    have hβpos : 0 < beta2 (W := W) e kf U j := lt_of_lt_of_le (by positivity) hβlow
    set X := (1 - 18 / (120 * n : ℝ)) ^ r * (50 / 51) with hX
    have hfac : 18 / (120 * n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hfac0 : 0 ≤ 1 - 18 / (120 * n : ℝ) := by linarith
    have hX0 : 0 ≤ X := by have := pow_nonneg hfac0 r; positivity
    have hrb' : ((r : ℝ) + 1) * SC + R * D ≤ rb := by push_cast at hrb; exact hrb
    by_cases hempty : e j = e (j + 1)
    · -- skipped block: `k = 0`, nothing is spent
      set kf' := Function.update kf (j + 1) 0 with hkf'
      have hagree : ∀ i ≤ j, kf i = kf' i := fun i hi => by
        simp only [kf']; rw [Function.update_of_ne (by omega)]
      have hβ'' : beta2 (W := W) e kf' U j = beta2 (W := W) e kf U j := (beta2_congr U hagree).symm
      have hk' : kf' (j + 1) = 0 := by simp [kf']
      have hnew : BlockGood2 (W := W) U e kf' (lam / 4) x0 j := by
        refine ⟨by rw [hβ'']; exact hβpos, ?_, Or.inl hk'⟩
        rw [schedCirc_succ, weight_ampCircuit hU, hk']
        have hβ1 : beta2 (W := W) e kf U j ≤ 1 := weight_run_le_one hU _ _
        have hw : weight (mgSet (e (j + 1))) ((blockIn e kf' j : Circuit m W).run U) =
            beta2 (W := W) e kf U j := hβ''
        rw [hw]
        simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
        rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (beta2 (W := W) e kf U j)])
          (Real.sqrt_le_one.2 hβ1), Real.sq_sqrt hβpos.le, hβeq, ← hempty]
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; simp only [cSeq, one_pow, one_mul, he0, qMass_zero]
          have : lam / 4 ≤ 1 := by linarith
          exact pow_le_one₀ (by positivity) this
        · obtain ⟨l', rfl⟩ : ∃ l', j = l' + 1 := ⟨j - 1, by omega⟩
          have hα := (hg l' (by omega)).2.1
          rwa [weight_sched hU he0 hmono] at hα
      have hg' := goodPrefix2_update U hg 0 hnew
      have hbody : (blocks2 t (r + 1) j kf rb : Prog m W (Option Unit)) = blocks2 t r (j + 1) kf' rb := by
        rw [blocks2, ite_eq_left hempty]
      rw [hbody]
      have hbud' : (r : ℝ) * SC + R * D ≤ rb := by
        have : ((r : ℝ) + 1) * SC = r * SC + SC := by ring
        linarith
      have hih := ih (j + 1) kf' rb l c (by omega) hg' hbud'
      have hfuelmono : fuelG U t hp r ≤ fuelG U t hp (r + 1) := by
        simp only [fuelG]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ r)) _
      calc (1 - 18 / (120 * n : ℝ)) ^ (r + 1) * (50 / 51) ≤ X := by
            have hfac1 : 1 - 18 / (120 * n : ℝ) ≤ 1 := by
              have : 0 ≤ 18 / (120 * n : ℝ) := by positivity
              linarith
            rw [pow_succ]
            calc (1 - 18 / (120 * n : ℝ)) ^ r * (1 - 18 / (120 * n : ℝ)) * (50 / 51)
                = (1 - 18 / (120 * n : ℝ)) ^ r * (50 / 51) * (1 - 18 / (120 * n : ℝ)) := by ring
              _ ≤ (1 - 18 / (120 * n : ℝ)) ^ r * (50 / 51) * 1 :=
                  mul_le_mul_of_nonneg_left hfac1 (by positivity)
              _ = X := by rw [mul_one]
        _ ≤ wp U t (fuelG U t hp r) (blocks2 t r (j + 1) kf' rb) postS l c := hih
        _ ≤ _ := wp_fuel_le hU hfuelmono _ _ hpostS0 l c
    · -- a real search
      set Bj := (blockIn e kf j : Circuit m W) with hBj
      set Sj := (mgSet (e (j + 1)) : Set (Idx m W)) with hSj
      have hβ' : 0 < weight Sj (Bj.run U) := hβpos
      set θ := Real.arcsin (√(weight Sj (Bj.run U))) with hθdef
      have hθ : 0 < θ := Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ')
      have hθ2 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      set L := accLvl θ hθ hθ2 with hL
      have hθmin : lam / 4 * √(pSucc U) ≤ θ := by
        have h1 : lam / 4 * √(pSucc U) ≤ √(weight Sj (Bj.run U)) := by
          rw [← Real.sqrt_sq (show 0 ≤ lam / 4 by positivity), ← Real.sqrt_mul (sq_nonneg _)]
          exact Real.sqrt_le_sqrt hβlow
        have h2 : √(weight Sj (Bj.run U)) ≤ θ := by
          have hs1 : √(weight Sj (Bj.run U)) ≤ 1 := Real.sqrt_le_one.2 (weight_run_le_one hU _ _)
          have := Real.sin_le (Real.arcsin_nonneg.2 (Real.sqrt_nonneg (weight Sj (Bj.run U))))
          rwa [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (weight Sj (Bj.run U))]) hs1] at this
        linarith
      have hLle : L ≤ L02 U t hp := by
        unfold L02
        exact accLvl_anti _ _ hθ hθ2 ((min_le_left _ _).trans hθmin)
      have hlowL : 1 / 16 ≤ 2 ^ L * θ := le_trans (lowLvl_spec θ hθ) (by
        have : (2 : ℝ) ^ lowLvl θ hθ ≤ 2 ^ L :=
          pow_le_pow_right₀ (by norm_num) (lowLvl_le_accLvl θ hθ hθ2)
        exact mul_le_mul_of_nonneg_right this hθ.le)
      have hhiL : 2 ^ L * θ ≤ Real.pi / 2 := window_upper θ hθ hθ2 le_rfl
      -- a level in the window gives a good block
      have hgood_of : ∀ ℓ : ℕ, 1 / 16 ≤ 2 ^ ℓ * θ → 2 ^ ℓ * θ ≤ Real.pi / 2 →
          GoodPrefix2 (W := W) U e (Function.update kf (j + 1) (chooseK2 ℓ lam)) (lam / 4) x0 (j + 1) ∧
          (2 : ℝ) ^ ℓ * lam ≤ 3 * Real.pi / 2 * (2 * chooseK2 ℓ lam + 1) ∧
          ((schedCirc e (Function.update kf (j + 1) (chooseK2 ℓ lam)) (j + 1) : Circuit m W).cost t : ℝ) =
            (2 * chooseK2 ℓ lam + 1) * (Bj.cost t : ℝ) := by
        intro ℓ hlo hhi
        set kf' := Function.update kf (j + 1) (chooseK2 ℓ lam) with hkf'
        have hagree : ∀ i ≤ j, kf i = kf' i := fun i hi => by
          simp only [kf']; rw [Function.update_of_ne (by omega)]
        have hβ'' : beta2 (W := W) e kf' U j = weight Sj (Bj.run U) := by
          rw [← beta2_congr U hagree]; rfl
        have hk' : kf' (j + 1) = chooseK2 ℓ lam := by simp [kf']
        obtain ⟨hs1, hs2, hs3⟩ := chooseK2_spec hθ hlo hhi hlampos
        have hxle : (2 * (chooseK2 ℓ lam : ℝ) + 1) * θ ≤ Real.pi / 2 := by
          rcases hs2 with h0 | h1
          · rw [h0]; simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]; exact hθ2
          · linarith
        have hnew : BlockGood2 (W := W) U e kf' (lam / 4) x0 j := by
          refine ⟨by rw [hβ'']; exact hβ', ?_, ?_⟩
          · rw [schedCirc_succ, weight_ampCircuit hU, hk', blockIn_congr (fun i hi => (hagree i hi).symm)]
            exact sin_sq_ge_of_window hlampos hlam30 hs1 hxle
          · rw [hβ'', hk']
            rcases hs2 with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (h1.trans h8x0)
        refine ⟨goodPrefix2_update U hg _ hnew, hs3, ?_⟩
        rw [schedCirc_succ, ampCircuit_cost, ← hk', blockIn_congr (fun i hi => (hagree i hi).symm)]
        push_cast; ring
      -- the budget this search needs
      obtain ⟨hgL, hsL, hcL⟩ := hgood_of L hlowL hhiL
      have hcumL : (cumC Bj N t L : ℝ) ≤ SC := by
        have h1 := cumC_le_real (t := t) Bj N L
        have h2 := hcostD (j + 1) (by omega) _ hgL
        rw [hcL] at h2
        have hcB0 : (0 : ℝ) ≤ Bj.cost t := Nat.cast_nonneg _
        have hK0 : (0 : ℝ) ≤ 2 * chooseK2 L lam + 1 := by positivity
        have h2L : (2 : ℝ) ^ L ≤ 3 * Real.pi / 2 * (2 * chooseK2 L lam + 1) * (1 / lam) := by
          calc (2 : ℝ) ^ L = 2 ^ L * lam * (1 / lam) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right hsL (by positivity)
        rw [hinvlam] at h2L
        have hSCeq : SC = 600 * √(n : ℝ) * (120 * (n : ℝ)) * D := rfl
        rw [hSCeq]
        rw [hNr] at h1
        have hn0 : (0 : ℝ) ≤ n := by positivity
        generalize (2 * (chooseK2 L lam : ℝ) + 1) = K at h2 h2L hK0
        generalize (Bj.cost t : ℝ) = cB at h1 h2 hcB0
        generalize (2 : ℝ) ^ L = P at h1 h2L
        generalize √(n : ℝ) = sq at h2L hsqpos ⊢
        have hP : 0 ≤ (n : ℝ) * sq * D := by positivity
        calc (cumC Bj N t L : ℝ) ≤ 4 * (120 * n) * P * cB := h1
          _ ≤ 4 * (120 * n) * (3 * Real.pi / 2 * K * (30 * sq)) * cB := by gcongr
          _ = 4 * (120 * n) * (3 * Real.pi / 2) * 30 * sq * (K * cB) := by ring
          _ ≤ 4 * (120 * n) * (3 * Real.pi / 2) * 30 * sq * D := by gcongr
          _ ≤ 600 * sq * (120 * n) * D := by
              have := mul_le_mul_of_nonneg_right (show 21600 * Real.pi ≤ 72000 by linarith) hP
              linarith
      have hcapL : cumC Bj N t L ≤ rb := by
        have : (cumC Bj N t L : ℝ) ≤ rb := by
          have h2 : (0 : ℝ) ≤ R * D := mul_nonneg hR0 hD0
          have h3 : (0 : ℝ) ≤ r * SC := mul_nonneg (Nat.cast_nonneg _) hSC0
          have h4 : ((r : ℝ) + 1) * SC = r * SC + SC := by ring
          linarith
        exact_mod_cast this
      -- the search succeeds
      have hsg := searchC_good (B := Bj) (S := Sj) (t := t) hU hN64 hβ' rb hcapL l c
      set FS := 120 * n * (L02 U t hp + 1) + L02 U t hp + 3 with hFS
      set ps : Post (Option ℕ) m W := fun res _ c' => if (∃ ℓ, res = some ℓ ∧ 1 / 16 ≤ 2 ^ ℓ * θ ∧
          2 ^ ℓ * θ ≤ Real.pi / 2 ∧ c' ≤ c + cumC Bj N t ℓ ∧ ℓ ≤ L) then 1 else 0 with hps
      have hps0 : ∀ a l c, 0 ≤ ps a l c := fun a l c => by simp only [ps]; split_ifs <;> norm_num
      have hsg' : 1 - 18 / (N : ℝ) ≤ wp U t FS (searchC Bj Sj N t rb 0) ps l c := by
        refine hsg.trans (wp_fuel_le hU ?_ _ ps hps0 l c)
        have key : ∀ (N' L' L0' : ℕ), L' ≤ L0' →
            1 + N' * (L' + 1) + 1 + L' + 1 ≤ N' * (L0' + 1) + L0' + 3 := by
          intro N' L' L0' h
          have := Nat.mul_le_mul_left N' (show L' + 1 ≤ L0' + 1 by omega)
          omega
        exact key N L (L02 U t hp) hLle
      -- the remaining blocks, from a level in the window
      have hcont : ∀ ℓ l' c', 1 / 16 ≤ 2 ^ ℓ * θ → 2 ^ ℓ * θ ≤ Real.pi / 2 → ℓ ≤ L →
          X ≤ wp U t (fuelG U t hp r) (blocks2 t r (j + 1) (Function.update kf (j + 1) (chooseK2 ℓ lam))
            (rb - cumC Bj N t ℓ)) postS l' c' := by
        intro ℓ l' c' hlo hhi hℓL
        obtain ⟨hg', _, _⟩ := hgood_of ℓ hlo hhi
        have hcum : cumC Bj N t ℓ ≤ cumC Bj N t L :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
        apply ih (j + 1) _ (rb - cumC Bj N t ℓ) l' c' (by omega) hg'
        have hcast : ((rb - cumC Bj N t ℓ : ℕ) : ℝ) = rb - cumC Bj N t ℓ := by
          rw [Nat.cast_sub (hcum.trans hcapL)]
        have hcumr : (cumC Bj N t ℓ : ℝ) ≤ cumC Bj N t L := by exact_mod_cast hcum
        rw [hcast]
        have h4 : ((r : ℝ) + 1) * SC = r * SC + SC := by ring
        linarith
      have hfuel : fuelG U t hp (r + 1) = FS + fuelG U t hp r := by
        simp only [fuelG, FS]; ring
      rw [hfuel, pow_succ, blocks2, ite_eq_right hempty]
      refine le_trans ?_ (wp_bind_ge hU _ _ _ _ _ hpostS0 l c)
      calc (1 - 18 / (120 * n : ℝ)) ^ r * (1 - 18 / (120 * n : ℝ)) * (50 / 51)
          = X * (1 - 18 / (N : ℝ)) := by rw [hNr]; ring
        _ ≤ X * wp U t FS (searchC Bj Sj N t rb 0) ps l c := mul_le_mul_of_nonneg_left hsg' hX0
        _ = wp U t FS (searchC Bj Sj N t rb 0) (fun a l c => X * ps a l c) l c :=
            (wp_smul _ _ _ _ _ _).symm
        _ ≤ _ := by
            apply wp_mono hU
            intro a l' c'
            simp only [ps]
            split_ifs with h
            · obtain ⟨ℓ, rfl, hlo, hhi, _, hℓL⟩ := h
              rw [mul_one]; exact hcont ℓ l' c' hlo hhi hℓL
            · rw [mul_zero]; exact wp_nonneg hU _ _ _ hpostS0 _ _

/-- **An attempt whose budget covers `Btot` succeeds with probability at least `4/5`.** -/
theorem attempt_good (hU : Unitaries U) (hhalt : ∑ j, haltProb U j = 1) (hp : 0 < pSucc U)
    (ht : Monotone t) {τ : ℝ} (hτ : tAvg U t ≤ τ) {e : ℕ}
    (hE : Btot2 U t τ ≤ 2 ^ e * (tMax t : ℝ)) (l : Option (State m W)) (c : ℕ) :
    4 / 5 ≤ wp U t (fuelG U t hp (numBlocks t)) (attempt t e)
      (fun res _ _ => if res = some () then 1 else 0) l c := by
  have h := blocks_good2 hU hhalt hp ht hτ (numBlocks t) 0 (fun _ => 0) (2 ^ e * tMax t) l c
    (by simp) (fun l hl => absurd hl (Nat.not_lt_zero l)) (by push_cast; exact hE)
  refine le_trans ?_ h
  set n := numBlocks t
  have hn1 : 1 ≤ n := one_le_numBlocks t
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hx : -2 ≤ -(18 / (120 * n : ℝ)) := by
    have : 18 / (120 * n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hb := one_add_mul_le_pow hx n
  have h6 : (n : ℝ) * -(18 / (120 * n : ℝ)) = -(3 / 20) := by field_simp; ring
  rw [h6, ← sub_eq_add_neg, ← sub_eq_add_neg] at hb
  linarith

end

end QCertBench.VTAAPORT
