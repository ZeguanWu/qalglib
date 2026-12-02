import QCertBench.VTAAPORT.Bound

/-!
# Main theorem: `VTAA.Statement`

Constants: `C = 10^11`, `κ = 5`.  With `n = numBlocks t`, `N = 120 n`,
`R = 64800 n`, `D = 72 √n (t_m + 2√n τ/√p)` and `SC = 203 √n N D`:
* every flagged output is `|succ⟩` (for every transcript);
* with probability `≥ (1 - 20/N)^n (1 - 1/51) ≥ 2/3`, all blocks are good, total
  cost is at most `n·SC + R·D ≤ C (t_m + τ/√p) log(t_m+2)^5`, and the output
  stage succeeds.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

attribute [local irreducible] numBlocks

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]
variable {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} {t : Fin m → ℕ}

/-! ### No wrong flagged output -/

/-- Post-condition "flag set but wrong output". -/
def postBad (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) : Post Bool m W :=
  fun flag last _ => if flag = true ∧ ¬ IsSucc U last then 1 else 0

lemma outputTrials_bad (C : Circuit m W)
    (hC : 0 < weight flagSet (C.run U) → IsSucc U (some (collapse flagSet true (C.run U)))) :
    ∀ (R fuel : ℕ) (l : Option (State m W)) (c : ℕ),
      wp U t fuel (outputTrials C R) (postBad U) l c = 0
  | _, 0, _, _ => rfl
  | 0, fuel + 1, l, c => by simp [outputTrials, wp_ret, postBad]
  | R + 1, fuel + 1, l, c => by
    simp only [outputTrials]
    rw [wp_measure]
    have h2 : wp U t fuel (if false = true then .ret true else outputTrials C R) (postBad U)
        (some (collapse flagSet false (C.run U))) (c + C.cost t) = 0 := by
      simp only [Bool.false_eq_true, ite_false]; exact outputTrials_bad C hC R fuel _ _
    have h1 : weight flagSet (C.run U) * wp U t fuel (if true = true then .ret true else outputTrials C R)
        (postBad U) (some (collapse flagSet true (C.run U))) (c + C.cost t) = 0 := by
      simp only [ite_true]
      rcases Nat.eq_zero_or_pos fuel with hf | hf
      · subst hf; simp [wp_zero_fuel]
      · obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
        rw [wp_ret]
        rcases (weight_nonneg flagSet (C.run U)).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
        · simp [postBad, hC h0]
    rw [h1, h2]; ring

lemma blocksFrom_bad (hU : Unitaries U) (hhalt : ∑ j, haltProb U j = 1) (ht : Monotone t) :
    ∀ (r j : ℕ) (kf : ℕ → ℕ) (fuel : ℕ) (l : Option (State m W)) (c : ℕ),
      wp U t fuel (blocksFrom t r j kf) (postBad U) l c = 0
  | 0, j, kf, fuel, l, c =>
    outputTrials_bad _ (isSucc_collapse hU hhalt rfl (blockEnd_mono t) (blockEnd_last ht) kf) _ _ _ _
  | r + 1, j, kf, fuel, l, c => by
    simp only [blocksFrom]
    exact wp_bind_zero fuel _ _ _ (fun a n' l' c' => blocksFrom_bad hU hhalt ht r _ _ n' l' c') l c

/-! ### Output stage -/

/-- Post-condition "flag set, correct output, cost within `B`". -/
def postG (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (B : ℝ) : Post Bool m W :=
  fun flag last cost => if flag = true ∧ (cost : ℝ) ≤ B ∧ IsSucc U last then 1 else 0

lemma postG_nonneg (B : ℝ) : ∀ a l c, 0 ≤ postG U B a l c := by
  intro a l c; simp only [postG]; split_ifs <;> norm_num

lemma outputTrials_good (hU : Unitaries U) (B : ℝ) (C : Circuit m W) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ weight flagSet (C.run U))
    (hC : 0 < weight flagSet (C.run U) → IsSucc U (some (collapse flagSet true (C.run U)))) :
    ∀ (R : ℕ) (l : Option (State m W)) (c : ℕ), (c : ℝ) + R * C.cost t ≤ B →
      1 - (1 - s) ^ R ≤ wp U t (R + 1) (outputTrials C R) (postG U B) l c
  | 0, l, c, _ => by simp [outputTrials, wp_ret, postG]
  | R + 1, l, c, hc => by
    simp only [outputTrials]
    rw [wp_measure]
    set p := weight flagSet (C.run U)
    have hp1 : p ≤ 1 := born_le_one hU C flagSet
    have hp0 : 0 ≤ p := born_nonneg C flagSet
    have ih := outputTrials_good hU B C s hs0 hs hC R (some (collapse flagSet false (C.run U)))
      (c + C.cost t) (by push_cast at hc ⊢; linarith)
    have h1 : p * wp U t (R + 1) (if true = true then .ret true else outputTrials C R) (postG U B)
        (some (collapse flagSet true (C.run U))) (c + C.cost t) = p := by
      simp only [ite_true, wp_ret]
      rcases hp0.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · have hcost : ((c + C.cost t : ℕ) : ℝ) ≤ B := by
          push_cast at hc ⊢
          have : (0 : ℝ) ≤ R * C.cost t := by positivity
          linarith
        have hval : postG U B true (some (collapse flagSet true (C.run U))) (c + C.cost t) = 1 := by
          unfold postG; rw [ite_eq_left ⟨rfl, hcost, hC h0⟩]
        rw [hval, mul_one]
    have h2 : wp U t (R + 1) (if false = true then .ret true else outputTrials C R) (postG U B)
        (some (collapse flagSet false (C.run U))) (c + C.cost t) =
        wp U t (R + 1) (outputTrials C R) (postG U B)
          (some (collapse flagSet false (C.run U))) (c + C.cost t) := by
      simp only [Bool.false_eq_true, ite_false]
    rw [h1, h2]
    have hsle : s ≤ 1 := hs.trans hp1
    have hpow : 0 ≤ (1 - s) ^ R := pow_nonneg (by linarith) R
    have : (1 - p) * (1 - s) ^ R ≤ (1 - s) * (1 - s) ^ R :=
      mul_le_mul_of_nonneg_right (by linarith) hpow
    rw [pow_succ]
    nlinarith

/-! ### Numerical lemmas -/

lemma one_sub_pow_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (R : ℕ) :
    (1 - s) ^ R ≤ 1 / (1 + R * s) := by
  have hb : 1 + R * s ≤ (1 + s) ^ R := one_add_mul_le_pow (by linarith) R
  have hprod : (1 - s) ^ R * (1 + s) ^ R ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [le_div_iff₀ (by positivity)]
  calc (1 - s) ^ R * (1 + R * s) ≤ (1 - s) ^ R * (1 + s) ^ R :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) R)
    _ ≤ 1 := hprod

lemma weight_flag_sched (hU : Unitaries U) (hhalt : ∑ j, haltProb U j = 1) {e : ℕ → ℕ}
    (he0 : e 0 = 0) (hmono : Monotone e) {n : ℕ} (hen : e n = m) (kf : ℕ → ℕ) :
    weight flagSet ((schedCirc e kf n : Circuit m W).run U) =
      weight (mgSet (e n)) ((schedCirc e kf n : Circuit m W).run U) := by
  set v := (schedCirc e kf n : Circuit m W).run U
  have hproj : proj flagSet v = ((cSeq e kf U n : ℝ) : ℂ) • flagProj (finalState U) := by
    have h1 : proj flagSet v = proj flagSet (proj (mgSet (e n)) v) := by
      rw [proj_inter, Set.inter_eq_left.2 (by rw [hen]; exact flagSet_subset_mgSet m)]
    rw [h1, proj_sched hU he0 hmono n, hen, gVec_m hU hhalt, proj_smul]
    congr 1
    funext i; by_cases h : i.2.1 = 1 <;> simp [proj, flagProj, flagSet, h]
  rw [weight_eq_nsq_proj, hproj, nsq_smul_ofReal, weight_sched hU he0 hmono, hen, qMass_m hU hhalt]
  congr 1
  rw [pSucc, weight_eq_nsq_proj]
  congr 1
  funext i; by_cases h : i.2.1 = 1 <;> simp [proj, flagProj, h]

/-! ### Constants -/

/-- `D = 72 √n (t_m + 2√n τ/√p)`. -/
def Dval (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) (τ : ℝ) : ℝ :=
  72 * √(numBlocks t : ℝ) * ((tMax t : ℝ) + 2 * √(numBlocks t : ℝ) * τ / √(pSucc U))

/-- Per-block search cost bound `SC = 203 √n N D`. -/
def SCval (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) (τ : ℝ) : ℝ :=
  203 * √(numBlocks t : ℝ) * (120 * numBlocks t) * Dval U t τ

/-- Uniform bound on the levels reached by good searches. -/
def L0 (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) (hp : 0 < pSucc U) : ℕ :=
  lstar (lamN (numBlocks t) / 4 * √(pSucc U)) (by
    have h1 : 0 < lamN (numBlocks t) := by
      unfold lamN
      have : (0 : ℝ) < √(numBlocks t : ℝ) := Real.sqrt_pos.2 (by
        have : 1 ≤ numBlocks t := by simp [numBlocks]
        exact_mod_cast this)
      positivity
    exact mul_pos (div_pos h1 (by norm_num)) (Real.sqrt_pos.2 hp))

/-- Fuel for `r` remaining blocks plus the output stage. -/
def fuelF (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) (hp : 0 < pSucc U)
    (r : ℕ) : ℕ :=
  r * (120 * numBlocks t + 3 + L0 U t hp) + (64800 * numBlocks t + 1)

lemma sum_three_pow (L : ℕ) : ∑ ℓ ∈ Finset.range (L + 1), (3 : ℝ) ^ ℓ ≤ 3 / 2 * 3 ^ L := by
  rw [geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1), pow_succ]
  have : (0 : ℝ) ≤ 3 ^ L := by positivity
  linarith [show (3 : ℝ) - 1 = 2 by norm_num, show ((3 : ℝ) ^ L * 3 - 1) / (3 - 1) =
    ((3 : ℝ) ^ L * 3 - 1) / 2 by norm_num]

/-! ### The good event, block by block -/

theorem blocks_good (hU : Unitaries U) (hhalt : ∑ j, haltProb U j = 1) (hp : 0 < pSucc U)
    (ht : Monotone t) {τ : ℝ} (hτ : tAvg U t ≤ τ) (B : ℝ)
    (hB : (numBlocks t : ℝ) * SCval U t τ + (64800 * numBlocks t : ℕ) * Dval U t τ ≤ B) :
    ∀ (r j : ℕ) (kf : ℕ → ℕ) (c : ℕ) (l : Option (State m W)),
      j + r = numBlocks t →
      GoodPrefix (W := W) U (blockEnd t) kf (lamN (numBlocks t)) j →
      (c : ℝ) ≤ j * SCval U t τ →
      (1 - 20 / (120 * numBlocks t : ℝ)) ^ r * (1 - 1 / 51) ≤
        wp U t (fuelF U t hp r) (blocksFrom t r j kf) (postG U B) l c := by
  set n := numBlocks t with hn
  set e := blockEnd t with he
  set lam := lamN n with hlam
  set N := 120 * n with hN
  set D := Dval U t τ with hD
  set SC := SCval U t τ with hSC
  have hn1 : 1 ≤ n := by simp [n, numBlocks]
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsq : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hnr
  have hsqpos : 0 < √(n : ℝ) := by linarith
  have hlampos : 0 < lam := by simp only [lam, lamN]; positivity
  have hlam_le : lam ≤ 1 / 9 := by
    simp only [lam, lamN]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hsq]
  have hinvlam : 1 / lam = 9 * √(n : ℝ) := by simp only [lam, lamN]; field_simp
  have hsp : 0 < √(pSucc U) := Real.sqrt_pos.2 hp
  have htavg0 : 0 ≤ tAvg U t := Real.sqrt_nonneg _
  have hτ0 : 0 ≤ τ := htavg0.trans hτ
  have hD0 : 0 ≤ D := by simp only [D, Dval]; positivity
  have hSC0 : 0 ≤ SC := by simp only [SC, SCval]; positivity
  have he0 : e 0 = 0 := rfl
  have hmono : Monotone e := blockEnd_mono t
  have hen : e n = m := blockEnd_last ht
  have hem : ∀ i, e i ≤ m := blockEnd_le t
  -- cost of good partial schedules
  have hcostD : ∀ j ≤ n, ∀ kf, GoodPrefix (W := W) U e kf lam j →
      ((schedCirc e kf j : Circuit m W).cost t : ℝ) ≤ D := by
    intro j hj kf hg
    refine (sched_cost_le hU hhalt hp ht hj kf hg).trans ?_
    simp only [D, Dval]
    gcongr
  intro r
  induction r with
  | zero =>
    intro j kf c l hj hg hc
    simp only [add_zero] at hj
    subst hj
    simp only [pow_zero, one_mul]
    -- success probability per trial is at least `1/(1296 n)`
    have hn0 : n - 1 + 1 = n := by omega
    have hbg := hg (n - 1) (by omega)
    have hα := alpha_ge_of_blockGood hU hlampos hlam_le hbg
    rw [hn0, ← weight_flag_sched hU hhalt he0 hmono hen kf] at hα
    have hs : (lam / 4) ^ 2 = 1 / (1296 * n) := by
      simp only [lam, lamN]; rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hs] at hα
    have hcost := hcostD n le_rfl kf hg
    have hbudget : (c : ℝ) + ((64800 * n : ℕ) : ℝ) * ((schedCirc e kf n : Circuit m W).cost t : ℝ) ≤ B := by
      have : ((64800 * n : ℕ) : ℝ) * ((schedCirc e kf n : Circuit m W).cost t : ℝ) ≤
          ((64800 * n : ℕ) : ℝ) * D := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
      nlinarith
    have hout := outputTrials_good hU B (schedCirc e kf n) (1 / (1296 * n)) (by positivity) hα
      (isSucc_collapse hU hhalt he0 hmono hen kf) (64800 * n) l c (by exact_mod_cast hbudget)
    have hpow := one_sub_pow_le (1 / (1296 * n)) (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith) (64800 * n)
    have h51 : (1 : ℝ) / (1 + ((64800 * n : ℕ) : ℝ) * (1 / (1296 * n))) = 1 / 51 := by
      push_cast; field_simp; ring
    rw [h51] at hpow
    have hfuel : fuelF U t hp 0 = 64800 * n + 1 := by simp only [fuelF, zero_mul, zero_add, hn]
    have hbody0 : (blocksFrom t 0 n kf : Prog m W Bool) = outputTrials (schedCirc e kf n) (64800 * n) := rfl
    rw [hfuel, hbody0]
    linarith
  | succ r ih =>
    intro j kf c l hj hg hc
    have hjn : j < n := by omega
    set Bj := (blockIn e kf j : Circuit m W)
    set Sj := (mgSet (e (j + 1)) : Set (Idx m W))
    -- positive amplitude
    have hβeq := beta2_eq (k := kf) hU he0 hmono j
    have hq1 : pSucc U ≤ qMass U (e (j + 1)) := qMass_ge_pSucc hU (hem _)
    have hcj : (lam / 4) ^ 2 ≤ cSeq e kf U j ^ 2 := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp only [cSeq, one_pow]
        have : lam / 4 ≤ 1 := by linarith
        nlinarith
      · obtain ⟨l', rfl⟩ : ∃ l', j = l' + 1 := ⟨j - 1, by omega⟩
        have hα := alpha_ge_of_blockGood hU hlampos hlam_le (hg l' (by omega))
        rw [weight_sched hU he0 hmono] at hα
        have hq : qMass U (e (l' + 1)) ≤ 1 := qMass_le_one hU _
        have hc2 : 0 ≤ cSeq e kf U (l' + 1) ^ 2 := sq_nonneg _
        nlinarith
    have hβlow : (lam / 4) ^ 2 * pSucc U ≤ beta2 (W := W) e kf U j := by
      rw [hβeq]; exact mul_le_mul hcj hq1 hp.le (sq_nonneg _)
    have hβpos : 0 < beta2 (W := W) e kf U j := lt_of_lt_of_le (by positivity) hβlow
    have hβ' : 0 < weight Sj (Bj.run U) := hβpos
    set θ := Real.arcsin (√(weight Sj (Bj.run U)))
    have hθ : 0 < θ := Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ')
    have hθ2 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    set L := lstar θ hθ
    -- levels are uniformly bounded
    have hθmin : lam / 4 * √(pSucc U) ≤ θ := by
      have h1 : lam / 4 * √(pSucc U) ≤ √(weight Sj (Bj.run U)) := by
        rw [← Real.sqrt_sq (show 0 ≤ lam / 4 by positivity), ← Real.sqrt_mul (sq_nonneg _)]
        exact Real.sqrt_le_sqrt hβlow
      have h2 : √(weight Sj (Bj.run U)) ≤ θ := by
        have hs1 : √(weight Sj (Bj.run U)) ≤ 1 := Real.sqrt_le_one.2 (weight_run_le_one hU _ _)
        have := Real.sin_le (Real.arcsin_nonneg.2 (Real.sqrt_nonneg (weight Sj (Bj.run U))))
        rwa [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (weight Sj (Bj.run U))]) hs1] at this
      linarith
    have hLle : L ≤ L0 U t hp := by
      apply Nat.find_min'
      have := lstar_spec (lam / 4 * √(pSucc U)) (by positivity)
      calc Real.pi / 6 ≤ 3 ^ L0 U t hp * (lam / 4 * √(pSucc U)) := this
        _ ≤ 3 ^ L0 U t hp * θ := mul_le_mul_of_nonneg_left hθmin (by positivity)
    -- the search succeeds
    set B0 := c + ∑ ℓ ∈ Finset.range (L + 1), N * (3 ^ ℓ * Bj.cost t)
    have hNge : 16 ≤ N := by simp only [N]; omega
    have hsg := search_good (t := t) N hU hNge hβ' B0 l c le_rfl
    -- continuation bound
    set X := (1 - 20 / (120 * n : ℝ)) ^ r * (1 - 1 / 51)
    have hX0 : 0 ≤ X := by
      have : 20 / (120 * n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have := pow_nonneg (show 0 ≤ 1 - 20 / (120 * n : ℝ) by linarith) r
      positivity
    have hcont : ∀ ℓ l' c', (ℓ + 1 = L ∨ ℓ = L) → c' ≤ B0 →
        X ≤ wp U t (fuelF U t hp r) (blocksFrom t r (j + 1)
          (Function.update kf (j + 1) (chooseK ℓ lam))) (postG U B) l' c' := by
      intro ℓ l' c' hℓ hc'
      set kf' := Function.update kf (j + 1) (chooseK ℓ lam)
      have hagree : ∀ i ≤ j, kf i = kf' i := fun i hi => by
        simp only [kf']; rw [Function.update_of_ne (by omega)]
      have hβ'' : beta2 (W := W) e kf' U j = weight Sj (Bj.run U) := by
        rw [← beta2_congr U hagree]; rfl
      have hk' : kf' (j + 1) = chooseK ℓ lam := by simp [kf']
      obtain ⟨hs1, hs2, hs3⟩ := chooseK_spec hθ hθ2 hℓ hlampos
      have hnew : BlockGood (W := W) U e kf' lam j := by
        refine ⟨by rw [hβ'']; exact hβ', ?_, ?_⟩
        · rw [hβ'', hk']; exact hs1
        · rw [hβ'', hk']; exact hs2
      have hg' := goodPrefix_update U hg (chooseK ℓ lam) hnew
      -- search cost ≤ SC
      have hcostA := hcostD (j + 1) (by omega) kf' hg'
      have hA : ((schedCirc e kf' (j + 1) : Circuit m W).cost t : ℝ) =
          (2 * chooseK ℓ lam + 1) * (Bj.cost t : ℝ) := by
        rw [schedCirc_succ, ampCircuit_cost, ← hk', blockIn_congr (fun i hi => (hagree i hi).symm)]
        push_cast; ring
      have hsearch : ((∑ ℓ ∈ Finset.range (L + 1), N * (3 ^ ℓ * Bj.cost t) : ℕ) : ℝ) ≤ SC := by
        have hSCeq : SC = 203 * √(n : ℝ) * (120 * (n : ℝ)) * D := rfl
        have hNcast : (N : ℝ) = 120 * n := by simp [N]
        have h3 := sum_three_pow L
        have hL3 : (3 : ℝ) ^ L ≤ 15 * (2 * chooseK ℓ lam + 1) * (1 / lam) := by
          calc (3 : ℝ) ^ L = 3 ^ L * lam * (1 / lam) := by field_simp
            _ ≤ 15 * (2 * chooseK ℓ lam + 1) * (1 / lam) :=
                mul_le_mul_of_nonneg_right hs3 (by positivity)
        have hsum : ((∑ ℓ ∈ Finset.range (L + 1), N * (3 ^ ℓ * Bj.cost t) : ℕ) : ℝ) =
            (N : ℝ) * (Bj.cost t : ℝ) * ∑ x ∈ Finset.range (L + 1), (3 : ℝ) ^ x := by
          push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        have hK0 : (0 : ℝ) ≤ 2 * chooseK ℓ lam + 1 := by positivity
        have hcB0 : (0 : ℝ) ≤ Bj.cost t := Nat.cast_nonneg _
        have hsq0 : 0 ≤ √(n : ℝ) := hsqpos.le
        have hn0 : (0 : ℝ) ≤ n := by positivity
        rw [hsum, hSCeq, hNcast]
        rw [hinvlam] at hL3
        rw [hA] at hcostA
        generalize (2 * (chooseK ℓ lam : ℝ) + 1) = K at hL3 hcostA hK0
        generalize (Bj.cost t : ℝ) = cB at hcostA hcB0 ⊢
        generalize (∑ x ∈ Finset.range (L + 1), (3 : ℝ) ^ x) = S3 at h3 ⊢
        generalize (3 : ℝ) ^ L = P at h3 hL3
        generalize √(n : ℝ) = sq at hL3 hsq0 ⊢
        calc 120 * (n : ℝ) * cB * S3 ≤ 120 * n * cB * (3 / 2 * P) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ ≤ 120 * n * cB * (3 / 2 * (15 * K * (9 * sq))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 120 * n * (405 / 2) * sq * (K * cB) := by ring
          _ ≤ 120 * n * (405 / 2) * sq * D := mul_le_mul_of_nonneg_left hcostA (by positivity)
          _ ≤ 203 * sq * (120 * n) * D := by
              have hP : 0 ≤ (n : ℝ) * sq * D := by positivity
              linarith
      apply ih (j + 1) kf' c' l' (by omega) hg'
      have hc'r : (c' : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast hc'
      have hB0 : (B0 : ℝ) = c + ((∑ ℓ ∈ Finset.range (L + 1), N * (3 ^ ℓ * Bj.cost t) : ℕ) : ℝ) := by
        rw [show B0 = c + ∑ ℓ ∈ Finset.range (L + 1), N * (3 ^ ℓ * Bj.cost t) from rfl, Nat.cast_add]
      push_cast
      linarith
    -- compose
    have hfuel : fuelF U t hp (r + 1) = (N + 3 + L0 U t hp) + fuelF U t hp r := by
      simp only [fuelF, N]; ring
    have hNcast : (N : ℝ) = 120 * n := by simp [N]
    set f := fun ℓ => (blocksFrom t r (j + 1) (Function.update kf (j + 1) (chooseK ℓ lam)) :
      Prog m W Bool)
    have hbody : (blocksFrom t (r + 1) j kf : Prog m W Bool) = (searchFrom Bj Sj N 0).bind f := rfl
    set ps : Post ℕ m W := fun ℓ _ c' => if (ℓ + 1 = L ∨ ℓ = L) ∧ c' ≤ B0 then 1 else 0
    have hps0 : ∀ a l c, 0 ≤ ps a l c := fun a l c => by simp only [ps]; split_ifs <;> norm_num
    have hsg' : 1 - 20 / (N : ℝ) ≤ wp U t (N + 3 + L0 U t hp) (searchFrom Bj Sj N 0) ps l c :=
      hsg.trans (wp_fuel_le hU (Nat.add_le_add_left hLle _) _ ps hps0 l c)
    rw [hfuel, hbody, pow_succ]
    calc (1 - 20 / (120 * n : ℝ)) ^ r * (1 - 20 / (120 * n : ℝ)) * (1 - 1 / 51)
        = X * (1 - 20 / (N : ℝ)) := by rw [hNcast]; ring
      _ ≤ X * wp U t (N + 3 + L0 U t hp) (searchFrom Bj Sj N 0) ps l c :=
          mul_le_mul_of_nonneg_left hsg' hX0
      _ = wp U t (N + 3 + L0 U t hp) (searchFrom Bj Sj N 0) (fun a l c => X * ps a l c) l c :=
          (wp_smul _ _ _ _ _ _).symm
      _ ≤ wp U t (N + 3 + L0 U t hp) (searchFrom Bj Sj N 0)
            (fun a l' c' => wp U t (fuelF U t hp r) (f a) (postG U B) l' c') l c := by
          apply wp_mono hU
          intro a l' c'
          simp only [ps]
          split_ifs with h
          · rw [mul_one]; exact hcont a l' c' h.1 h.2
          · rw [mul_zero]; exact wp_nonneg hU _ _ _ (postG_nonneg B) _ _
      _ ≤ wp U t ((N + 3 + L0 U t hp) + fuelF U t hp r) ((searchFrom Bj Sj N 0).bind f)
            (postG U B) l c :=
          wp_bind_ge hU _ _ _ _ _ (postG_nonneg B) l c

/-! ### The main theorem -/

lemma sqrt_le_self' {x : ℝ} (hx : 1 ≤ x) : √x ≤ x := by
  have h1 : 1 ≤ √x := Real.one_le_sqrt.2 hx
  have h2 : √x * √x = x := Real.mul_self_sqrt (by linarith)
  nlinarith

theorem statement : Statement := by
  refine ⟨10 ^ 11, 5, by norm_num, ?_⟩
  intro W _ _ _ m t τ ht
  refine ⟨vtaaAlg t, ?_⟩
  intro U U' hhalt hτ hp bound
  have hU : Unitaries U' := fun j => (U j).2
  set n := numBlocks t with hn
  set D := Dval U' t τ
  set SC := SCval U' t τ
  set Btot : ℝ := (n : ℝ) * SC + ((64800 * n : ℕ) : ℝ) * D
  constructor
  · refine ⟨fuelF U' t hp n, ?_⟩
    have hgood := blocks_good hU hhalt hp ht hτ Btot le_rfl n 0 (fun _ => 0) 0 none (by simp only [zero_add, hn])
      (fun l hl => absurd hl (Nat.not_lt_zero l)) (by simp)
    have hn1 : 1 ≤ n := by simp [n, numBlocks]
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    -- numerical lower bound on the success probability
    have hprob : (2 / 3 : ℝ) ≤ (1 - 20 / (120 * n : ℝ)) ^ n * (1 - 1 / 51) := by
      have hx : -2 ≤ -(20 / (120 * n : ℝ)) := by
        have : 20 / (120 * n : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith
      have hb := one_add_mul_le_pow hx n
      have h6 : (n : ℝ) * -(20 / (120 * n : ℝ)) = -(1 / 6) := by field_simp; ring
      rw [h6, ← sub_eq_add_neg] at hb
      rw [← sub_eq_add_neg] at hb
      nlinarith
    -- the cost bound
    have hsp : 0 < √(pSucc U') := Real.sqrt_pos.2 hp
    have htavg0 : 0 ≤ tAvg U' t := Real.sqrt_nonneg _
    have hτ0 : 0 ≤ τ := htavg0.trans hτ
    set T : ℝ := (tMax t : ℝ)
    have hT0 : 0 ≤ T := Nat.cast_nonneg _
    set A : ℝ := T + τ / √(pSucc U')
    have hA0 : 0 ≤ A := by positivity
    have hsqn : √(n : ℝ) ≤ n := sqrt_le_self' hnr
    have hsqn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hnr
    have hDle : D ≤ 144 * (n : ℝ) ^ 2 * A := by
      simp only [D, Dval, A]
      have e1 : 72 * √(n : ℝ) * (T + 2 * √(n : ℝ) * τ / √(pSucc U')) =
          72 * √(n : ℝ) * T + 144 * (√(n : ℝ) * √(n : ℝ)) * (τ / √(pSucc U')) := by ring
      rw [e1, Real.mul_self_sqrt (by linarith)]
      have hq : 0 ≤ τ / √(pSucc U') := by positivity
      have hn2 : √(n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h1 : 72 * √(n : ℝ) * T ≤ 144 * (n : ℝ) ^ 2 * T := by
        nlinarith [mul_le_mul_of_nonneg_right hn2 hT0]
      have h2 : 144 * (n : ℝ) * (τ / √(pSucc U')) ≤ 144 * (n : ℝ) ^ 2 * (τ / √(pSucc U')) := by
        nlinarith [mul_le_mul_of_nonneg_right hn3 hq]
      linarith
    have hD0 : 0 ≤ D := by simp only [D, Dval]; positivity
    have hSCle : SC ≤ 24360 * (n : ℝ) ^ 2 * D := by
      simp only [SC, SCval]
      have : √(n : ℝ) * (120 * n) * D ≤ (n : ℝ) * (120 * n) * D := by gcongr
      nlinarith
    have hBtot : Btot ≤ 12839040 * (n : ℝ) ^ 5 * A := by
      simp only [Btot]
      push_cast
      have h1 : (n : ℝ) * SC ≤ 24360 * (n : ℝ) ^ 3 * D := by
        have := mul_le_mul_of_nonneg_left hSCle (show (0 : ℝ) ≤ n by positivity); nlinarith
      have h2 : 64800 * (n : ℝ) * D ≤ 64800 * (n : ℝ) ^ 3 * D := by
        have : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
        nlinarith
      have h3 : (n : ℝ) ^ 3 * D ≤ 144 * (n : ℝ) ^ 5 * A := by
        have := mul_le_mul_of_nonneg_left hDle (show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity); nlinarith
      nlinarith
    have hlog := numBlocks_le_log t
    have hL0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    have hn5 : (n : ℝ) ^ 5 ≤ 7776 * Real.log (T + 2) ^ 5 := by
      have := pow_le_pow_left₀ (by positivity) hlog 5
      calc (n : ℝ) ^ 5 ≤ (6 * Real.log (T + 2)) ^ 5 := this
        _ = 7776 * Real.log (T + 2) ^ 5 := by ring
    have hBb : Btot ≤ bound := by
      show Btot ≤ 10 ^ 11 * (T + τ / √(pSucc U')) * Real.log (T + 2) ^ 5
      have : 12839040 * (n : ℝ) ^ 5 * A ≤ 12839040 * (7776 * Real.log (T + 2) ^ 5) * A := by gcongr
      nlinarith [pow_nonneg hL0 5]
    calc (2 / 3 : ℝ) ≤ (1 - 20 / (120 * n : ℝ)) ^ n * (1 - 1 / 51) := hprob
      _ ≤ wp U' t (fuelF U' t hp n) (blocksFrom t n 0 (fun _ => 0)) (postG U' Btot) none 0 := hgood
      _ ≤ _ := by
          apply wp_mono hU
          intro flag last cost
          simp only [postG]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd ⟨h1.1, h1.2.1.trans hBb, h1.2.2⟩ h2
          · norm_num
          · exact le_rfl
  · intro fuel
    exact blocksFrom_bad hU hhalt ht n 0 (fun _ => 0) fuel none 0

end

end QCertBench.VTAAPORT
