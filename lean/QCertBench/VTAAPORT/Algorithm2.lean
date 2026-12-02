import QCertBench.VTAAPORT.Bound2

/-!
# The VTAA algorithm, version 2

Public data: `m, W, t`.  Blocks `e = blockEnd t`, `n = numBlocks t`,
`N = 120 n`, `λ = 1/(30√n)`, `R = 720000 n`.

One *attempt* with budget `b` runs the blocks in order.  Empty blocks are
skipped (`k = 0`).  Each other block runs the capped randomized search
`searchC` with the remaining budget, picks `k` by `chooseK2`, and passes the
unspent worst-case budget on.  The output stage measures the flag on `A'_n` at
most `R` times, and only as often as the budget allows.  An attempt returns
`some ()` on success and `none` otherwise.

The algorithm runs attempts with budgets `2^e t_m`, `e = 0, 1, 2, …`, until
one succeeds, then returns `true`.

This file: definitions, the per-run facts (cost within budget, every flagged
output is `|succ⟩`), and termination of one attempt.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

/-- Target angle scale `λ = 1/(30√n)`. -/
def lam2 (n : ℕ) : ℝ := 1 / (30 * √(n : ℝ))

/-- Number of output trials `R = 720000 n`. -/
def nOut (n : ℕ) : ℕ := 720000 * n

/-- Output trials allowed by the budget `rb` when one trial costs `cc`. -/
def capT (R rb cc : ℕ) : ℕ := if cc = 0 then R else min R (rb / cc)

/-- Output stage: up to `R` runs of `c`, measuring the flag; `some ()` at the first success. -/
def outC (c : Circuit m W) : ℕ → Prog m W (Option Unit)
  | 0 => .ret none
  | R + 1 => .measure c flagSet (fun b => if b then .ret (some ()) else outC c R)

/-- Blocks `j, j+1, …` (`r` remaining) of one attempt, with remaining budget `rb`. -/
def blocks2 (t : Fin m → ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ → Prog m W (Option Unit)
  | 0, _, kf, rb =>
      outC (schedCirc (blockEnd t) kf (numBlocks t))
        (capT (nOut (numBlocks t)) rb ((schedCirc (blockEnd t) kf (numBlocks t) : Circuit m W).cost t))
  | r + 1, j, kf, rb =>
      if blockEnd t j = blockEnd t (j + 1) then
        blocks2 t r (j + 1) (Function.update kf (j + 1) 0) rb
      else
        (searchC (blockIn (blockEnd t) kf j) (mgSet (blockEnd t (j + 1))) (120 * numBlocks t) t rb 0).bind
          (fun res => match res with
            | none => .ret none
            | some ℓ => blocks2 t r (j + 1)
                (Function.update kf (j + 1) (chooseK2 ℓ (lam2 (numBlocks t))))
                (rb - cumC (blockIn (blockEnd t) kf j : Circuit m W) (120 * numBlocks t) t ℓ))

/-- One attempt with budget `2^e t_m`. -/
def attempt (t : Fin m → ℕ) (e : ℕ) : Prog m W (Option Unit) :=
  blocks2 t (numBlocks t) 0 (fun _ => 0) (2 ^ e * tMax t)

/-- Attempts `e0, e0+1, …` until one succeeds; then return `true`. -/
def restart (t : Fin m → ℕ) (e0 : ℕ) : Prog m W Bool :=
  .iterate (fun i => attempt t (e0 + i)) (fun _ => .ret true)

/-- **The VTAA algorithm, version 2** (depends only on the public data). -/
def vtaa2 (t : Fin m → ℕ) : Prog m W Bool := restart t 0

variable {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} {t : Fin m → ℕ}

/-! ### Every run: cost within budget, flagged outputs are `|succ⟩` -/

theorem Sure_outC (C : Circuit m W)
    (hC : 0 < weight flagSet (C.run U) → IsSucc U (some (collapse flagSet true (C.run U)))) :
    ∀ (R : ℕ) (l : Option (State m W)) (c : ℕ),
      Sure U t (outC C R) (fun res l' c' => c' ≤ c + R * C.cost t ∧ (res = some () → IsSucc U l')) l c
  | 0, l, c => Sure_ret ⟨by simp, fun h => absurd h (by simp)⟩
  | R + 1, l, c => by
    apply Sure_measure
    · intro hw
      have hpos : 0 < weight flagSet (C.run U) := lt_of_le_of_ne (weight_nonneg _ _) (Ne.symm hw)
      simp only [ite_true]
      exact Sure_ret ⟨by rw [add_one_mul]; omega, fun _ => hC hpos⟩
    · intro _
      simp only [Bool.false_eq_true, ite_false]
      refine Sure_mono ?_ (Sure_outC C hC R _ (c + C.cost t))
      intro a l' c' h
      exact ⟨by have := h.1; rw [add_one_mul]; omega, h.2⟩

lemma capT_mul_le (R rb cc : ℕ) : capT R rb cc * cc ≤ rb := by
  unfold capT
  split_ifs with h
  · simp [h]
  · exact (Nat.mul_le_mul_right cc (min_le_right _ _)).trans (Nat.div_mul_le_self rb cc)

lemma capT_le (R rb cc : ℕ) : capT R rb cc ≤ R := by
  unfold capT; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem Sure_blocks2 (hU : Unitaries U) (hhalt : ∑ j, haltProb U j = 1) (ht : Monotone t) :
    ∀ (r j : ℕ) (kf : ℕ → ℕ) (rb : ℕ) (l : Option (State m W)) (c : ℕ),
      Sure U t (blocks2 t r j kf rb) (fun res l' c' => c' ≤ c + rb ∧ (res = some () → IsSucc U l')) l c
  | 0, j, kf, rb, l, c => by
    refine Sure_mono (fun a l' c' h => ⟨h.1.trans ?_, h.2⟩)
      (Sure_outC _ (isSucc_collapse hU hhalt rfl (blockEnd_mono t) (blockEnd_last ht) kf) _ l c)
    exact Nat.add_le_add_left (capT_mul_le _ _ _) c
  | r + 1, j, kf, rb, l, c => by
    unfold blocks2
    split_ifs with hempty
    · exact Sure_blocks2 hU hhalt ht r (j + 1) _ rb l c
    · apply Sure_bind hU (Sure_searchC _ _ hU rb l c)
      intro res l' c' hq
      cases res with
      | none => exact Sure_ret ⟨hq, fun h => absurd h (by simp)⟩
      | some ℓ =>
        obtain ⟨hc', hcap⟩ := hq
        refine Sure_mono (fun a l'' c'' h => ⟨?_, h.2⟩) (Sure_blocks2 hU hhalt ht r (j + 1) _ _ l' c')
        have := h.1; omega

theorem Sure_attempt (hU : Unitaries U) (hhalt : ∑ j, haltProb U j = 1) (ht : Monotone t)
    (e : ℕ) (l : Option (State m W)) (c : ℕ) :
    Sure U t (attempt t e) (fun res l' c' => c' ≤ c + 2 ^ e * tMax t ∧ (res = some () → IsSucc U l'))
      l c :=
  Sure_blocks2 hU hhalt ht _ _ _ _ l c

theorem Sure_restart (hU : Unitaries U) (hhalt : ∑ j, haltProb U j = 1) (ht : Monotone t)
    (e0 : ℕ) (l : Option (State m W)) (c : ℕ) :
    Sure U t (restart t e0) (fun flag l' _ => flag = true → IsSucc U l') l c := by
  refine Sure_iterate hU (fun i => attempt t i) (fun _ => .ret true) _ (fun _ _ _ => True) ?_ e0 l c trivial
  intro i l1 c1 _
  refine Sure_mono (fun r l' c' h => ?_) (Sure_attempt hU hhalt ht i l1 c1)
  cases r with
  | none => trivial
  | some u => cases u; exact Sure_ret (fun _ => h.2 rfl)

/-! ### Termination of one attempt -/

lemma wp_ret_of_pos {n : ℕ} (hn : 1 ≤ n) {α : Type} (a : α) (post : Post α m W)
    (l : Option (State m W)) (c : ℕ) : wp U t n (.ret a) post l c = post a l c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

lemma outC_halts (hU : Unitaries U) (C : Circuit m W) :
    ∀ (R : ℕ) (l : Option (State m W)) (c : ℕ), 1 ≤ wp U t (R + 1) (outC C R) (fun _ _ _ => 1) l c
  | 0, l, c => by simp [outC, wp_ret]
  | R + 1, l, c => by
    simp only [outC]
    rw [wp_measure]
    simp only [ite_true, Bool.false_eq_true, ite_false, wp_ret]
    have ih := outC_halts hU C R (some (collapse flagSet false (C.run U))) (c + C.cost t)
    have h0 := born_nonneg (U := U) C flagSet
    have h1 := born_le_one hU C flagSet
    nlinarith

lemma tN_le_schedCirc_cost (t : Fin m → ℕ) (kf : ℕ → ℕ) (j : ℕ) :
    tN t (blockEnd t j) ≤ (schedCirc (blockEnd t) kf j : Circuit m W).cost t := by
  rw [sched_cost, tN_blockEnd_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have : 1 ≤ prodK kf i j := Finset.one_le_prod fun l _ => by omega
  calc blockCost t (blockEnd t) i = blockCost t (blockEnd t) i * 1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ this

/-- A nonempty block after the first one is never free. -/
lemma blockIn_cost_pos {j : ℕ} (hj : 1 ≤ j) (hne : blockEnd t j ≠ blockEnd t (j + 1)) (kf : ℕ → ℕ) :
    1 ≤ (blockIn (blockEnd t) kf j : Circuit m W).cost t := by
  have hmono := blockEnd_mono t
  have hlt : blockEnd t j < blockEnd t (j + 1) := lt_of_le_of_ne (hmono (Nat.le_succ j)) hne
  have h1 : blockEnd t 1 ≤ blockEnd t j := hmono hj
  have hle : blockEnd t (j + 1) ≤ m := blockEnd_le t _
  have hpos : 1 ≤ tN t (blockEnd t (j + 1)) := by
    have hng : ¬ tN t (blockEnd t (j + 1)) ≤ thr 0 :=
      Nat.findGreatest_is_greatest (P := fun J => tN t J ≤ thr 0) (by
        show blockEnd t 1 < blockEnd t (j + 1); omega) hle
    simp only [thr] at hng; omega
  have hcost : tN t (blockEnd t (j + 1)) ≤ (blockIn (blockEnd t) kf j : Circuit m W).cost t := by
    rw [blockIn, Circuit.cost_append, segCircuit_cost]
    have h := tN_add t (blockEnd t j) (blockEnd t (j + 1) - blockEnd t j)
    rw [Nat.add_sub_cancel' (hmono (Nat.le_succ j))] at h
    rw [h]
    exact Nat.add_le_add_right (tN_le_schedCirc_cost t kf j) _
  omega

/-- The first block is free. -/
lemma blockIn_zero_cost (kf : ℕ → ℕ) : (blockIn (blockEnd t) kf 0 : Circuit m W).cost t = 0 := by
  have h : tN t (blockEnd t 1) ≤ 0 := tN_blockEnd_le t 0
  show (schedCirc (blockEnd t) kf 0 ++ segCircuit (blockEnd t 0) (blockEnd t 1 - blockEnd t 0) :
    Circuit m W).cost t = 0
  rw [Circuit.cost_append, segCircuit_cost]
  have e : tN t (blockEnd t 1) = ∑ d ∈ Finset.range (blockEnd t 1 - blockEnd t 0), stageCostN t (blockEnd t 0 + d) := by
    rw [show blockEnd t 0 = 0 from rfl]; simp [tN]
  have h0 : (schedCirc (blockEnd t) kf 0 : Circuit m W).cost t = 0 := rfl
  omega

/-- Fuel for a capped search with budget at most `Rb`. -/
def fuelSC (N Rb : ℕ) : ℕ := (Rb + 1) * (N * (Rb + 1) + 3) + 2

/-- Fuel for `r` remaining blocks (none free) and the output stage. -/
def fuelB (t : Fin m → ℕ) (Rb r : ℕ) : ℕ := r * fuelSC (120 * numBlocks t) Rb + (nOut (numBlocks t) + 1)

/-- Blocks after the first halt surely (they are never free, so the budget caps them). -/
theorem blocks2_halts (hU : Unitaries U) (Rb : ℕ) :
    ∀ (r j : ℕ), 1 ≤ j → ∀ (kf : ℕ → ℕ) (rb : ℕ), rb ≤ Rb → ∀ (l : Option (State m W)) (c : ℕ),
      1 ≤ wp U t (fuelB t Rb r) (blocks2 t r j kf rb) (fun _ _ _ => 1) l c
  | 0, j, hj, kf, rb, hrb, l, c => by
    show 1 ≤ wp U t (0 * _ + (nOut (numBlocks t) + 1)) (outC _ _) _ l c
    rw [zero_mul, zero_add]
    exact (outC_halts hU _ _ l c).trans (wp_fuel_le hU (Nat.add_le_add_right (capT_le _ _ _) 1) _ _
      (fun _ _ _ => zero_le_one) _ _)
  | r + 1, j, hj, kf, rb, hrb, l, c => by
    have hpost : ∀ (a : Option Unit) (l : Option (State m W)) (c : ℕ), (0 : ℝ) ≤ 1 :=
      fun _ _ _ => zero_le_one
    have hf : fuelB t Rb (r + 1) = fuelSC (120 * numBlocks t) Rb + fuelB t Rb r := by
      simp only [fuelB]; ring
    unfold blocks2
    split_ifs with hempty
    · exact (blocks2_halts hU Rb r (j + 1) (by omega) _ rb hrb l c).trans
        (wp_fuel_le hU (by rw [hf]; omega) _ _ hpost _ _)
    · rw [hf]
      refine le_trans ?_ (wp_bind_ge hU _ _ _ _ _ hpost l c)
      have hN : 1 ≤ 120 * numBlocks t := by unfold numBlocks; omega
      have hs := searchC_halts_costly (B := blockIn (blockEnd t) kf j) (S := mgSet (blockEnd t (j + 1)))
        (t := t) hU (blockIn_cost_pos hj hempty kf) hN rb (Rb + 1) 0 (by omega) l c
      refine (hs.trans (wp_fuel_le hU ?_ _ _ (fun _ _ _ => zero_le_one) l c)).trans
        (wp_mono hU _ _ _ _ (fun res l' c' => ?_) l c)
      · simp only [fuelSC]
        have := Nat.mul_le_mul_left (120 * numBlocks t) (show rb + 1 ≤ Rb + 1 by omega)
        have := Nat.mul_le_mul_left (Rb + 1) (show 120 * numBlocks t * (rb + 1) + 3 ≤
          120 * numBlocks t * (Rb + 1) + 3 by omega)
        omega
      · cases res with
        | none =>
          show (1 : ℝ) ≤ wp U t (fuelB t Rb r) (.ret none) (fun _ _ _ => 1) l' c'
          rw [wp_ret_of_pos (by unfold fuelB; omega)]
        | some ℓ =>
          exact blocks2_halts hU Rb r (j + 1) (by omega) _ _ (by omega) l' c'

/-- **One attempt halts with probability one.** -/
theorem attempt_halts (hU : Unitaries U) (hp : 0 < pSucc U) (e : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F, ∀ (l : Option (State m W)) (c : ℕ), 1 - δ ≤ wp U t F (attempt t e) (fun _ _ _ => 1) l c := by
  have hpost : ∀ (a : Option Unit) (l : Option (State m W)) (c : ℕ), (0 : ℝ) ≤ 1 :=
    fun _ _ _ => zero_le_one
  obtain ⟨n', hn'⟩ : ∃ n', numBlocks t = n' + 1 := ⟨numBlocks t - 1, by simp [numBlocks]⟩
  set Rb := 2 ^ e * tMax t
  have hatt : (attempt t e : Prog m W (Option Unit)) = blocks2 t (n' + 1) 0 (fun _ => 0) Rb := by
    rw [attempt, hn']
  by_cases hempty : blockEnd t 0 = blockEnd t (0 + 1)
  · refine ⟨fuelB t Rb n', fun l c => ?_⟩
    rw [hatt]
    unfold blocks2
    rw [ite_eq_left hempty]
    have := blocks2_halts (t := t) hU Rb n' 1 le_rfl (Function.update (fun _ => 0) 1 0) Rb le_rfl l c
    linarith
  · set B0 := (blockIn (blockEnd t) (fun _ => 0) 0 : Circuit m W)
    set S0 := (mgSet (blockEnd t 1) : Set (Idx m W))
    have hβ : 0 < weight S0 (B0.run U) := by
      have h := beta2_eq (k := fun _ => 0) (W := W) hU (show blockEnd t 0 = 0 from rfl) (blockEnd_mono t) 0
      have hq := qMass_ge_pSucc hU (blockEnd_le t 1)
      simp only [cSeq, one_pow, one_mul] at h
      show 0 < beta2 (W := W) (blockEnd t) (fun _ => 0) U 0
      rw [h]; linarith
    have hN : 64 ≤ 120 * numBlocks t := by unfold numBlocks; omega
    obtain ⟨F0, hF0⟩ := searchC_halts_free B0 S0 hU (blockIn_zero_cost _) hβ hN Rb hδ
    refine ⟨F0 + fuelB t Rb n', fun l c => ?_⟩
    rw [hatt]
    unfold blocks2
    rw [ite_eq_right hempty]
    refine le_trans ?_ (wp_bind_ge hU _ _ _ _ _ hpost l c)
    refine (hF0 l c).trans (wp_mono hU _ _ _ _ (fun res l' c' => ?_) l c)
    cases res with
    | none =>
      show (1 : ℝ) ≤ wp U t (fuelB t Rb n') (.ret none) (fun _ _ _ => 1) l' c'
      rw [wp_ret_of_pos (by unfold fuelB; omega)]
    | some ℓ =>
      exact blocks2_halts hU Rb n' 1 le_rfl _ _ (Nat.sub_le _ _) l' c'

end

end QCertBench.VTAAPORT
