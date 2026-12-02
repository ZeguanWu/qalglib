import QCertBench.VTAAPORT.Sure

/-!
# The restart loop

`loopA A e0` runs attempts `A e0, A (e0+1), …` until one returns `some ()`,
then returns `true`.  Suppose that
* every run of `A e` from cost `c` ends with cost at most `c + 2^e T`, and a
  successful run ends in `|succ⟩` (`hS`);
* every attempt halts with probability one (`hT`);
* every attempt `e ≥ E` succeeds with probability at least `4/5` (`hG`).

Then the loop
* succeeds by attempt `E`, with total cost at most `2^(E+1) T` and output
  `|succ⟩`, with probability at least `(1 - δ)^E · 4/5` (any `δ > 0`);
* halts with probability one;
* has expected cost at most `(8/3) 2^E T`.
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

/-- Attempts `A e0, A (e0+1), …` until one succeeds; then return `true`. -/
def loopA (A : ℕ → Prog m W (Option Unit)) (e0 : ℕ) : Prog m W Bool :=
  .iterate (fun i => A (e0 + i)) (fun _ => .ret true)

lemma wp_loopA (A : ℕ → Prog m W (Option Unit)) (n e0 : ℕ) (post : Post Bool m W)
    (l : Option (State m W)) (c : ℕ) :
    wp U t (n + 1) (loopA A e0) post l c =
      wp U t n (A e0) (fun r l' c' => match r with
        | some _ => wp U t n (.ret true) post l' c'
        | none => wp U t n (loopA A (e0 + 1)) post l' c') l c := by
  rw [loopA, wp_iterate]
  congr 1
  funext r l' c'
  cases r with
  | none =>
    show wp U t n (Prog.iterate (fun i => A (e0 + (i + 1))) (fun _ => Prog.ret true)) post l' c' =
      wp U t n (loopA A (e0 + 1)) post l' c'
    congr 1
    unfold loopA; congr 1; funext i; congr 1; omega
  | some _ => rfl

lemma wp_sub (n : ℕ) {α : Type} (p : Prog m W α) (f g : Post α m W) (l : Option (State m W))
    (c : ℕ) : wp U t n p (fun a l c => f a l c - g a l c) l c = wp U t n p f l c - wp U t n p g l c := by
  have h1 := wp_add (U := U) (t := t) n p f (fun a l c => (-1) * g a l c) l c
  rw [wp_smul] at h1
  have e : (fun a l c => f a l c - g a l c) = (fun a l c => f a l c + (-1) * g a l c) := by
    funext a l c; ring
  rw [e, h1]; ring

lemma Sure.wp_not {α : Type} {p : Prog m W α} {P : α → Option (State m W) → ℕ → Prop}
    {l : Option (State m W)} {c : ℕ} (h : Sure U t p P l c) (n : ℕ) :
    wp U t n p (fun a l' c' => if P a l' c' then 0 else 1) l c = 0 :=
  h n _ (fun a l' c' => by split_ifs <;> norm_num) (fun a l' c' hP => ite_eq_left hP)

/-- Success of an attempt. -/
def succP : Post (Option Unit) m W := fun r _ _ => if r = some () then 1 else 0

/-- Failure of an attempt. -/
def failP : Post (Option Unit) m W := fun r _ _ => if r = none then 1 else 0

lemma succP_nonneg : ∀ (r : Option Unit) (l : Option (State m W)) (c : ℕ), 0 ≤ succP r l c := by
  intro r l c; unfold succP; split_ifs <;> norm_num

lemma failP_nonneg : ∀ (r : Option Unit) (l : Option (State m W)) (c : ℕ), 0 ≤ failP r l c := by
  intro r l c; unfold failP; split_ifs <;> norm_num

lemma wp_fail_add_succ (hU : Unitaries U) (n : ℕ) (p : Prog m W (Option Unit))
    (l : Option (State m W)) (c : ℕ) : wp U t n p failP l c + wp U t n p succP l c ≤ 1 := by
  rw [← wp_add]
  apply wp_le_const hU 1 zero_le_one
  intro r _ _
  cases r with
  | none => simp [failP, succP]
  | some u => cases u; simp [failP, succP]

lemma wp_fail_le_one (hU : Unitaries U) (n : ℕ) (p : Prog m W (Option Unit))
    (l : Option (State m W)) (c : ℕ) : wp U t n p failP l c ≤ 1 := by
  have h1 := wp_fail_add_succ (t := t) hU n p l c
  have h2 := wp_nonneg (t := t) hU n p succP succP_nonneg l c
  linarith

/-- Expected cost from a sure cost cap. -/
lemma wp_cost_le_of_sure (hU : Unitaries U) {α : Type} {p : Prog m W α} {l : Option (State m W)}
    {c D : ℕ} (h : Sure U t p (fun _ _ c' => c' ≤ c + D) l c) (n : ℕ) :
    wp U t n p (fun _ _ c' => (c' : ℝ)) l c ≤ c + D := by
  have e : (fun (a : α) (l' : Option (State m W)) (c' : ℕ) => (c' : ℝ)) = fun a l' c' =>
      (if c' ≤ c + D then (c' : ℝ) else 0) + (if c' ≤ c + D then 0 else (c' : ℝ)) := by
    funext a l' c'; split_ifs <;> simp
  rw [e, wp_add]
  have h1 : wp U t n p (fun a l' c' => if c' ≤ c + D then (c' : ℝ) else 0) l c ≤ ((c + D : ℕ) : ℝ) :=
    wp_le_const hU _ (by positivity) n p _ (fun a l' c' => by
      split_ifs with hc
      · exact_mod_cast hc
      · positivity) l c
  have h2 : wp U t n p (fun a l' c' => if c' ≤ c + D then 0 else (c' : ℝ)) l c = 0 :=
    h n _ (fun a l' c' => by split_ifs <;> positivity) (fun a l' c' hc => ite_eq_left hc)
  rw [h2]; push_cast at h1 ⊢; linarith

section Loop

variable (A : ℕ → Prog m W (Option Unit)) (T : ℕ) (E FG : ℕ)

/-- Failure probability of an attempt `e ≥ E` is at most `1/5`. -/
lemma fail_le (hU : Unitaries U)
    (hG : ∀ e, E ≤ e → ∀ n l c, FG ≤ n → 4 / 5 ≤ wp U t n (A e) succP l c)
    {e : ℕ} (he : E ≤ e) (n : ℕ) (l : Option (State m W)) (c : ℕ) :
    wp U t n (A e) failP l c ≤ 1 / 5 := by
  have h1 := wp_fuel_le (t := t) hU (le_max_left n FG) (A e) failP failP_nonneg l c
  have h2 := wp_fail_add_succ (t := t) hU (max n FG) (A e) l c
  have h3 := hG e he (max n FG) l c (le_max_right _ _)
  linarith

/-- Expected-cost potential. -/
def Kc (e0 : ℕ) : ℝ := if E ≤ e0 then 5 / 3 * 2 ^ e0 else (2 ^ E - 2 ^ e0) + 5 / 3 * 2 ^ E

lemma Kc_nonneg (e0 : ℕ) : 0 ≤ Kc E e0 := by
  unfold Kc; split_ifs with h
  · positivity
  · have : (2 : ℝ) ^ e0 ≤ 2 ^ E := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (0 : ℝ) ≤ 2 ^ E := by positivity
    linarith

lemma Kc_zero_le : Kc E 0 ≤ 8 / 3 * 2 ^ E := by
  unfold Kc; split_ifs with h
  · have : E = 0 := by omega
    subst this; norm_num
  · simp only [pow_zero]
    linarith

theorem loop_cost (hU : Unitaries U)
    (hS : ∀ e l c, Sure U t (A e) (fun r l' c' => c' ≤ c + 2 ^ e * T ∧ (r = some () → IsSucc U l')) l c)
    (hG : ∀ e, E ≤ e → ∀ n l c, FG ≤ n → 4 / 5 ≤ wp U t n (A e) succP l c) :
    ∀ n e0 l c, wp U t n (loopA A e0) (fun _ _ c' => (c' : ℝ)) l c ≤ c + Kc E e0 * T := by
  intro n
  induction n with
  | zero =>
    intro e0 l c
    simp only [wp_zero_fuel]
    have := Kc_nonneg E e0
    positivity
  | succ n ih =>
    intro e0 l c
    rw [wp_loopA]
    have hK' : 0 ≤ Kc E (e0 + 1) * T := mul_nonneg (Kc_nonneg _ _) (Nat.cast_nonneg _)
    refine (wp_mono hU n _ _ (fun r l' c' => (c' : ℝ) + Kc E (e0 + 1) * T * failP r l' c') ?_ l c).trans ?_
    · intro r l' c'
      cases r with
      | some u =>
        simp only [failP, reduceCtorEq, ite_false, mul_zero, add_zero]
        cases n with
        | zero => simp only [wp_zero_fuel]; positivity
        | succ n => rw [wp_ret]
      | none =>
        simp only [failP, ite_true, mul_one]
        exact ih (e0 + 1) l' c'
    · rw [wp_add, wp_smul]
      have hc := wp_cost_le_of_sure hU (Sure_mono (fun r l' c' h => h.1) (hS e0 l c)) n
      push_cast at hc
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      by_cases hE : E ≤ e0
      · have hf := fail_le A E FG hU hG hE n l c
        have hKe : Kc E e0 = 5 / 3 * 2 ^ e0 := by simp [Kc, hE]
        have hKe1 : Kc E (e0 + 1) = 5 / 3 * 2 ^ (e0 + 1) := by simp [Kc, show E ≤ e0 + 1 by omega]
        rw [hKe]
        rw [hKe1] at hK' ⊢
        have := mul_le_mul_of_nonneg_left hf hK'
        rw [pow_succ] at this ⊢
        nlinarith
      · have hf := wp_fail_le_one (t := t) hU n (A e0) l c
        have hKe : Kc E e0 = (2 ^ E - 2 ^ e0) + 5 / 3 * 2 ^ E := by simp [Kc, hE]
        have hKe1 : Kc E (e0 + 1) ≤ (2 ^ E - 2 ^ (e0 + 1)) + 5 / 3 * 2 ^ E := by
          unfold Kc
          split_ifs with h1
          · have : E = e0 + 1 := by omega
            subst this; linarith
          · exact le_rfl
        have := mul_le_mul_of_nonneg_left hf hK'
        have h2 : Kc E (e0 + 1) * T ≤ ((2 ^ E - 2 ^ (e0 + 1)) + 5 / 3 * 2 ^ E) * T :=
          mul_le_mul_of_nonneg_right hKe1 hT0
        rw [hKe]
        rw [pow_succ] at h2
        nlinarith

theorem loop_joint (hU : Unitaries U)
    (hS : ∀ e l c, Sure U t (A e) (fun r l' c' => c' ≤ c + 2 ^ e * T ∧ (r = some () → IsSucc U l')) l c)
    (hT : ∀ e δ, 0 < δ → ∃ F, ∀ l c, 1 - δ ≤ wp U t F (A e) (fun _ _ _ => 1) l c)
    (hG : ∀ e, E ≤ e → ∀ n l c, FG ≤ n → 4 / 5 ≤ wp U t n (A e) succP l c)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ d e0, e0 + d = E → ∃ n, ∀ (l : Option (State m W)) (c : ℕ), (c : ℝ) ≤ (2 ^ e0 - 1) * T →
      (1 - δ) ^ d * (4 / 5) ≤ wp U t n (loopA A e0)
        (fun flag l' c' => if flag = true ∧ (c' : ℝ) ≤ 2 ^ (E + 1) * T ∧ IsSucc U l' then 1 else 0) l c := by
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  set G : Post Bool m W := fun flag l' c' =>
    if flag = true ∧ (c' : ℝ) ≤ 2 ^ (E + 1) * T ∧ IsSucc U l' then 1 else 0 with hG'
  have hG0 : ∀ a l c, 0 ≤ G a l c := fun a l c => by simp only [G]; split_ifs <;> norm_num
  -- cost arithmetic
  have hcost : ∀ e0 (c c' : ℕ), e0 ≤ E → (c : ℝ) ≤ (2 ^ e0 - 1) * T → c' ≤ c + 2 ^ e0 * T →
      (c' : ℝ) ≤ (2 ^ (e0 + 1) - 1) * T ∧ (c' : ℝ) ≤ 2 ^ (E + 1) * T := by
    intro e0 c c' he hc hc'
    have h1 : (c' : ℝ) ≤ c + 2 ^ e0 * T := by exact_mod_cast hc'
    have h2 : (c' : ℝ) ≤ (2 ^ (e0 + 1) - 1) * T := by rw [pow_succ]; nlinarith
    refine ⟨h2, h2.trans ?_⟩
    have : (2 : ℝ) ^ (e0 + 1) ≤ 2 ^ (E + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  intro d
  induction d with
  | zero =>
    intro e0 he0
    simp only [add_zero] at he0
    subst he0
    refine ⟨FG + 1 + 1, fun l c hc => ?_⟩
    rw [wp_loopA, pow_zero, one_mul]
    set notP : Post (Option Unit) m W := fun r l' c' =>
      if (c' ≤ c + 2 ^ e0 * T ∧ (r = some () → IsSucc U l')) then 0 else 1 with hnotP
    have hnotP0 : ∀ a l' c', 0 ≤ notP a l' c' := fun a l' c' => by
      simp only [notP]; split_ifs <;> norm_num
    refine le_trans ?_ (wp_mono hU _ _ (fun r l' c' => succP r l' c' - notP r l' c') _ ?_ l c)
    · rw [wp_sub, show wp U t (FG + 1) (A e0) notP l c = 0 from (hS e0 l c) (FG + 1) notP hnotP0 (fun a l' c' hP => ite_eq_left hP)]
      have := hG e0 le_rfl (FG + 1) l c (by omega)
      linarith
    · intro r l' c'
      cases r with
      | none =>
        simp only [succP, reduceCtorEq, ite_false, zero_sub]
        have h1 : 0 ≤ notP none l' c' := by simp only [notP]; split_ifs <;> norm_num
        have h2 := wp_nonneg (t := t) hU (FG + 1) (loopA A (e0 + 1)) G hG0 l' c'
        show -notP none l' c' ≤ wp U t (FG + 1) (loopA A (e0 + 1)) G l' c'
        linarith
      | some u =>
        cases u
        simp only [succP, ite_true]
        show 1 - notP (some ()) l' c' ≤ wp U t (FG + 1) (.ret true) G l' c'
        rw [wp_ret]
        by_cases hP : c' ≤ c + 2 ^ e0 * T ∧ (some () = some () → IsSucc U l')
        · have hz : notP (some ()) l' c' = 0 := ite_eq_left hP
          have hG1 : G true l' c' = 1 := ite_eq_left ⟨rfl, (hcost e0 c c' le_rfl hc hP.1).2, hP.2 rfl⟩
          rw [hz, sub_zero, hG1]
        · have hz : notP (some ()) l' c' = 1 := ite_eq_right hP
          rw [hz, sub_self]; exact hG0 _ _ _
  | succ d ih =>
    intro e0 he0
    obtain ⟨n1, hn1⟩ := ih (e0 + 1) (by omega)
    obtain ⟨F, hF⟩ := hT e0 δ hδ0
    set V := (1 - δ) ^ d * (4 / 5) with hV
    have hV0 : 0 ≤ V := by have := pow_nonneg (show (0 : ℝ) ≤ 1 - δ by linarith) d; positivity
    have hV1 : V ≤ 1 := by
      have := pow_le_one₀ (show (0 : ℝ) ≤ 1 - δ by linarith) (show 1 - δ ≤ 1 by linarith) (n := d)
      simp only [V]; nlinarith
    refine ⟨n1 + F + 1 + 1, fun l c hc => ?_⟩
    rw [wp_loopA]
    set notP : Post (Option Unit) m W := fun r l' c' =>
      if (c' ≤ c + 2 ^ e0 * T ∧ (r = some () → IsSucc U l')) then 0 else 1 with hnotP
    have hnotP0 : ∀ a l' c', 0 ≤ notP a l' c' := fun a l' c' => by
      simp only [notP]; split_ifs <;> norm_num
    refine le_trans ?_ (wp_mono hU _ _ (fun r l' c' => V * (1 - notP r l' c')) _ ?_ l c)
    · rw [wp_smul, wp_sub, show wp U t (n1 + F + 1) (A e0) notP l c = 0 from (hS e0 l c) _ notP hnotP0 (fun a l' c' hP => ite_eq_left hP), sub_zero]
      have h1 := (hF l c).trans (wp_fuel_le hU (show F ≤ n1 + F + 1 by omega) (A e0) _
        (fun _ _ _ => zero_le_one) l c)
      rw [pow_succ]
      nlinarith
    · intro r l' c'
      by_cases hP : c' ≤ c + 2 ^ e0 * T ∧ (r = some () → IsSucc U l')
      · have hz : notP r l' c' = 0 := ite_eq_left hP
        rw [hz, sub_zero, mul_one]
        obtain ⟨hc1, hc2⟩ := hcost e0 c c' (by omega) hc hP.1
        cases r with
        | none =>
          show V ≤ wp U t (n1 + F + 1) (loopA A (e0 + 1)) G l' c'
          exact (hn1 l' c' hc1).trans (wp_fuel_le hU (show n1 ≤ n1 + F + 1 by omega) _ _ hG0 l' c')
        | some u =>
          cases u
          show V ≤ wp U t (n1 + F + 1) (.ret true) G l' c'
          rw [wp_ret]
          have hG1 : G true l' c' = 1 := ite_eq_left ⟨rfl, hc2, hP.2 rfl⟩
          rw [hG1]; exact hV1
      · have hz : notP r l' c' = 1 := ite_eq_right hP
        rw [hz, sub_self, mul_zero]
        cases r with
        | none => exact wp_nonneg hU _ _ _ hG0 _ _
        | some u => exact wp_nonneg hU _ _ _ hG0 _ _

theorem loop_term (hU : Unitaries U)
    (hT : ∀ e δ, 0 < δ → ∃ F, ∀ l c, 1 - δ ≤ wp U t F (A e) (fun _ _ _ => 1) l c)
    (hG : ∀ e, E ≤ e → ∀ n l c, FG ≤ n → 4 / 5 ≤ wp U t n (A e) succP l c)
    {η : ℝ} (hη : 0 < η) :
    ∀ K e0, E ≤ e0 → ∃ n, ∀ l c,
      1 - (5 / 4 * η + (1 / 5) ^ K) ≤ wp U t n (loopA A e0) (fun _ _ _ => 1) l c := by
  have hone : ∀ (a : Bool) (l : Option (State m W)) (c : ℕ), (0 : ℝ) ≤ 1 := fun _ _ _ => zero_le_one
  intro K
  induction K with
  | zero =>
    intro e0 _
    refine ⟨0, fun l c => ?_⟩
    simp only [wp_zero_fuel, pow_zero]
    linarith
  | succ K ih =>
    intro e0 he0
    obtain ⟨n1, hn1⟩ := ih (e0 + 1) (by omega)
    obtain ⟨F, hF⟩ := hT e0 η hη
    set γ := 5 / 4 * η + (1 / 5 : ℝ) ^ K with hγ
    have hγ0 : 0 ≤ γ := by positivity
    refine ⟨n1 + F + 1 + 1, fun l c => ?_⟩
    rw [wp_loopA]
    refine le_trans ?_ (wp_mono hU _ _ (fun r l' c' => 1 - γ * failP r l' c') _ ?_ l c)
    · rw [wp_sub, wp_smul]
      have h1 := (hF l c).trans (wp_fuel_le hU (show F ≤ n1 + F + 1 by omega) (A e0) _
        (fun _ _ _ => zero_le_one) l c)
      have h2 := fail_le A E FG hU hG he0 (n1 + F + 1) l c
      have h3 := mul_le_mul_of_nonneg_left h2 hγ0
      rw [pow_succ]
      nlinarith
    · intro r l' c'
      cases r with
      | none =>
        simp only [failP, ite_true, mul_one]
        exact (hn1 l' c').trans (wp_fuel_le hU (show n1 ≤ n1 + F + 1 by omega) _ _ hone l' c')
      | some u =>
        simp only [failP, reduceCtorEq, ite_false, mul_zero, sub_zero]
        show (1 : ℝ) ≤ wp U t (n1 + F + 1) (.ret true) (fun _ _ _ => 1) l' c'
        rw [wp_ret]

theorem loop_term2 (hU : Unitaries U)
    (hT : ∀ e δ, 0 < δ → ∃ F, ∀ l c, 1 - δ ≤ wp U t F (A e) (fun _ _ _ => 1) l c)
    (hG : ∀ e, E ≤ e → ∀ n l c, FG ≤ n → 4 / 5 ≤ wp U t n (A e) succP l c)
    {η : ℝ} (hη : 0 < η) (K : ℕ) :
    ∀ d e0, e0 + d = E → ∃ n, ∀ l c,
      1 - (d * η + 5 / 4 * η + (1 / 5) ^ K) ≤ wp U t n (loopA A e0) (fun _ _ _ => 1) l c := by
  have hone : ∀ (a : Bool) (l : Option (State m W)) (c : ℕ), (0 : ℝ) ≤ 1 := fun _ _ _ => zero_le_one
  intro d
  induction d with
  | zero =>
    intro e0 he0
    obtain ⟨n, hn⟩ := loop_term A E FG hU hT hG hη K e0 (by omega)
    exact ⟨n, fun l c => by simpa using hn l c⟩
  | succ d ih =>
    intro e0 he0
    obtain ⟨n1, hn1⟩ := ih (e0 + 1) (by omega)
    obtain ⟨F, hF⟩ := hT e0 η hη
    set γ := (d : ℝ) * η + 5 / 4 * η + (1 / 5 : ℝ) ^ K with hγ
    have hγ0 : 0 ≤ γ := by positivity
    refine ⟨n1 + F + 1 + 1, fun l c => ?_⟩
    rw [wp_loopA]
    refine le_trans ?_ (wp_mono hU _ _ (fun r l' c' => 1 - γ * failP r l' c') _ ?_ l c)
    · rw [wp_sub, wp_smul]
      have h1 := (hF l c).trans (wp_fuel_le hU (show F ≤ n1 + F + 1 by omega) (A e0) _
        (fun _ _ _ => zero_le_one) l c)
      have h2 := wp_fail_le_one (t := t) hU (n1 + F + 1) (A e0) l c
      have h3 := mul_le_mul_of_nonneg_left h2 hγ0
      push_cast
      nlinarith
    · intro r l' c'
      cases r with
      | none =>
        simp only [failP, ite_true, mul_one]
        exact (hn1 l' c').trans (wp_fuel_le hU (show n1 ≤ n1 + F + 1 by omega) _ _ hone l' c')
      | some u =>
        simp only [failP, reduceCtorEq, ite_false, mul_zero, sub_zero]
        show (1 : ℝ) ≤ wp U t (n1 + F + 1) (.ret true) (fun _ _ _ => 1) l' c'
        rw [wp_ret]

end Loop

end

end QCertBench.VTAAPORT
