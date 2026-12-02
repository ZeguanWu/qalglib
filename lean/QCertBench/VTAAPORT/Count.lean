import QCertBench.VTAAPORT.Random

/-!
# Counting successes of randomized trials

`countC ℓ fin N acc` runs `N` independent level-`ℓ` trials, then continues with
`fin (acc + successes)`. For post-conditions that ignore the last state and the
cost, its value is the binomial recursion `cVal` with success probability
`pBar ℓ`. This gives exact moments and Chebyshev's bound by pure real
recursion. A separate lower bound tracks cost budgets: one trial costs at most
`(2^(ℓ+1) - 1)·cost(B)`.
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

/-- A post-condition that ignores the accumulated cost. -/
def IgnCost {α : Type} (post : Post α m W) : Prop := ∀ a l c c', post a l c = post a l c'

theorem wp_ignCost : ∀ (n : ℕ) {α : Type} (p : Prog m W α) (post : Post α m W), IgnCost post →
    ∀ l c c', wp U t n p post l c = wp U t n p post l c' := by
  intro n
  induction n with
  | zero => intro α p post _ l c c'; rfl
  | succ n ih =>
    intro α p post h l c c'
    cases p with
    | ret a => exact h a l c c'
    | measure cc S k =>
      rw [wp_measure, wp_measure, ih _ _ h _ (c + _) (c' + _), ih (k false) _ h _ (c + _) (c' + _)]
    | iterate body k =>
      rw [wp_iterate, wp_iterate]
      apply ih
      intro r l1 c1 c2
      cases r with
      | none => exact ih _ _ h _ _ _
      | some b => exact ih _ _ h _ _ _

variable (B : Circuit m W) (S : Set (Idx m W))

lemma wK_nonneg (k : ℕ) : 0 ≤ wK B S U k := weight_nonneg _ _

lemma wK_le_one (hU : Unitaries U) (k : ℕ) : wK B S U k ≤ 1 := weight_run_le_one hU _ _

lemma pBar_nonneg (ℓ : ℕ) : 0 ≤ pBar B S U ℓ := by
  unfold pBar; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => wK_nonneg B S k)

lemma pBar_le_one (hU : Unitaries U) (ℓ : ℕ) : pBar B S U ℓ ≤ 1 := by
  unfold pBar
  have : ∑ k ∈ Finset.range (2 ^ ℓ), wK B S U k ≤ 2 ^ ℓ := by
    calc _ ≤ ∑ k ∈ Finset.range (2 ^ ℓ), (1 : ℝ) := Finset.sum_le_sum fun k _ => wK_le_one B S hU k
      _ = 2 ^ ℓ := by simp
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact this

/-- Averaging identity: `2^{-ℓ} ∑_j (w_j A + (1-w_j) B) = pBar A + (1-pBar) B`. -/
lemma avg_two (ℓ : ℕ) (A C : ℝ) :
    (1 / 2 ^ ℓ : ℝ) * ∑ j ∈ Finset.range (2 ^ ℓ), (wK B S U j * A + (1 - wK B S U j) * C) =
      pBar B S U ℓ * A + (1 - pBar B S U ℓ) * C := by
  unfold pBar
  have h2 : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  have e : ∑ j ∈ Finset.range (2 ^ ℓ), (wK B S U j * A + (1 - wK B S U j) * C) =
      (∑ j ∈ Finset.range (2 ^ ℓ), wK B S U j) * A +
        ((2 : ℝ) ^ ℓ - ∑ j ∈ Finset.range (2 ^ ℓ), wK B S U j) * C := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp
  rw [e]
  field_simp

/-- One trial is Bernoulli(`pBar ℓ`) for posts that ignore the last state and the cost. -/
theorem wp_trialC_bern {α : Type} (cont : Bool → Prog m W α) (post : Post α m W)
    (hl : IgnLast post) (hc : IgnCost post) (ℓ n : ℕ) (l : Option (State m W)) (c : ℕ) :
    wp U t (n + ℓ + 1) (trialC B S cont ℓ 0) post l c =
      pBar B S U ℓ * wp U t n (cont true) post none 0 +
        (1 - pBar B S U ℓ) * wp U t n (cont false) post none 0 := by
  rw [wp_trialC cont post hl ℓ n 0 l c]
  simp only [zero_mul, zero_add]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [wp_ignCost n (cont true) post hc none _ 0, wp_ignCost n (cont false) post hc none _ 0]]
  exact avg_two B S ℓ _ _

/-- `N` trials at level `ℓ`, then `fin (acc + successes)`. -/
def countC {α : Type} (ℓ : ℕ) (fin : ℕ → Prog m W α) : ℕ → ℕ → Prog m W α
  | 0, acc => fin acc
  | N + 1, acc => trialC B S (fun b => countC ℓ fin N (acc + if b then 1 else 0)) ℓ 0

/-- The binomial recursion. -/
def cVal (pb : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, acc => f acc
  | N + 1, acc => pb * cVal pb f N (acc + 1) + (1 - pb) * cVal pb f N acc

theorem wp_countC {α : Type} (ℓ : ℕ) (fin : ℕ → Prog m W α) (post : Post α m W)
    (hl : IgnLast post) (hc : IgnCost post) (n : ℕ) :
    ∀ (N acc : ℕ) (l : Option (State m W)) (c : ℕ),
      wp U t (n + N * (ℓ + 1)) (countC B S ℓ fin N acc) post l c =
        cVal (pBar B S U ℓ) (fun a => wp U t n (fin a) post none 0) N acc
  | 0, acc, l, c => by
    simp only [countC, cVal, zero_mul, add_zero]
    rw [wp_ignLast U t n _ post hl l none, wp_ignCost n _ post hc none c 0]
  | N + 1, acc, l, c => by
    rw [show n + (N + 1) * (ℓ + 1) = (n + N * (ℓ + 1)) + ℓ + 1 by ring, countC,
      wp_trialC_bern B S _ post hl hc ℓ _ l c, wp_countC ℓ fin post hl hc n N, wp_countC ℓ fin post hl hc n N]
    simp only [ite_true, ite_false, Bool.false_eq_true, add_zero, cVal]

lemma cVal_mono {pb : ℝ} (h0 : 0 ≤ pb) (h1 : pb ≤ 1) {f g : ℕ → ℝ} (h : ∀ a, f a ≤ g a) :
    ∀ N acc, cVal pb f N acc ≤ cVal pb g N acc
  | 0, acc => h acc
  | N + 1, acc => by
    simp only [cVal]
    have := cVal_mono h0 h1 h N (acc + 1)
    have := cVal_mono h0 h1 h N acc
    nlinarith

lemma cVal_smul (pb r : ℝ) (f : ℕ → ℝ) : ∀ N acc, cVal pb (fun a => r * f a) N acc = r * cVal pb f N acc
  | 0, acc => rfl
  | N + 1, acc => by simp only [cVal, cVal_smul pb r f N]; ring

lemma cVal_add (pb : ℝ) (f g : ℕ → ℝ) : ∀ N acc,
    cVal pb (fun a => f a + g a) N acc = cVal pb f N acc + cVal pb g N acc
  | 0, acc => rfl
  | N + 1, acc => by simp only [cVal, cVal_add pb f g N]; ring

lemma cVal_const (pb r : ℝ) : ∀ N acc, cVal pb (fun _ => r) N acc = r
  | 0, acc => rfl
  | N + 1, acc => by simp only [cVal, cVal_const pb r N]; ring

lemma cVal_sq (pb μ : ℝ) : ∀ N acc,
    cVal pb (fun a => ((a : ℝ) - μ) ^ 2) N acc = ((acc : ℝ) + N * pb - μ) ^ 2 + N * pb * (1 - pb)
  | 0, acc => by simp [cVal]
  | N + 1, acc => by simp only [cVal, cVal_sq pb μ N]; push_cast; ring

/-- Chebyshev for the success count. -/
theorem cVal_cheb {pb : ℝ} (h0 : 0 ≤ pb) (h1 : pb ≤ 1) (N : ℕ) (d : ℝ) (hd : 0 < d) :
    cVal pb (fun a => if d ≤ |(a : ℝ) - N * pb| then 1 else 0) N 0 ≤ N * pb * (1 - pb) / d ^ 2 := by
  have hpt : ∀ a : ℕ, (if d ≤ |(a : ℝ) - N * pb| then (1 : ℝ) else 0) ≤ (1 / d ^ 2) * (((a : ℝ) - N * pb) ^ 2) := by
    intro a
    split_ifs with h
    · have hx : d ^ 2 ≤ ((a : ℝ) - N * pb) ^ 2 := (pow_le_pow_left₀ hd.le h 2).trans_eq (sq_abs _)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]; exact hx
    · positivity
  calc _ ≤ cVal pb (fun a => (1 / d ^ 2) * (((a : ℝ) - N * pb) ^ 2)) N 0 := cVal_mono h0 h1 hpt N 0
    _ = (1 / d ^ 2) * cVal pb (fun a => ((a : ℝ) - N * pb) ^ 2) N 0 := cVal_smul _ _ _ N 0
    _ = N * pb * (1 - pb) / d ^ 2 := by rw [cVal_sq]; simp; ring

/-! ### Cost budgets -/

lemma ampCircuit_cost_le (ℓ j : ℕ) (hj : j < 2 ^ ℓ) :
    (ampCircuit B S j).cost t ≤ (2 ^ (ℓ + 1) - 1) * B.cost t := by
  rw [ampCircuit_cost]
  apply Nat.mul_le_mul_right
  have : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
  omega

/-- Lower bound with a cost budget: if the post is at least `X (result)` whenever
the final cost stays within `c + N (2^(ℓ+1)-1) cost(B)`, then the count program is
worth at least the binomial value of `X`. -/
theorem wp_countC_ge (hU : Unitaries U) {α : Type} (ℓ : ℕ) (dec : ℕ → α) (post : Post α m W)
    (hl : IgnLast post) (X : α → ℝ) (hX : ∀ a, 0 ≤ X a) :
    ∀ (N acc : ℕ) (l : Option (State m W)) (c : ℕ),
      (∀ a l' c', c' ≤ c + N * ((2 ^ (ℓ + 1) - 1) * B.cost t) → X (dec a) ≤ post (dec a) l' c') →
      cVal (pBar B S U ℓ) (fun a => X (dec a)) N acc ≤
        wp U t (1 + N * (ℓ + 1)) (countC B S ℓ (fun a => .ret (dec a)) N acc) post l c
  | 0, acc, l, c, h => by
    simp only [cVal, countC, zero_mul, add_zero]
    exact h acc l c (by simp)
  | N + 1, acc, l, c, h => by
    rw [show 1 + (N + 1) * (ℓ + 1) = (1 + N * (ℓ + 1)) + ℓ + 1 by ring, countC,
      wp_trialC _ post hl ℓ _ 0 l c]
    simp only [zero_mul, zero_add, ite_true, ite_false, Bool.false_eq_true, add_zero, cVal]
    rw [← avg_two B S ℓ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun j hj => ?_
    have hcj := ampCircuit_cost_le B S (t := t) ℓ j (Finset.mem_range.1 hj)
    have hbud : ∀ a l' c', c' ≤ (c + (ampCircuit B S j).cost t) + N * ((2 ^ (ℓ + 1) - 1) * B.cost t) →
        X (dec a) ≤ post (dec a) l' c' := by
      intro a l' c' hc'
      apply h a l' c'
      have : (N + 1) * ((2 ^ (ℓ + 1) - 1) * B.cost t) = N * ((2 ^ (ℓ + 1) - 1) * B.cost t) +
          (2 ^ (ℓ + 1) - 1) * B.cost t := by ring
      omega
    have h1 := wp_countC_ge hU ℓ dec post hl X hX N (acc + 1) none _ hbud
    have h2 := wp_countC_ge hU ℓ dec post hl X hX N acc none _ hbud
    have hw0 := wK_nonneg B S (U := U) j
    have hw1 := wK_le_one B S hU j
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hw0) (mul_le_mul_of_nonneg_left h2 (by linarith))

end

end QCertBench.VTAAPORT
