import QCertBench.VTAAPORT.Profile

/-!
# Calculus for the program semantics `wp`

Monotonicity, linearity and fuel monotonicity of `wp`; sequential
composition (`Prog.bind`); repeated sampling `countFrom` with its exact
second moment and a Chebyshev bound.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

/-- Sequential composition. -/
def Prog.bind {α β : Type} : Prog m W α → (α → Prog m W β) → Prog m W β
  | .ret a, f => f a
  | .measure c S k, f => .measure c S (fun b => (k b).bind f)
  | .iterate body k, f => .iterate body (fun b => (k b).bind f)

variable (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ)

abbrev Post (α : Type) (m : ℕ) (W : Type) := α → Option (State m W) → ℕ → ℝ

lemma wp_zero_fuel {α : Type} (p : Prog m W α) (post : Post α m W) (l : Option (State m W))
    (c : ℕ) : wp U t 0 p post l c = 0 := rfl

lemma wp_ret (n : ℕ) {α : Type} (a : α) (post : Post α m W) (l : Option (State m W)) (c : ℕ) :
    wp U t (n + 1) (.ret a) post l c = post a l c := rfl

lemma wp_measure (n : ℕ) {α : Type} (cc : Circuit m W) (S : Set (Idx m W)) (k : Bool → Prog m W α)
    (post : Post α m W) (l : Option (State m W)) (c : ℕ) :
    wp U t (n + 1) (.measure cc S k) post l c =
      weight S (cc.run U) * wp U t n (k true) post (some (collapse S true (cc.run U))) (c + cc.cost t) +
        (1 - weight S (cc.run U)) *
          wp U t n (k false) post (some (collapse S false (cc.run U))) (c + cc.cost t) := rfl

lemma wp_iterate (n : ℕ) {α β : Type} (body : ℕ → Prog m W (Option β)) (k : β → Prog m W α)
    (post : Post α m W) (l : Option (State m W)) (c : ℕ) :
    wp U t (n + 1) (.iterate body k) post l c =
      wp U t n (body 0) (fun r l' c' => match r with
        | some b => wp U t n (k b) post l' c'
        | none => wp U t n (.iterate (fun i => body (i + 1)) k) post l' c') l c := rfl

variable {U t}

lemma born_nonneg (cc : Circuit m W) (S : Set (Idx m W)) : 0 ≤ weight S (cc.run U) :=
  weight_nonneg _ _

lemma born_le_one (hU : Unitaries U) (cc : Circuit m W) (S : Set (Idx m W)) :
    weight S (cc.run U) ≤ 1 := weight_run_le_one hU S cc

/-- Monotonicity in the post-condition. -/
theorem wp_mono (hU : Unitaries U) : ∀ (n : ℕ) {α : Type} (p : Prog m W α) (post post' : Post α m W),
    (∀ a l c, post a l c ≤ post' a l c) → ∀ l c, wp U t n p post l c ≤ wp U t n p post' l c := by
  intro n
  induction n with
  | zero => intro α p post post' _ l c; exact le_rfl
  | succ n ih =>
    intro α p post post' h l c
    cases p with
    | ret a => exact h a l c
    | measure cc S k =>
      rw [wp_measure, wp_measure]
      have h0 := born_nonneg (U := U) cc S
      have h1 := born_le_one hU cc S
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ _ h _ _) h0)
        (mul_le_mul_of_nonneg_left (ih _ _ _ h _ _) (by linarith))
    | iterate body k =>
      rw [wp_iterate, wp_iterate]
      apply ih
      intro r l' c'
      cases r with
      | none => exact ih _ _ _ h _ _
      | some b => exact ih _ _ _ h _ _

theorem wp_const_zero : ∀ (n : ℕ) {α : Type} (p : Prog m W α) (l : Option (State m W)) (c : ℕ),
    wp U t n p (fun _ _ _ => 0) l c = 0 := by
  intro n
  induction n with
  | zero => intro α p l c; rfl
  | succ n ih =>
    intro α p l c
    cases p with
    | ret a => rfl
    | measure cc S k => rw [wp_measure, ih, ih]; ring
    | iterate body k =>
      rw [wp_iterate]
      have : (fun (r : Option _) (l' : Option (State m W)) (c' : ℕ) => match r with
          | some b => wp U t n (k b) (fun _ _ _ => (0 : ℝ)) l' c'
          | none => wp U t n (.iterate (fun i => body (i + 1)) k) (fun _ _ _ => (0 : ℝ)) l' c') =
          fun _ _ _ => 0 := by
        funext r l' c'; cases r <;> simp only [ih]
      rw [this, ih]

theorem wp_nonneg (hU : Unitaries U) (n : ℕ) {α : Type} (p : Prog m W α) (post : Post α m W)
    (h : ∀ a l c, 0 ≤ post a l c) (l : Option (State m W)) (c : ℕ) : 0 ≤ wp U t n p post l c := by
  have := wp_mono (t := t) hU n p (fun _ _ _ => 0) post h l c
  rwa [wp_const_zero] at this

/-- Scaling of the post-condition. -/
theorem wp_smul : ∀ (n : ℕ) {α : Type} (p : Prog m W α) (r : ℝ) (post : Post α m W)
    (l : Option (State m W)) (c : ℕ),
    wp U t n p (fun a l c => r * post a l c) l c = r * wp U t n p post l c := by
  intro n
  induction n with
  | zero => intro α p r post l c; simp [wp_zero_fuel]
  | succ n ih =>
    intro α p r post l c
    cases p with
    | ret a => rfl
    | measure cc S k => rw [wp_measure, wp_measure, ih, ih]; ring
    | iterate body k =>
      rw [wp_iterate, wp_iterate, ← ih]
      congr 1
      funext r' l' c'
      cases r' <;> simp only [ih]

/-- Additivity in the post-condition. -/
theorem wp_add : ∀ (n : ℕ) {α : Type} (p : Prog m W α) (post post' : Post α m W)
    (l : Option (State m W)) (c : ℕ),
    wp U t n p (fun a l c => post a l c + post' a l c) l c =
      wp U t n p post l c + wp U t n p post' l c := by
  intro n
  induction n with
  | zero => intro α p post post' l c; simp [wp_zero_fuel]
  | succ n ih =>
    intro α p post post' l c
    cases p with
    | ret a => rfl
    | measure cc S k => rw [wp_measure, wp_measure, wp_measure, ih, ih]; ring
    | iterate body k =>
      rw [wp_iterate, wp_iterate, wp_iterate, ← ih]
      congr 1
      funext r' l' c'
      cases r' <;> simp only [ih]

/-- More fuel never hurts (for nonnegative post-conditions). -/
theorem wp_fuel_mono (hU : Unitaries U) : ∀ (n : ℕ) {α : Type} (p : Prog m W α) (post : Post α m W),
    (∀ a l c, 0 ≤ post a l c) → ∀ l c, wp U t n p post l c ≤ wp U t (n + 1) p post l c := by
  intro n
  induction n with
  | zero => intro α p post h l c; exact wp_nonneg hU 1 p post h l c
  | succ n ih =>
    intro α p post h l c
    cases p with
    | ret a => exact le_rfl
    | measure cc S k =>
      rw [wp_measure, wp_measure (n := n + 1)]
      have h0 := born_nonneg (U := U) cc S
      have h1 := born_le_one hU cc S
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ h _ _) h0)
        (mul_le_mul_of_nonneg_left (ih _ _ h _ _) (by linarith))
    | iterate body k =>
      rw [wp_iterate, wp_iterate (n := n + 1)]
      calc _ ≤ wp U t n (body 0) (fun r l' c' => match r with
              | some b => wp U t (n + 1) (k b) post l' c'
              | none => wp U t (n + 1) (.iterate (fun i => body (i + 1)) k) post l' c') l c := by
            apply wp_mono hU
            intro r l' c'
            cases r with
            | none => exact ih _ _ h _ _
            | some b => exact ih _ _ h _ _
        _ ≤ _ := by
            apply ih
            intro r l' c'
            cases r with
            | none => exact wp_nonneg hU _ _ _ h _ _
            | some b => exact wp_nonneg hU _ _ _ h _ _

theorem wp_fuel_le (hU : Unitaries U) {n n' : ℕ} (hn : n ≤ n') {α : Type} (p : Prog m W α)
    (post : Post α m W) (h : ∀ a l c, 0 ≤ post a l c) (l : Option (State m W)) (c : ℕ) :
    wp U t n p post l c ≤ wp U t n' p post l c := by
  induction n', hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n' _ ih => exact ih.trans (wp_fuel_mono hU n' p post h l c)

/-- Sequential composition: running `p` then `f` with split fuel. -/
theorem wp_bind_ge (hU : Unitaries U) : ∀ (n₁ n₂ : ℕ) {α β : Type} (p : Prog m W α)
    (f : α → Prog m W β) (post : Post β m W), (∀ b l c, 0 ≤ post b l c) → ∀ l c,
    wp U t n₁ p (fun a l' c' => wp U t n₂ (f a) post l' c') l c ≤
      wp U t (n₁ + n₂) (p.bind f) post l c := by
  intro n₁
  induction n₁ with
  | zero =>
    intro n₂ α β p f post h l c
    simp only [wp_zero_fuel]; exact wp_nonneg hU _ _ _ h _ _
  | succ n ih =>
    intro n₂ α β p f post h l c
    cases p with
    | ret a =>
      show wp U t n₂ (f a) post l c ≤ wp U t (n + 1 + n₂) (f a) post l c
      exact wp_fuel_le hU (by omega) _ _ h _ _
    | measure cc S k =>
      rw [wp_measure, show n + 1 + n₂ = (n + n₂) + 1 by ring]
      show _ ≤ wp U t ((n + n₂) + 1) (.measure cc S (fun b => (k b).bind f)) post l c
      rw [wp_measure]
      have h0 := born_nonneg (U := U) cc S
      have h1 := born_le_one hU cc S
      exact add_le_add (mul_le_mul_of_nonneg_left (ih n₂ _ _ _ h _ _) h0)
        (mul_le_mul_of_nonneg_left (ih n₂ _ _ _ h _ _) (by linarith))
    | iterate body k =>
      rw [wp_iterate, show n + 1 + n₂ = (n + n₂) + 1 by ring]
      show _ ≤ wp U t ((n + n₂) + 1) (.iterate body (fun b => (k b).bind f)) post l c
      rw [wp_iterate]
      calc _ ≤ wp U t n (body 0) (fun r l' c' => match r with
              | some b => wp U t (n + n₂) ((k b).bind f) post l' c'
              | none => wp U t (n + n₂) (.iterate (fun i => body (i + 1))
                  (fun b => (k b).bind f)) post l' c') l c := by
            apply wp_mono hU
            intro r l' c'
            cases r with
            | none =>
              have := ih n₂ (.iterate (fun i => body (i + 1)) k) f post h l' c'
              exact this
            | some b => exact ih n₂ _ _ _ h _ _
        _ ≤ _ := by
            apply wp_fuel_le hU (by omega)
            intro r l' c'
            cases r with
            | none => exact wp_nonneg hU _ _ _ h _ _
            | some b => exact wp_nonneg hU _ _ _ h _ _

/-- If every continuation has value zero, so does the composition. -/
theorem wp_bind_zero : ∀ (n : ℕ) {α β : Type} (p : Prog m W α) (f : α → Prog m W β)
    (post : Post β m W), (∀ a n' l c, wp U t n' (f a) post l c = 0) →
    ∀ l c, wp U t n (p.bind f) post l c = 0 := by
  intro n
  induction n with
  | zero => intro α β p f post _ l c; rfl
  | succ n ih =>
    intro α β p f post h l c
    cases p with
    | ret a => exact h a _ l c
    | measure cc S k =>
      show wp U t (n + 1) (.measure cc S (fun b => (k b).bind f)) post l c = 0
      rw [wp_measure, ih _ _ _ h, ih _ _ _ h]; ring
    | iterate body k =>
      show wp U t (n + 1) (.iterate body (fun b => (k b).bind f)) post l c = 0
      rw [wp_iterate]
      have : (fun (r : Option _) (l' : Option (State m W)) (c' : ℕ) => match r with
          | some b => wp U t n ((k b).bind f) post l' c'
          | none => wp U t n (.iterate (fun i => body (i + 1)) (fun b => (k b).bind f)) post l' c') =
          fun _ _ _ => 0 := by
        funext r l' c'
        cases r with
        | none => exact ih (.iterate (fun i => body (i + 1)) k) f post h l' c'
        | some b => exact ih _ _ _ h _ _
      rw [this, wp_const_zero]

/-! ### Repeated sampling -/

/-- Measure `S` on `N` fresh runs of `cc`, adding the number of successes to `acc`. -/
def countFrom (cc : Circuit m W) (S : Set (Idx m W)) : ℕ → ℕ → Prog m W ℕ
  | 0, acc => .ret acc
  | N + 1, acc => .measure cc S (fun b => countFrom cc S N (acc + if b then 1 else 0))

/-- Every run of `countFrom` costs at most `N · cost(cc)`: a post that is at least
`X a` whenever the final cost is within budget dominates `X`. -/
theorem wp_countFrom_ge (hU : Unitaries U) (cc : Circuit m W) (S : Set (Idx m W)) (X : ℕ → ℝ) :
    ∀ (N n acc : ℕ) (post : Post ℕ m W) (l : Option (State m W)) (c : ℕ),
      (∀ a l' c', c' ≤ c + N * cc.cost t → X a ≤ post a l' c') →
      wp U t n (countFrom cc S N acc) (fun a _ _ => X a) l c ≤ wp U t n (countFrom cc S N acc) post l c
  | 0, 0, acc, post, l, c, _ => le_rfl
  | 0, n + 1, acc, post, l, c, h => h acc l c (by simp)
  | N + 1, 0, acc, post, l, c, _ => le_rfl
  | N + 1, n + 1, acc, post, l, c, h => by
    simp only [countFrom]
    rw [wp_measure, wp_measure]
    have h0 := born_nonneg (U := U) cc S
    have h1 := born_le_one hU cc S
    have h' : ∀ a l' c', c' ≤ c + cc.cost t + N * cc.cost t → X a ≤ post a l' c' :=
      fun a l' c' hc => h a l' c' (by rw [add_mul, one_mul] at *; omega)
    exact add_le_add (mul_le_mul_of_nonneg_left (wp_countFrom_ge hU cc S X N n _ post _ _ h') h0)
      (mul_le_mul_of_nonneg_left (wp_countFrom_ge hU cc S X N n _ post _ _ h') (by linarith))

/-- Closed form for posts that only see the count (enough fuel). -/
theorem wp_countFrom_eq (hU : Unitaries U) (cc : Circuit m W) (S : Set (Idx m W)) (g : ℕ → ℝ) :
    ∀ (N acc : ℕ) (l : Option (State m W)) (c : ℕ),
      wp U t (N + 1) (countFrom cc S N acc) (fun a _ _ => g a) l c =
        (match N with
          | 0 => g acc
          | N' + 1 => weight S (cc.run U) *
              wp U t (N' + 1) (countFrom cc S N' (acc + 1)) (fun a _ _ => g a) none 0 +
              (1 - weight S (cc.run U)) *
              wp U t (N' + 1) (countFrom cc S N' acc) (fun a _ _ => g a) none 0)
  | 0, acc, l, c => rfl
  | N + 1, acc, l, c => by
    simp only [countFrom]
    rw [wp_measure]
    simp only [ite_true, ite_false, Bool.false_eq_true, add_zero]
    congr 2
    · exact (wp_countFrom_indep hU cc S g N (acc + 1) _ _).trans rfl
    · exact (wp_countFrom_indep hU cc S g N acc _ _).trans rfl
where
  /-- The value does not depend on the starting last-state and cost. -/
  wp_countFrom_indep (hU : Unitaries U) (cc : Circuit m W) (S : Set (Idx m W)) (g : ℕ → ℝ) :
      ∀ (N acc : ℕ) (l : Option (State m W)) (c : ℕ),
        wp U t (N + 1) (countFrom cc S N acc) (fun a _ _ => g a) l c =
          wp U t (N + 1) (countFrom cc S N acc) (fun a _ _ => g a) none 0
    | 0, acc, l, c => rfl
    | N + 1, acc, l, c => by
      simp only [countFrom]
      rw [wp_measure, wp_measure, wp_countFrom_indep hU cc S g N _ _ (c + _),
        wp_countFrom_indep hU cc S g N _ (some _) (0 + _),
        wp_countFrom_indep hU cc S g N _ _ (c + _), wp_countFrom_indep hU cc S g N _ (some _) (0 + _)]

/-- Total mass one. -/
theorem wp_countFrom_one (hU : Unitaries U) (cc : Circuit m W) (S : Set (Idx m W)) :
    ∀ (N acc : ℕ) (l : Option (State m W)) (c : ℕ),
      wp U t (N + 1) (countFrom cc S N acc) (fun _ _ _ => 1) l c = 1
  | 0, acc, l, c => rfl
  | N + 1, acc, l, c => by
    simp only [countFrom]
    rw [wp_measure, wp_countFrom_one hU cc S N, wp_countFrom_one hU cc S N]; ring

/-- Second moment: `E[(acc + K - μ)²] = (acc + Nπ - μ)² + Nπ(1-π)`. -/
theorem wp_countFrom_sq (hU : Unitaries U) (cc : Circuit m W) (S : Set (Idx m W)) (μ : ℝ) :
    ∀ (N acc : ℕ) (l : Option (State m W)) (c : ℕ),
      wp U t (N + 1) (countFrom cc S N acc) (fun a _ _ => ((a : ℝ) - μ) ^ 2) l c =
        ((acc : ℝ) + N * weight S (cc.run U) - μ) ^ 2 +
          N * weight S (cc.run U) * (1 - weight S (cc.run U))
  | 0, acc, l, c => by simp [countFrom, wp_ret]
  | N + 1, acc, l, c => by
    simp only [countFrom]
    rw [wp_measure, wp_countFrom_sq hU cc S μ N, wp_countFrom_sq hU cc S μ N]
    simp only [ite_true, ite_false, Bool.false_eq_true, add_zero]
    push_cast
    ring

/-- Chebyshev's inequality for the success count. -/
theorem wp_countFrom_cheb (hU : Unitaries U) (cc : Circuit m W) (S : Set (Idx m W)) (N : ℕ)
    (d : ℝ) (hd : 0 < d) (l : Option (State m W)) (c : ℕ) :
    wp U t (N + 1) (countFrom cc S N 0)
        (fun a _ _ => if d ≤ |(a : ℝ) - N * weight S (cc.run U)| then 1 else 0) l c ≤
      N * weight S (cc.run U) * (1 - weight S (cc.run U)) / d ^ 2 := by
  set π := weight S (cc.run U)
  have hpt : ∀ (a : ℕ) (l' : Option (State m W)) (c' : ℕ),
      (if d ≤ |(a : ℝ) - N * π| then (1 : ℝ) else 0) ≤ (1 / d ^ 2) * (((a : ℝ) - N * π) ^ 2) := by
    intro a _ _
    split_ifs with h
    · have hx : d ^ 2 ≤ ((a : ℝ) - N * π) ^ 2 := by
        exact (pow_le_pow_left₀ hd.le h 2).trans_eq (sq_abs _)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]; exact hx
    · positivity
  calc _ ≤ wp U t (N + 1) (countFrom cc S N 0) (fun a _ _ => (1 / d ^ 2) * (((a : ℝ) - N * π) ^ 2)) l c :=
        wp_mono hU _ _ _ _ hpt l c
    _ = (1 / d ^ 2) * wp U t (N + 1) (countFrom cc S N 0) (fun a _ _ => ((a : ℝ) - N * π) ^ 2) l c :=
        wp_smul (U := U) (t := t) (N + 1) (countFrom cc S N 0) (1 / d ^ 2)
          (fun a _ _ => ((a : ℝ) - N * π) ^ 2) l c
    _ = N * π * (1 - π) / d ^ 2 := by
        rw [wp_countFrom_sq hU cc S]
        simp only [Nat.cast_zero, zero_add]
        ring

end

end QCertBench.VTAAPORT
