import QCertBench.VTAAPORT.Search3

/-!
# Properties of every run; termination of the capped search

`Sure U t p P l c`: every run of `p` started from last state `l` and cost `c`
ends in a configuration satisfying `P`.  Formally: every nonnegative
post-condition that vanishes on `P` has value `0`.  This gives the cost caps and
the correctness of every flagged output.

The second half shows that capped searches halt: surely when `cost(B) ≥ 1`
(the budget runs out), and with probability one when the search is free and
`β > 0` (from some level on, every level accepts with probability `≥ 3/4`).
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

/-! ### Upper bounds on `wp` -/

/-- Sequential composition, upper bound (same fuel). -/
theorem wp_bind_le (hU : Unitaries U) : ∀ (n : ℕ) {α β : Type} (p : Prog m W α)
    (f : α → Prog m W β) (post : Post β m W), (∀ b l c, 0 ≤ post b l c) → ∀ l c,
    wp U t n (p.bind f) post l c ≤ wp U t n p (fun a l' c' => wp U t n (f a) post l' c') l c := by
  intro n
  induction n with
  | zero => intro α β p f post h l c; exact le_rfl
  | succ n ih =>
    intro α β p f post h l c
    have hlift : ∀ (q : Prog m W α) (l' : Option (State m W)) (c' : ℕ),
        wp U t n (q.bind f) post l' c' ≤
          wp U t n q (fun a l'' c'' => wp U t (n + 1) (f a) post l'' c'') l' c' := fun q l' c' =>
      (ih q f post h l' c').trans
        (wp_mono hU n _ _ _ (fun a l'' c'' => wp_fuel_mono hU n _ _ h l'' c'') l' c')
    cases p with
    | ret a => exact le_rfl
    | measure cc S k =>
      show wp U t (n + 1) (.measure cc S (fun b => (k b).bind f)) post l c ≤ _
      rw [wp_measure, wp_measure]
      have h0 := born_nonneg (U := U) cc S
      have h1 := born_le_one hU cc S
      exact add_le_add (mul_le_mul_of_nonneg_left (hlift _ _ _) h0)
        (mul_le_mul_of_nonneg_left (hlift _ _ _) (by linarith))
    | iterate body k =>
      show wp U t (n + 1) (.iterate body (fun b => (k b).bind f)) post l c ≤ _
      rw [wp_iterate, wp_iterate]
      apply wp_mono hU
      intro r l' c'
      cases r with
      | none => exact hlift (.iterate (fun i => body (i + 1)) k) l' c'
      | some b => exact hlift (k b) l' c'

/-- A post-condition bounded by `M ≥ 0` has value at most `M`. -/
theorem wp_le_const (hU : Unitaries U) (M : ℝ) (hM : 0 ≤ M) : ∀ (n : ℕ) {α : Type}
    (p : Prog m W α) (post : Post α m W), (∀ a l c, post a l c ≤ M) → ∀ l c,
    wp U t n p post l c ≤ M := by
  intro n
  induction n with
  | zero => intro α p post _ l c; exact hM
  | succ n ih =>
    intro α p post h l c
    cases p with
    | ret a => exact h a l c
    | measure cc S k =>
      rw [wp_measure]
      have h0 := born_nonneg (U := U) cc S
      have h1 := born_le_one hU cc S
      have e1 := ih (k true) post h (some (collapse S true (cc.run U))) (c + cc.cost t)
      have e2 := ih (k false) post h (some (collapse S false (cc.run U))) (c + cc.cost t)
      nlinarith
    | iterate body k =>
      rw [wp_iterate]
      apply ih
      intro r l' c'
      cases r with
      | none => exact ih _ _ h _ _
      | some b => exact ih _ _ h _ _

lemma wp_one_le (hU : Unitaries U) (n : ℕ) {α : Type} (p : Prog m W α) (l : Option (State m W))
    (c : ℕ) : wp U t n p (fun _ _ _ => 1) l c ≤ 1 :=
  wp_le_const hU 1 zero_le_one n p _ (fun _ _ _ => le_rfl) l c

/-! ### Properties of every run -/

variable (U t) in
/-- Every run of `p` from `(l, c)` ends in a configuration `(a, l', c')` with `P a l' c'`. -/
def Sure {α : Type} (p : Prog m W α) (P : α → Option (State m W) → ℕ → Prop)
    (l : Option (State m W)) (c : ℕ) : Prop :=
  ∀ (n : ℕ) (post : Post α m W), (∀ a l' c', 0 ≤ post a l' c') →
    (∀ a l' c', P a l' c' → post a l' c' = 0) → wp U t n p post l c = 0

lemma Sure_ret {α : Type} {a : α} {P : α → Option (State m W) → ℕ → Prop}
    {l : Option (State m W)} {c : ℕ} (h : P a l c) : Sure U t (.ret a) P l c := by
  intro n post _ hz
  cases n with
  | zero => rfl
  | succ n => exact hz a l c h

lemma Sure_mono {α : Type} {p : Prog m W α} {P Q : α → Option (State m W) → ℕ → Prop}
    {l : Option (State m W)} {c : ℕ} (hPQ : ∀ a l' c', P a l' c' → Q a l' c')
    (h : Sure U t p P l c) : Sure U t p Q l c :=
  fun n post h0 hz => h n post h0 (fun a l' c' hp => hz a l' c' (hPQ a l' c' hp))

lemma Sure_measure {α : Type} {cc : Circuit m W} {S : Set (Idx m W)} {k : Bool → Prog m W α}
    {P : α → Option (State m W) → ℕ → Prop} {l : Option (State m W)} {c : ℕ}
    (h1 : weight S (cc.run U) ≠ 0 →
      Sure U t (k true) P (some (collapse S true (cc.run U))) (c + cc.cost t))
    (h2 : weight S (cc.run U) ≠ 1 →
      Sure U t (k false) P (some (collapse S false (cc.run U))) (c + cc.cost t)) :
    Sure U t (.measure cc S k) P l c := by
  intro n post h0 hz
  cases n with
  | zero => rfl
  | succ n =>
    rw [wp_measure]
    have e1 : weight S (cc.run U) *
        wp U t n (k true) post (some (collapse S true (cc.run U))) (c + cc.cost t) = 0 := by
      by_cases hw : weight S (cc.run U) = 0
      · rw [hw, zero_mul]
      · rw [h1 hw n post h0 hz, mul_zero]
    have e2 : (1 - weight S (cc.run U)) *
        wp U t n (k false) post (some (collapse S false (cc.run U))) (c + cc.cost t) = 0 := by
      by_cases hw : weight S (cc.run U) = 1
      · rw [hw, sub_self, zero_mul]
      · rw [h2 hw n post h0 hz, mul_zero]
    rw [e1, e2, add_zero]

theorem Sure_bind (hU : Unitaries U) {α β : Type} {p : Prog m W α} {f : α → Prog m W β}
    {Q : α → Option (State m W) → ℕ → Prop} {P : β → Option (State m W) → ℕ → Prop}
    {l : Option (State m W)} {c : ℕ} (hp : Sure U t p Q l c)
    (hf : ∀ a l' c', Q a l' c' → Sure U t (f a) P l' c') : Sure U t (p.bind f) P l c := by
  intro n post h0 hz
  apply le_antisymm _ (wp_nonneg hU _ _ _ h0 _ _)
  refine (wp_bind_le hU n p f post h0 l c).trans (le_of_eq ?_)
  exact hp n _ (fun a l' c' => wp_nonneg hU _ _ _ h0 _ _)
    (fun a l' c' hq => hf a l' c' hq n post h0 hz)

/-- Loops: an invariant `I i` before iteration `i`. -/
theorem Sure_iterate (hU : Unitaries U) {α β : Type} (body : ℕ → Prog m W (Option β))
    (k : β → Prog m W α) (P : α → Option (State m W) → ℕ → Prop)
    (I : ℕ → Option (State m W) → ℕ → Prop)
    (hb : ∀ i l c, I i l c → Sure U t (body i) (fun r l' c' => match r with
      | some b => Sure U t (k b) P l' c'
      | none => I (i + 1) l' c') l c) :
    ∀ i l c, I i l c → Sure U t (.iterate (fun j => body (i + j)) k) P l c := by
  intro i l c hI n
  revert i l c
  induction n with
  | zero => intro i l c _ post _ _; rfl
  | succ n ih =>
    intro i l c hI post h0 hz
    rw [wp_iterate]
    refine hb i l c hI n _ ?_ ?_
    · intro r l' c'
      cases r with
      | none => exact wp_nonneg hU _ _ _ h0 _ _
      | some b => exact wp_nonneg hU _ _ _ h0 _ _
    · intro r l' c' h
      cases r with
      | none =>
        have e : (Prog.iterate (fun j => (fun j => body (i + j)) (j + 1)) k : Prog m W α) =
            .iterate (fun j => body (i + 1 + j)) k := by
          congr 1; funext j; show body (i + (j + 1)) = body (i + 1 + j); congr 1; omega
        show wp U t n (Prog.iterate (fun j => (fun j => body (i + j)) (j + 1)) k) post l' c' = 0
        rw [e]; exact ih (i + 1) l' c' h post h0 hz
      | some b => exact h n post h0 hz

/-! ### Cost caps for trials, counts and searches -/

/-- Worst-case cost of the levels before `ℓ`. -/
def preC (B : Circuit m W) (N : ℕ) (t : Fin m → ℕ) (ℓ : ℕ) : ℕ :=
  ∑ i ∈ Finset.range ℓ, lvlCost B N t i

section Caps

variable (B : Circuit m W) (S : Set (Idx m W))

theorem Sure_trialC {α : Type} (cont : Bool → Prog m W α) (P : α → Option (State m W) → ℕ → Prop) :
    ∀ (ℓ k : ℕ) (l : Option (State m W)) (c : ℕ),
      (∀ b l' c', c' ≤ c + (2 * (k + 1) * 2 ^ ℓ - 1) * B.cost t → Sure U t (cont b) P l' c') →
      Sure U t (trialC B S cont ℓ k) P l c
  | 0, k, l, c, h => by
    have hc : c + (ampCircuit B S k).cost t ≤ c + (2 * (k + 1) * 2 ^ 0 - 1) * B.cost t := by
      rw [ampCircuit_cost]; apply Nat.add_le_add_left; apply Nat.mul_le_mul_right; omega
    exact Sure_measure (fun _ => h _ _ _ hc) (fun _ => h _ _ _ hc)
  | ℓ + 1, k, l, c, h => by
    have hb : ∀ b : Bool, Sure U t (trialC B S cont ℓ (2 * k + if b then 1 else 0)) P
        (some (collapse flagSet b ((coinC : Circuit m W).run U))) (c + (coinC : Circuit m W).cost t) := by
      intro b
      apply Sure_trialC cont P ℓ
      intro b' l' c' hc'
      apply h b' l' c'
      rw [coinC_cost, add_zero] at hc'
      refine hc'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right ?_ 1)) c)
      have hk : 2 * k + (if b then 1 else 0) + 1 ≤ 2 * (k + 1) := by split_ifs <;> omega
      calc 2 * (2 * k + (if b then 1 else 0) + 1) * 2 ^ ℓ ≤ 2 * (2 * (k + 1)) * 2 ^ ℓ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
        _ = 2 * (k + 1) * 2 ^ (ℓ + 1) := by ring
    exact Sure_measure (fun _ => hb true) (fun _ => hb false)

theorem Sure_countC {α : Type} (ℓ : ℕ) (fin : ℕ → Prog m W α)
    (P : α → Option (State m W) → ℕ → Prop) :
    ∀ (N acc : ℕ) (l : Option (State m W)) (c : ℕ),
      (∀ a l' c', c' ≤ c + N * ((2 ^ (ℓ + 1) - 1) * B.cost t) → Sure U t (fin a) P l' c') →
      Sure U t (countC B S ℓ fin N acc) P l c
  | 0, acc, l, c, h => h acc l c (by simp)
  | N + 1, acc, l, c, h => by
    apply Sure_trialC B S _ P ℓ 0 l c
    intro b l' c' hc'
    apply Sure_countC ℓ fin P N _ l' c'
    intro a l'' c'' hc''
    apply h
    have e : 2 * (0 + 1) * 2 ^ ℓ = 2 ^ (ℓ + 1) := by ring
    rw [e] at hc'
    have : (N + 1) * ((2 ^ (ℓ + 1) - 1) * B.cost t) =
        N * ((2 ^ (ℓ + 1) - 1) * B.cost t) + (2 ^ (ℓ + 1) - 1) * B.cost t := by ring
    omega

variable {N : ℕ}

lemma cumC_eq_preC (ℓ : ℕ) : cumC B N t ℓ = preC B N t ℓ + lvlCost B N t ℓ := by
  simp [cumC, preC, Finset.sum_range_succ]

/-- **Cost cap of the search.**  An accepted level `ℓ` fits the budget and the
search spent at most `cumC ℓ`; an abort spent at most the budget. -/
theorem Sure_searchC (hU : Unitaries U) (r : ℕ) (l : Option (State m W)) (c : ℕ) :
    Sure U t (searchC B S N t r 0) (fun res _ c' => match res with
      | some ℓ => c' ≤ c + cumC B N t ℓ ∧ cumC B N t ℓ ≤ r
      | none => c' ≤ c + r) l c := by
  refine Sure_iterate hU (fun i => bodyC B S N t r i) (fun x => .ret x) _
    (fun i _ c' => c' ≤ c + preC B N t i ∧ preC B N t i ≤ r) ?_ 0 l c ⟨by simp [preC], by simp [preC]⟩
  intro i l1 c1 ⟨hc1, hpre⟩
  show Sure U t (bodyC B S N t r i) _ l1 c1
  unfold bodyC
  split_ifs with hcap
  · apply Sure_countC B S i _ _ N 0 l1 c1
    intro a l' c' hc'
    apply Sure_ret
    have hcum := cumC_eq_preC B (N := N) (t := t) i
    have hc'' : c' ≤ c + cumC B N t i := by unfold lvlCost at hcum; omega
    split_ifs with hacc
    · exact Sure_ret ⟨hc'', hcap⟩
    · show c' ≤ c + preC B N t (i + 1) ∧ preC B N t (i + 1) ≤ r
      have e : preC B N t (i + 1) = cumC B N t i := by simp [preC, cumC]
      rw [e]; exact ⟨hc'', hcap⟩
  · apply Sure_ret
    exact Sure_ret (show c1 ≤ c + r by omega)

/-! ### Termination of the search -/

lemma cumC_ge (hB : 1 ≤ B.cost t) (hN : 1 ≤ N) (ℓ : ℕ) : ℓ + 1 ≤ cumC B N t ℓ := by
  unfold cumC
  calc ℓ + 1 = ∑ i ∈ Finset.range (ℓ + 1), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
        unfold lvlCost
        have h2 : 2 ≤ 2 ^ (i + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h1 : 1 ≤ 2 ^ (i + 1) - 1 := by omega
        calc 1 = 1 * (1 * 1) := rfl
          _ ≤ _ := Nat.mul_le_mul hN (Nat.mul_le_mul h1 hB)

/-- A costly search halts surely: the budget runs out by level `r`. -/
theorem searchC_halts_costly (hU : Unitaries U) (hB : 1 ≤ B.cost t) (hN : 1 ≤ N) (r : ℕ) :
    ∀ d ℓ0, r < ℓ0 + d → ∀ l c,
      1 ≤ wp U t (d * (N * (r + 1) + 3) + 2) (searchC B S N t r ℓ0) (fun _ _ _ => 1) l c := by
  have habort : ∀ ℓ0 n l c, r < cumC B N t ℓ0 →
      1 ≤ wp U t (n + 2) (searchC B S N t r ℓ0) (fun _ _ _ => 1) l c := by
    intro ℓ0 n l c h
    have hb : bodyC B S N t r ℓ0 = .ret (some none) := by rw [bodyC, ite_eq_right (not_le.2 h)]
    show 1 ≤ wp U t (n + 1 + 1) (Prog.iterate (fun i => bodyC B S N t r (ℓ0 + i)) (fun x => .ret x)) _ l c
    rw [wp_iterate]
    show 1 ≤ wp U t (n + 1) (bodyC B S N t r ℓ0) _ l c
    rw [hb, wp_ret]
    show 1 ≤ wp U t (n + 1) (.ret none) (fun _ _ _ => (1 : ℝ)) l c
    rw [wp_ret]
  intro d
  induction d with
  | zero =>
    intro ℓ0 h l c
    rw [zero_mul]
    exact habort ℓ0 0 l c (lt_of_lt_of_le (by omega) (cumC_ge B hB hN ℓ0))
  | succ d ih =>
    intro ℓ0 h l c
    by_cases hcap : cumC B N t ℓ0 ≤ r
    · have hℓ0 : ℓ0 + 1 ≤ r := (cumC_ge B hB hN ℓ0).trans hcap
      have hstep := searchC_step (B := B) (S := S) (N := N) (t := t) hU r ℓ0
        (d * (N * (r + 1) + 3) + 2 + (N * (r + 1) + 2)) hcap
        (by have := Nat.mul_le_mul_left N (show ℓ0 + 1 ≤ r + 1 by omega); omega)
        (fun _ _ _ => 1) (fun _ _ _ => zero_le_one) 1 1 zero_le_one zero_le_one l c
        (fun _ _ _ => le_rfl)
        (fun l' c' _ => (ih (ℓ0 + 1) (by omega) l' c').trans
          (wp_fuel_le hU (by omega) _ _ (fun _ _ _ => zero_le_one) _ _))
      have e : (d + 1) * (N * (r + 1) + 3) + 2 =
          d * (N * (r + 1) + 3) + 2 + (N * (r + 1) + 2) + 1 := by ring
      rw [e]
      have : (1 : ℝ) * accP B S N U ℓ0 + 1 * (1 - accP B S N U ℓ0) = 1 := by ring
      linarith
    · exact habort ℓ0 _ l c (not_le.1 hcap)

/-- From some level on, every level succeeds on average with probability `≥ 1/4`. -/
lemma pBar_tail (hU : Unitaries U) (hβ : 0 < weight S (B.run U)) :
    ∃ L1 : ℕ, ∀ ℓ, L1 ≤ ℓ → 1 / 4 ≤ pBar B S U ℓ := by
  have hβ1 : weight S (B.run U) ≤ 1 := weight_run_le_one hU _ _
  rcases hβ1.lt_or_eq with hlt | heq
  · have hθ : 0 < Real.arcsin (√(weight S (B.run U))) := Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ)
    have hθ2 : Real.arcsin (√(weight S (B.run U))) < Real.pi / 2 := by
      have hs : √(weight S (B.run U)) < 1 := by
        rw [Real.sqrt_lt' one_pos]; simpa using hlt
      exact Real.arcsin_lt_pi_div_two.2 hs
    have hsin : 0 < Real.sin (2 * Real.arcsin (√(weight S (B.run U)))) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    obtain ⟨L1, hL1⟩ := exists_two_pow_ge 1 _ hsin
    refine ⟨L1, fun ℓ hℓ => ?_⟩
    have hM : (1 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) * Real.sin (2 * Real.arcsin (√(weight S (B.run U)))) := by
      have : (2 : ℝ) ^ L1 ≤ 2 ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
      push_cast; nlinarith
    have hl := avg_lower hθ hθ2 hM
    push_cast at hl
    rw [pBar_eq hU]
    have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h2]
    linarith
  · refine ⟨0, fun ℓ _ => ?_⟩
    rw [pBar_eq hU, heq, Real.sqrt_one, Real.arcsin_one]
    have hk : ∀ k : ℕ, Real.sin ((2 * k + 1) * (Real.pi / 2)) ^ 2 = 1 := by
      intro k
      have e : (2 * (k : ℝ) + 1) * (Real.pi / 2) = k * Real.pi + Real.pi / 2 := by ring
      rw [e, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, sq, ← mul_pow]
      simp
    simp only [hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have : (1 / 2 ^ ℓ : ℝ) * ((2 ^ ℓ : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [this]; norm_num

/-- Fuel for `k` levels starting at `ℓ0`. -/
def fuelS (N : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, ℓ0 => fuelS N k (ℓ0 + 1) + (2 + N * (ℓ0 + 1)) + 1

/-- A free search with `β > 0` halts with probability one. -/
theorem searchC_halts_free (hU : Unitaries U) (hB : B.cost t = 0) (hβ : 0 < weight S (B.run U))
    (hN : 64 ≤ N) (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F, ∀ l c, 1 - δ ≤ wp U t F (searchC B S N t r 0) (fun _ _ _ => 1) l c := by
  obtain ⟨L1, hL1⟩ := pBar_tail B S hU hβ
  have hNpos : 0 < N := by omega
  have hNr : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have hacc : ∀ ℓ, L1 ≤ ℓ → 3 / 4 ≤ accP B S N U ℓ := fun ℓ hℓ => by
    have h1 := accP_ge (B := B) (S := S) hU hNpos ℓ (hL1 ℓ hℓ)
    have h2 : 16 / (N : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hcum : ∀ ℓ, cumC B N t ℓ = 0 := fun ℓ => by simp [cumC, lvlCost, hB]
  have hpost : ∀ (a : Option ℕ) (l : Option (State m W)) (c : ℕ), (0 : ℝ) ≤ 1 :=
    fun _ _ _ => zero_le_one
  have key : ∀ k ℓ0 l c, 1 - (1 / 4 : ℝ) ^ (ℓ0 + k - max ℓ0 L1) ≤
      wp U t (fuelS N k ℓ0) (searchC B S N t r ℓ0) (fun _ _ _ => 1) l c := by
    intro k
    induction k with
    | zero =>
      intro ℓ0 l c
      rw [show ℓ0 + 0 - max ℓ0 L1 = 0 by omega, pow_zero, sub_self]
      exact wp_nonneg hU _ _ _ hpost _ _
    | succ k ih =>
      intro ℓ0 l c
      have ha0 := accP_nonneg (S := S) (B := B) (N := N) hU ℓ0
      have ha1 := accP_le_one (S := S) (B := B) (N := N) hU ℓ0
      have hp0 := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (ℓ0 + 1 + k - max (ℓ0 + 1) L1)
      have hp1 := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
        (n := ℓ0 + 1 + k - max (ℓ0 + 1) L1)
      have hstep := searchC_step (B := B) (S := S) (N := N) (t := t) hU r ℓ0
        (fuelS N k (ℓ0 + 1) + (2 + N * (ℓ0 + 1))) (by rw [hcum]; exact Nat.zero_le _) (by omega)
        (fun _ _ _ => 1) hpost 1 (1 - (1 / 4 : ℝ) ^ (ℓ0 + 1 + k - max (ℓ0 + 1) L1))
        zero_le_one (by linarith) l c (fun _ _ _ => le_rfl)
        (fun l' c' _ => (ih (ℓ0 + 1) l' c').trans (wp_fuel_le hU (by omega) _ _ hpost _ _))
      show _ ≤ wp U t (fuelS N k (ℓ0 + 1) + (2 + N * (ℓ0 + 1)) + 1) _ _ _ _
      refine le_trans ?_ hstep
      by_cases hl : L1 ≤ ℓ0
      · rw [show ℓ0 + (k + 1) - max ℓ0 L1 = k + 1 by omega,
          show ℓ0 + 1 + k - max (ℓ0 + 1) L1 = k by omega, pow_succ]
        have h3 := hacc ℓ0 hl
        have hpk := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k
        nlinarith
      · rw [show ℓ0 + (k + 1) - max ℓ0 L1 = ℓ0 + 1 + k - max (ℓ0 + 1) L1 by omega]
        nlinarith
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 4 : ℝ) < 1)
  refine ⟨fuelS N (L1 + s) 0, fun l c => ?_⟩
  have h := key (L1 + s) 0 l c
  rw [show 0 + (L1 + s) - max 0 L1 = s by omega] at h
  linarith

end Caps

end

end QCertBench.VTAAPORT
