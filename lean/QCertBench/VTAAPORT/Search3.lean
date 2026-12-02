import QCertBench.VTAAPORT.Search2

/-!
# The capped search succeeds with high probability; the selection rule

With `θ = arcsin √β`, `ℓlow` = the least `ℓ` with `2^ℓ θ ≥ 1/16`, and `L` = `0` if
`θ ≥ π/6` and otherwise the least `ℓ` with `2^ℓ sin 2θ ≥ 1`: if the budget covers
level `L`, the search returns some `ℓ ∈ [ℓlow, L]` within cost `cumC ℓ`, except
with probability at most `18/N`. Every such `ℓ` satisfies `1/16 ≤ 2^ℓ θ ≤ π/2`.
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
variable {B : Circuit m W} {S : Set (Idx m W)} {N : ℕ}

lemma exists_two_pow_ge (x : ℝ) (y : ℝ) (hy : 0 < y) : ∃ ℓ : ℕ, x ≤ 2 ^ ℓ * y := by
  obtain ⟨ℓ, hℓ⟩ := pow_unbounded_of_one_lt (x / y) (by norm_num : (1 : ℝ) < 2)
  exact ⟨ℓ, by rw [div_lt_iff₀ hy] at hℓ; linarith⟩

/-- Least level with `2^ℓ θ ≥ 1/16`. -/
def lowLvl (θ : ℝ) (hθ : 0 < θ) : ℕ := Nat.find (exists_two_pow_ge (1 / 16) θ hθ)

/-- Acceptance level. -/
def accLvl (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ ≤ Real.pi / 2) : ℕ :=
  if h6 : Real.pi / 6 ≤ θ then 0 else
    Nat.find (exists_two_pow_ge 1 (Real.sin (2 * θ)) (Real.sin_pos_of_pos_of_lt_pi (by linarith)
      (by push Not at h6; linarith [Real.pi_pos])))

lemma lowLvl_spec (θ : ℝ) (hθ : 0 < θ) : 1 / 16 ≤ 2 ^ lowLvl θ hθ * θ :=
  Nat.find_spec (exists_two_pow_ge (1 / 16) θ hθ)

lemma lt_lowLvl (θ : ℝ) (hθ : 0 < θ) {ℓ : ℕ} (h : ℓ < lowLvl θ hθ) : 2 ^ ℓ * θ < 1 / 16 :=
  not_le.1 (Nat.find_min (exists_two_pow_ge (1 / 16) θ hθ) h)

/-- Window facts for every level up to the acceptance level. -/
theorem window_upper (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ ≤ Real.pi / 2) {ℓ : ℕ}
    (hℓ : ℓ ≤ accLvl θ hθ hθ2) : 2 ^ ℓ * θ ≤ Real.pi / 2 := by
  unfold accLvl at hℓ
  split_ifs at hℓ with h6
  · have : ℓ = 0 := by omega
    subst this; simpa using hθ2
  · push Not at h6
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · subst h0; simp; linarith
    · have hmin := Nat.find_min (exists_two_pow_ge 1 (Real.sin (2 * θ)) (Real.sin_pos_of_pos_of_lt_pi
        (by linarith) (by linarith [Real.pi_pos]))) (show ℓ - 1 < _ by omega)
      push Not at hmin
      have hj := Real.mul_le_sin (show 0 ≤ 2 * θ by linarith) (show 2 * θ ≤ Real.pi / 2 by linarith)
      have e : (2 : ℝ) ^ ℓ = 2 * 2 ^ (ℓ - 1) := by rw [← pow_succ']; congr 1; omega
      have hp := Real.pi_pos
      have h2 : (0 : ℝ) < 2 ^ (ℓ - 1) := by positivity
      rw [e]
      have : 2 ^ (ℓ - 1) * (2 / Real.pi * (2 * θ)) < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj h2.le) hmin
      have h3 : 2 ^ (ℓ - 1) * (2 / Real.pi * (2 * θ)) = (2 * 2 ^ (ℓ - 1) * θ) * (2 / Real.pi) := by ring
      rw [h3] at this
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 / Real.pi)).2 this
      calc 2 * 2 ^ (ℓ - 1) * θ ≤ 1 / (2 / Real.pi) := this.le
        _ = Real.pi / 2 := by field_simp

theorem lowLvl_le_accLvl (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ ≤ Real.pi / 2) :
    lowLvl θ hθ ≤ accLvl θ hθ hθ2 := by
  unfold accLvl
  split_ifs with h6
  · apply Nat.find_min'; simp; linarith [Real.pi_gt_three]
  · apply Nat.find_min'
    have hs := Nat.find_spec (exists_two_pow_ge 1 (Real.sin (2 * θ)) (Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [Real.pi_pos])))
    have hle := Real.sin_le (show 0 ≤ 2 * θ by linarith)
    set L := Nat.find (exists_two_pow_ge 1 (Real.sin (2 * θ)) (Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [Real.pi_pos])))
    have h2 : (0 : ℝ) ≤ 2 ^ L := by positivity
    nlinarith

/-- `pBar` in terms of `θ`. -/
lemma pBar_eq (hU : Unitaries U) (ℓ : ℕ) :
    pBar B S U ℓ = (1 / 2 ^ ℓ : ℝ) * ∑ k ∈ Finset.range (2 ^ ℓ),
      Real.sin ((2 * k + 1) * Real.arcsin (√(weight S (B.run U)))) ^ 2 := by
  unfold pBar wK
  congr 1
  exact Finset.sum_congr rfl fun k _ => weight_ampCircuit hU B S k

lemma pBar_small (hU : Unitaries U) (ℓ : ℕ) :
    pBar B S U ℓ ≤ 4 * (2 ^ ℓ * Real.arcsin (√(weight S (B.run U)))) ^ 2 := by
  rw [pBar_eq hU]
  have := sum_upper (Real.arcsin (√(weight S (B.run U)))) (2 ^ ℓ)
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  push_cast at this
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h2]
  nlinarith

lemma pBar_acc (hU : Unitaries U) (hβ : 0 < weight S (B.run U)) :
    1 / 4 ≤ pBar B S U (accLvl (Real.arcsin (√(weight S (B.run U))))
      (Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ)) (Real.arcsin_le_pi_div_two _)) := by
  set θ := Real.arcsin (√(weight S (B.run U)))
  have hθ : 0 < θ := Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ)
  have hθ2 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  rw [pBar_eq hU]
  unfold accLvl
  split_ifs with h6
  · simp only [pow_zero, div_one, one_mul, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      mul_zero, zero_add]
    have hs : Real.sin (Real.pi / 6) ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ2 h6
    rw [Real.sin_pi_div_six] at hs
    nlinarith
  · push Not at h6
    set L := Nat.find (exists_two_pow_ge 1 (Real.sin (2 * θ)) (Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [Real.pi_pos])))
    have hs := Nat.find_spec (exists_two_pow_ge 1 (Real.sin (2 * θ)) (Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [Real.pi_pos])))
    have hl := avg_lower hθ (by linarith [Real.pi_pos]) (M := 2 ^ L) (by push_cast; exact hs)
    push_cast at hl
    have h2 : (0 : ℝ) < 2 ^ L := by positivity
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h2]
    linarith

/-- **The capped search succeeds.** -/
theorem searchC_good (hU : Unitaries U) (hN : 64 ≤ N) (hβ : 0 < weight S (B.run U)) (r : ℕ)
    (hcap : cumC B N t (accLvl (Real.arcsin (√(weight S (B.run U))))
      (Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ)) (Real.arcsin_le_pi_div_two _)) ≤ r)
    (l : Option (State m W)) (c0 : ℕ) :
    1 - 18 / N ≤ wp U t (1 + N * (accLvl (Real.arcsin (√(weight S (B.run U))))
        (Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ)) (Real.arcsin_le_pi_div_two _) + 1) + 1 +
        accLvl (Real.arcsin (√(weight S (B.run U))))
        (Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ)) (Real.arcsin_le_pi_div_two _) + 1)
      (searchC B S N t r 0)
      (fun res _ c' => if (∃ ℓ, res = some ℓ ∧ 1 / 16 ≤ 2 ^ ℓ * Real.arcsin (√(weight S (B.run U))) ∧
          2 ^ ℓ * Real.arcsin (√(weight S (B.run U))) ≤ Real.pi / 2 ∧ c' ≤ c0 + cumC B N t ℓ ∧
          ℓ ≤ accLvl (Real.arcsin (√(weight S (B.run U))))
            (Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ)) (Real.arcsin_le_pi_div_two _)) then 1 else 0)
      l c0 := by
  set θ := Real.arcsin (√(weight S (B.run U)))
  have hθ : 0 < θ := Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ)
  have hθ2 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  set L := accLvl θ hθ hθ2 with hL
  set L0 := lowLvl θ hθ
  have hL0L : L0 ≤ L := lowLvl_le_accLvl θ hθ hθ2
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  set F := 1 + N * (L + 1) + 1
  set post : Post (Option ℕ) m W := fun res _ c' => if (∃ ℓ, res = some ℓ ∧ 1 / 16 ≤ 2 ^ ℓ * θ ∧
      2 ^ ℓ * θ ≤ Real.pi / 2 ∧ c' ≤ c0 + cumC B N t ℓ ∧ ℓ ≤ L) then 1 else 0
  have hpost : ∀ a l c, 0 ≤ post a l c := fun a l c => by simp only [post]; split_ifs <;> norm_num
  set fa : ℕ → ℝ := fun ℓ => 84 * pBar B S U ℓ / N
  set V : ℕ → ℝ := fun ℓ0 => 1 - 16 / N - ∑ ℓ ∈ Finset.Ico ℓ0 L0, fa ℓ
  have hcum : ∀ ℓ, cumC B N t (ℓ + 1) = cumC B N t ℓ + lvlCost B N t (ℓ + 1) := fun ℓ => by
    simp [cumC, Finset.sum_range_succ]
  have hcummono : ∀ a b, a ≤ b → cumC B N t a ≤ cumC B N t b := fun a b hab =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
  have hVle : ∀ ℓ0, V ℓ0 ≤ 1 := by
    intro ℓ0; simp only [V]
    have : 0 ≤ ∑ ℓ ∈ Finset.Ico ℓ0 L0, fa ℓ :=
      Finset.sum_nonneg fun ℓ _ => by simp only [fa]; have := pBar_nonneg B S (U := U) ℓ; positivity
    have : 0 ≤ 16 / (N : ℝ) := by positivity
    linarith
  -- the cost before level ℓ0
  have key : ∀ d ℓ0, ℓ0 + d = L → ∀ (l : Option (State m W)) (c : ℕ),
      (ℓ0 = 0 → c ≤ c0) → (∀ k, ℓ0 = k + 1 → c ≤ c0 + cumC B N t k) →
      V ℓ0 ≤ wp U t (F + d + 1) (searchC B S N t r ℓ0) post l c := by
    intro d
    induction d with
    | zero =>
      intro ℓ0 hℓ0 l c hc0 hck
      simp only [add_zero] at hℓ0; subst hℓ0
      have hV : V L = 1 - 16 / N := by simp [V, Finset.Ico_eq_empty_of_le hL0L]
      rw [hV]
      have hstep := searchC_step (B := B) (S := S) (N := N) (t := t) hU r L F hcap (by omega) post hpost 1 0 (by norm_num) le_rfl l c
        (fun l' c' hc' => by
          have hcst : c' ≤ c0 + cumC B N t L := by
            rcases Nat.eq_zero_or_pos L with hz | hz
            · have := hc0 hz; rw [hz] at hc' ⊢
              simp only [cumC, zero_add, Finset.range_one, Finset.sum_singleton]; omega
            · obtain ⟨k, hk⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
              have := hck k hk; rw [hk, hcum k]; rw [hk] at hc'; omega
          show (1 : ℝ) ≤ (if (∃ ℓ, some L = some ℓ ∧ 1 / 16 ≤ 2 ^ ℓ * θ ∧ 2 ^ ℓ * θ ≤ Real.pi / 2 ∧
            c' ≤ c0 + cumC B N t ℓ ∧ ℓ ≤ L) then 1 else 0)
          rw [ite_eq_left ⟨L, rfl, le_trans (lowLvl_spec θ hθ) (by
              have : (2 : ℝ) ^ L0 ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hL0L
              nlinarith), window_upper θ hθ hθ2 le_rfl, hcst, le_rfl⟩])
        (fun l' c' _ => wp_nonneg hU _ _ _ hpost _ _)
      simp only [one_mul, zero_mul, add_zero] at hstep
      have hacc := accP_ge (S := S) (B := B) hU hNpos L (pBar_acc hU hβ)
      rw [show F + 0 + 1 = F + 1 by ring]
      linarith
    | succ d ih =>
      intro ℓ0 hℓ0 l c hc0 hck
      have hlt : ℓ0 < L := by omega
      have hcapℓ : cumC B N t ℓ0 ≤ r := (hcummono ℓ0 L hlt.le).trans hcap
      have hcost : ∀ c', c' ≤ c + lvlCost B N t ℓ0 → c' ≤ c0 + cumC B N t ℓ0 := by
        intro c' hc'
        rcases Nat.eq_zero_or_pos ℓ0 with hz | hz
        · have := hc0 hz; subst hz
          simp only [cumC, zero_add, Finset.range_one, Finset.sum_singleton]; omega
        · obtain ⟨k, hk⟩ : ∃ k, ℓ0 = k + 1 := ⟨ℓ0 - 1, by omega⟩
          have := hck k hk; rw [hk, hcum k]; rw [hk] at hc'; omega
      have hnext : ∀ l' c', c' ≤ c + lvlCost B N t ℓ0 →
          max 0 (V (ℓ0 + 1)) ≤ wp U t (F + d + 1) (searchC B S N t r (ℓ0 + 1)) post l' c' :=
        fun l' c' hc' => max_le (wp_nonneg hU _ _ _ hpost _ _)
          (ih (ℓ0 + 1) (by omega) l' c' (fun h => absurd h (by omega))
            (fun k hk => by have : k = ℓ0 := by omega
                            subst this; exact hcost c' hc'))
      have ha0 := accP_nonneg (S := S) (B := B) (N := N) hU ℓ0
      have ha1 := accP_le_one (S := S) (B := B) (N := N) hU ℓ0
      rw [show F + (d + 1) + 1 = (F + d + 1) + 1 by ring]
      have hm : V (ℓ0 + 1) ≤ max 0 (V (ℓ0 + 1)) := le_max_right _ _
      have hm1 : max 0 (V (ℓ0 + 1)) ≤ 1 := max_le (by norm_num) (hVle _)
      have hm0 : 0 ≤ max 0 (V (ℓ0 + 1)) := le_max_left _ _
      by_cases hgood : L0 ≤ ℓ0
      · -- accepting here is good
        have hstep := searchC_step (B := B) (S := S) (N := N) (t := t) hU r ℓ0 (F + d + 1) hcapℓ (by have := Nat.mul_le_mul_left N (show ℓ0 + 1 ≤ L + 1 by omega); simp only [F]; omega) post hpost 1 (max 0 (V (ℓ0 + 1)))
          (by norm_num) hm0 l c
          (fun l' c' hc' => by
            show (1 : ℝ) ≤ (if (∃ ℓ, some ℓ0 = some ℓ ∧ 1 / 16 ≤ 2 ^ ℓ * θ ∧ 2 ^ ℓ * θ ≤ Real.pi / 2 ∧
              c' ≤ c0 + cumC B N t ℓ ∧ ℓ ≤ L) then 1 else 0)
            rw [ite_eq_left ⟨ℓ0, rfl, le_trans (lowLvl_spec θ hθ) (by
                have : (2 : ℝ) ^ L0 ≤ 2 ^ ℓ0 := pow_le_pow_right₀ (by norm_num) hgood
                nlinarith), window_upper θ hθ hθ2 hlt.le, hcost c' hc', hlt.le⟩])
          hnext
        have hV : V ℓ0 = V (ℓ0 + 1) := by
          simp only [V]; rw [Finset.Ico_eq_empty_of_le hgood, Finset.Ico_eq_empty_of_le (by omega)]
        rw [hV]; nlinarith
      · -- accepting here is bad but unlikely
        push Not at hgood
        have hsmall : pBar B S U ℓ0 ≤ 1 / 64 := by
          have h1 := pBar_small (B := B) (S := S) hU ℓ0
          have h2 := lt_lowLvl θ hθ hgood
          have h3 : 0 ≤ 2 ^ ℓ0 * θ := by positivity
          nlinarith
        have hfa := accP_le (S := S) (B := B) (N := N) hU hNpos ℓ0 hsmall
        have hstep := searchC_step (B := B) (S := S) (N := N) (t := t) hU r ℓ0 (F + d + 1) hcapℓ (by have := Nat.mul_le_mul_left N (show ℓ0 + 1 ≤ L + 1 by omega); simp only [F]; omega) post hpost 0 (max 0 (V (ℓ0 + 1)))
          le_rfl hm0 l c (fun l' c' _ => hpost (some ℓ0) l' c') hnext
        have hV : V ℓ0 = V (ℓ0 + 1) - fa ℓ0 := by
          simp only [V]; rw [Finset.sum_eq_sum_Ico_succ_bot hgood]; ring
        rw [hV]
        simp only [zero_mul, zero_add] at hstep
        have : fa ℓ0 = 84 * pBar B S U ℓ0 / N := rfl
        nlinarith
  have h0 := key L 0 (by simp) l c0 (fun _ => le_rfl) (fun k hk => by omega)
  -- false accepts total at most 7/(4N)
  have hgeo : ∑ ℓ ∈ Finset.Ico 0 L0, fa ℓ ≤ 2 / N := by
    rcases Nat.eq_zero_or_pos L0 with hz | hz
    · rw [hz]; simp; positivity
    have hsum : ∑ ℓ ∈ Finset.range L0, pBar B S U ℓ ≤ 1 / 48 := by
      calc ∑ ℓ ∈ Finset.range L0, pBar B S U ℓ ≤ ∑ ℓ ∈ Finset.range L0, 4 * θ ^ 2 * 4 ^ ℓ :=
            Finset.sum_le_sum fun ℓ _ => by
              have := pBar_small (B := B) (S := S) hU ℓ
              have h4 : ((2 : ℝ) ^ ℓ) ^ 2 = 4 ^ ℓ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
              rw [mul_pow, h4] at this; linarith
        _ = 4 * θ ^ 2 * ((4 ^ L0 - 1) / 3) := by
            rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]; ring
        _ ≤ 4 * θ ^ 2 * (4 ^ L0 / 3) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 1 / 48 := by
            have h1 := lt_lowLvl θ hθ (show L0 - 1 < L0 by omega)
            have e4 : ((2 : ℝ) ^ (L0 - 1)) ^ 2 = 4 ^ (L0 - 1) := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have e : (4 : ℝ) ^ L0 = 4 * (2 ^ (L0 - 1)) ^ 2 := by
              rw [e4, ← pow_succ']; congr 1; omega
            rw [e]
            have h3 : 0 ≤ 2 ^ (L0 - 1) * θ := by positivity
            nlinarith
    rw [← Finset.range_eq_Ico]
    have : ∑ ℓ ∈ Finset.range L0, fa ℓ = 84 / N * ∑ ℓ ∈ Finset.range L0, pBar B S U ℓ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ => by simp only [fa]; ring
    rw [this, div_mul_eq_mul_div, div_le_div_iff₀ hNr hNr]
    nlinarith
  have hV0 : 1 - 18 / N ≤ V 0 := by
    simp only [V]
    have : 2 / (N : ℝ) + 16 / N = 18 / N := by ring
    linarith
  exact hV0.trans h0

/-! ### The selection rule -/

/-- Amplification count from the accepted level `ℓ` (window `θ ∈ [θ_lo, 8π θ_lo]`, `θ_lo = 2^{-ℓ}/16`). -/
def chooseK2 (ℓ : ℕ) (lam : ℝ) : ℕ :=
  if lam / (1 / 16 / 2 ^ ℓ) < 1 then 0 else ⌊(lam / (1 / 16 / 2 ^ ℓ) - 1) / 2⌋₊

theorem chooseK2_spec {θ : ℝ} (hθ : 0 < θ) {ℓ : ℕ} (hlo : 1 / 16 ≤ 2 ^ ℓ * θ)
    (hhi : 2 ^ ℓ * θ ≤ Real.pi / 2) {lam : ℝ} (hlam0 : 0 < lam) :
    lam / 3 ≤ (2 * (chooseK2 ℓ lam : ℝ) + 1) * θ ∧
      (chooseK2 ℓ lam = 0 ∨ (2 * (chooseK2 ℓ lam : ℝ) + 1) * θ ≤ 8 * Real.pi * lam) ∧
      (2 : ℝ) ^ ℓ * lam ≤ 3 * Real.pi / 2 * (2 * chooseK2 ℓ lam + 1) := by
  have hpi := Real.pi_pos
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  set θlo := 1 / 16 / (2 : ℝ) ^ ℓ with hθlo
  have hθlo_pos : 0 < θlo := by positivity
  have hθ_lo : θlo ≤ θ := by rw [hθlo, div_le_iff₀ h2]; linarith
  have hθ_hi : θ ≤ 8 * Real.pi * θlo := by
    rw [hθlo]; field_simp; nlinarith
  have hcost : ∀ kk : ℕ, lam / 3 ≤ (2 * (kk : ℝ) + 1) * θ →
      (2 : ℝ) ^ ℓ * lam ≤ 3 * Real.pi / 2 * (2 * kk + 1) := by
    intro kk hkk
    have hk0 : (0 : ℝ) ≤ 2 * kk + 1 := by positivity
    have : 2 ^ ℓ * lam ≤ 2 ^ ℓ * (3 * ((2 * kk + 1) * θ)) := mul_le_mul_of_nonneg_left (by linarith) h2.le
    nlinarith
  set x := lam / θlo with hx
  have hxpos : 0 < x := by positivity
  unfold chooseK2
  rw [← hθlo, ← hx]
  by_cases hx1 : x < 1
  · rw [ite_eq_left hx1]
    have hlt : lam < θlo := by rw [hx, div_lt_one hθlo_pos] at hx1; exact hx1
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    have hlo : lam / 3 ≤ θ := by linarith
    exact ⟨hlo, by simp, by have := hcost 0 (by simpa using hlo); simpa using this⟩
  · rw [ite_eq_right hx1]
    push Not at hx1
    set kk := ⌊(x - 1) / 2⌋₊
    have hk1 : (kk : ℝ) ≤ (x - 1) / 2 := Nat.floor_le (by linarith)
    have hk2 : (x - 1) / 2 < kk + 1 := Nat.lt_floor_add_one _
    have hup : 2 * (kk : ℝ) + 1 ≤ x := by linarith
    have hdown : x / 3 ≤ 2 * (kk : ℝ) + 1 := by
      rcases le_or_gt x 3 with h | h
      · have : (0 : ℝ) ≤ kk := Nat.cast_nonneg _; linarith
      · linarith
    have hxθ : x * θlo = lam := by rw [hx]; field_simp
    have hlo : lam / 3 ≤ (2 * (kk : ℝ) + 1) * θ := by
      calc lam / 3 = (x / 3) * θlo := by rw [← hxθ]; ring
        _ ≤ (2 * kk + 1) * θ := mul_le_mul hdown hθ_lo hθlo_pos.le (by positivity)
    refine ⟨hlo, Or.inr ?_, hcost kk hlo⟩
    calc (2 * (kk : ℝ) + 1) * θ ≤ x * (8 * Real.pi * θlo) := mul_le_mul hup hθ_hi hθ.le hxpos.le
      _ = 8 * Real.pi * lam := by rw [← hxθ]; ring

end

end QCertBench.VTAAPORT
