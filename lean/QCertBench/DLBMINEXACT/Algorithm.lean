import QCertBench.DLBMINEXACT.Core

/-!
# DLBMINEXACT: Theorem 3.3 (corrected count, repaired invariant)

* `step_inv` (DLBMINEXACT-2, a route change): with `θ = 1/(4√n)`, `δ(s, μ) ≤ 1/2` and
  `‖s⁻¹E‖ ≤ 0.1δ(s, μ)`, the inexact step keeps strict dual feasibility and `δ(s⁺, μ⁺) ≤ 1/2`. From
  `δ(s⁺, μ⁺) ≤ ‖h − θe‖/(1 − θ)` (`prox_update_le`), `‖h‖ ≤ δ² + 0.15δ`, `eᵀh ≥ δ² − 0.1δ² − 0.1δ√n` and
  `θ√n = 1/4`: `‖h − θe‖² ≤ (δ² + 0.15δ)² − 1.8θδ² + 0.05δ + 1/16 ≤ (1 − θ)²/4`.
* `thm33`: the loop and the count, as item CENTRALPATH's `fullNewtonAlgorithm` with `4` for `3`.
-/

namespace QCertBench.DLBMINEXACT

open Matrix QCertBench.CENTRALPATH

noncomputable section

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}

/-- The final real inequality of the invariant. -/
lemma final_ineq {δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 4) :
    (δ ^ 2 + 3 / 20 * δ) ^ 2 - 9 / 5 * θ * δ ^ 2 + 1 / 20 * δ + 1 / 16 ≤ (1 - θ) ^ 2 / 4 := by
  have h1 : (δ ^ 2 + 3 / 20 * δ) ^ 2 ≤ δ ^ 2 * (169 / 400) := by
    have : (δ + 3 / 20) ^ 2 ≤ (13 / 20) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (δ ^ 2 + 3 / 20 * δ) ^ 2 = δ ^ 2 * (δ + 3 / 20) ^ 2 := by ring
      _ ≤ δ ^ 2 * (13 / 20) ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = δ ^ 2 * (169 / 400) := by norm_num
  have hδ2 : δ ^ 2 ≤ 1 / 4 := by nlinarith
  rcases le_or_gt 0 (169 / 400 - 9 / 5 * θ) with hc | hc
  · have h2 : δ ^ 2 * (169 / 400 - 9 / 5 * θ) ≤ 1 / 4 * (169 / 400 - 9 / 5 * θ) :=
      mul_le_mul_of_nonneg_right hδ2 hc
    nlinarith
  · have h2 : δ ^ 2 * (169 / 400 - 9 / 5 * θ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc.le
    nlinarith

/-- **The invariant of Theorem 3.3** (route change, DLBMINEXACT-2). -/
theorem step_inv (hA : A.rank = m) (hn : 1 ≤ n) {θ μ : ℝ} {s : Fin n → ℝ} {ey : Fin m → ℝ}
    (hθ : θ = 1 / (4 * Real.sqrt n)) (hμ : 0 < μ) (hs : StrictDualFeasible A c s)
    (hδ : proximity A b μ s ≤ 1 / 2) (hE : relErr A s ey ≤ 1 / 10 * proximity A b μ s) :
    StrictDualFeasible A c (inexStep A b μ s ey) ∧
      proximity A b ((1 - θ) * μ) (inexStep A b μ s ey) ≤ 1 / 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn'
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ4 : θ ≤ 1 / 4 := by
    rw [hθ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hθ1 : θ < 1 := by linarith
  have hθsqn : θ * Real.sqrt n = 1 / 4 := by rw [hθ]; field_simp
  have hθn : θ ^ 2 * n = 1 / 16 := by
    have : θ ^ 2 * (n : ℝ) = (θ * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [this, hθsqn]; norm_num
  have hδ0 := prox_nonneg (A := A) (b := b) (μ := μ) (s := s)
  have hE0 : 0 ≤ relErr A s ey := norm2_nonneg _
  obtain ⟨hfeas, -, -⟩ := lemma32Steps A b c μ θ s ey hA hμ hs hδ hE hθ0.le hθ1
  refine ⟨hfeas, ?_⟩
  have hle := prox_update_le (ey := ey) hA hμ hs.2 hθ1 hfeas.2
  set h := hVec A b μ s ey with hhdef
  set δ := proximity A b μ s with hδdef
  set r := relErr A s ey with hrdef
  have h1θ : 0 < 1 - θ := by linarith
  -- ‖h − ρ(e − h)‖ = ‖h − θe‖/(1 − θ)
  have hres : norm2 (fun j => h j - θ / (1 - θ) * (1 - h j)) =
      1 / (1 - θ) * norm2 (fun j => h j - θ) := by
    rw [show (fun j => h j - θ / (1 - θ) * (1 - h j)) = fun j => 1 / (1 - θ) * (h j - θ) by
      funext j; field_simp; ring, norm2_const_mul, abs_of_pos (by positivity)]
  -- ∑ h_j ≥ δ² − δr − √n r
  have hsum : δ ^ 2 - δ * r - Real.sqrt n * r ≤ ∑ j, h j := by
    have e1 : ∑ j, h j = ∑ j, scaledStep A b μ s j ^ 2 +
        ∑ j, scaledStep A b μ s j * vErr A s ey j - ∑ j, vErr A s ey j := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [h, hVec, vErr]; ring
    have e2 : ∑ j, scaledStep A b μ s j ^ 2 = δ ^ 2 := by rw [hδdef, proximity, norm2_sq]
    have e3 := dot_le_norm2 (scaledStep A b μ s) (vErr A s ey)
    have e4 := abs_sum_le_sqrt_mul_norm2 (vErr A s ey)
    rw [e1, e2]
    have : norm2 (scaledStep A b μ s) = δ := rfl
    have : norm2 (vErr A s ey) = r := rfl
    have a3 := (abs_le.1 e3).1
    have a4 := (abs_le.1 e4).2
    simp only [*] at a3 a4
    linarith
  have hnh : norm2 h ≤ δ ^ 2 + 3 / 20 * δ := by
    have := norm_h_le (ey := ey) hδ
    simp only [← hhdef, ← hδdef, ← hrdef] at this
    linarith
  have hsq : norm2 (fun j => h j - θ) ^ 2 ≤ (1 - θ) ^ 2 / 4 := by
    have e : norm2 (fun j => h j - θ) ^ 2 = norm2 h ^ 2 - 2 * θ * ∑ j, h j + θ ^ 2 * n := by
      rw [norm2_sq, norm2_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun x _ => (show 2 * h x * θ = 2 * θ * h x by ring)]
      ring
    rw [e, hθn]
    have hh2 : norm2 h ^ 2 ≤ (δ ^ 2 + 3 / 20 * δ) ^ 2 :=
      pow_le_pow_left₀ (norm2_nonneg _) hnh 2
    have hr : r ≤ 1 / 10 * δ := hE
    have hcross : -2 * θ * ∑ j, h j ≤ -(9 / 5) * θ * δ ^ 2 + 1 / 20 * δ := by
      have := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ 2 * θ)
      have hθr : θ * (δ * r) ≤ θ * (δ * (1 / 10 * δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hδ0) hθ0.le
      have hθsr : θ * (Real.sqrt n * r) ≤ 1 / 4 * (1 / 10 * δ) := by
        rw [← mul_assoc, hθsqn]; exact mul_le_mul_of_nonneg_left hr (by norm_num)
      nlinarith
    have hfin := final_ineq hδ0 hδ hθ0.le hθ4
    linarith
  have hnorm : norm2 (fun j => h j - θ) ≤ (1 - θ) / 2 := by
    have := pow_le_pow_left₀ (norm2_nonneg _) (le_refl (norm2 (fun j => h j - θ))) 2
    nlinarith [norm2_nonneg (fun j => h j - θ)]
  calc proximity A b ((1 - θ) * μ) (inexStep A b μ s ey)
      ≤ norm2 (fun j => h j - θ / (1 - θ) * (1 - h j)) := hle
    _ = 1 / (1 - θ) * norm2 (fun j => h j - θ) := hres
    _ ≤ 1 / (1 - θ) * ((1 - θ) / 2) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 1 / 2 := by field_simp

lemma iter_succ (θ : ℝ) (s0 : Fin n → ℝ) (μ0 : ℝ) (ey : ℕ → Fin m → ℝ) (k : ℕ) :
    inexIter A b θ s0 μ0 ey (k + 1) =
      (inexStep A b (inexIter A b θ s0 μ0 ey k).2 (inexIter A b θ s0 μ0 ey k).1 (ey k),
        (1 - θ) * (inexIter A b θ s0 μ0 ey k).2) := rfl

lemma iter_mu (θ : ℝ) (s0 : Fin n → ℝ) (μ0 : ℝ) (ey : ℕ → Fin m → ℝ) (k : ℕ) :
    (inexIter A b θ s0 μ0 ey k).2 = (1 - θ) ^ k * μ0 := by
  induction k with
  | zero => simp [inexIter]
  | succ k ih => rw [iter_succ, ih]; ring

/-- **The claim `Thm33`.** -/
theorem thm33 : Thm33 := by
  intro m n A b c ε μ0 θ s0 ey hA hn hε hμ0 hθ hs0 hδ0 hE
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn'
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ4 : θ ≤ 1 / 4 := by
    rw [hθ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hθ1 : θ < 1 := by linarith
  have hθsqn : θ * Real.sqrt n = 1 / 4 := by rw [hθ]; field_simp
  have hmupos : ∀ k, 0 < (inexIter A b θ s0 μ0 ey k).2 := fun k => by
    rw [iter_mu]; exact mul_pos (pow_pos (by linarith) k) hμ0
  -- the count
  have hnμ0 : 0 < (n : ℝ) * μ0 := mul_pos (by linarith) hμ0
  have hJlt := Nat.lt_floor_add_one (4 * Real.sqrt n * Real.log (n * μ0 / ε))
  set J := ⌊4 * Real.sqrt n * Real.log (n * μ0 / ε)⌋₊ with hJ
  have hθJ : Real.log (n * μ0 / ε) < θ * ((J + 1 : ℕ) : ℝ) := by
    have e : Real.log (n * μ0 / ε) = θ * (4 * Real.sqrt n * Real.log (n * μ0 / ε)) := by
      rw [show θ * (4 * Real.sqrt n * Real.log (n * μ0 / ε)) =
        4 * (θ * Real.sqrt n) * Real.log (n * μ0 / ε) by ring, hθsqn]
      ring
    rw [e]
    push_cast
    exact mul_lt_mul_of_pos_left hJlt hθ0
  have hJmu : (n : ℝ) * (inexIter A b θ s0 μ0 ey (J + 1)).2 < ε := by
    rw [iter_mu]
    have h1 := one_sub_pow_le_exp hθ1.le (J + 1)
    have h2 : Real.exp (-θ * ((J + 1 : ℕ) : ℝ)) < ε / (n * μ0) := by
      have he : ε / (n * μ0) = Real.exp (-Real.log (n * μ0 / ε)) := by
        rw [Real.exp_neg, Real.exp_log (div_pos hnμ0 hε), inv_div]
      rw [he]
      exact Real.exp_lt_exp.2 (by linarith)
    calc (n : ℝ) * ((1 - θ) ^ (J + 1) * μ0) = (1 - θ) ^ (J + 1) * (n * μ0) := by ring
      _ < ε / (n * μ0) * (n * μ0) := mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) hnμ0
      _ = ε := div_mul_cancel₀ _ hnμ0.ne'
  have hP : (n : ℝ) * (inexIter A b θ s0 μ0 ey (J + 2)).2 < (1 - θ) * ε := by
    rw [show J + 2 = (J + 1) + 1 by ring, iter_succ]
    rw [show (n : ℝ) * ((1 - θ) * (inexIter A b θ s0 μ0 ey (J + 1)).2) =
      (1 - θ) * ((n : ℝ) * (inexIter A b θ s0 μ0 ey (J + 1)).2) by ring]
    exact mul_lt_mul_of_pos_left hJmu (by linarith)
  classical
  have hex : ∃ k, (n : ℝ) * (inexIter A b θ s0 μ0 ey k).2 < (1 - θ) * ε := ⟨J + 2, hP⟩
  set K := Nat.find hex with hKdef
  have hloop : ∀ k < K, (1 - θ) * ε ≤ (n : ℝ) * (inexIter A b θ s0 μ0 ey k).2 :=
    fun k hk => not_lt.1 (Nat.find_min hex hk)
  -- the invariant
  have hinv : ∀ k ≤ K, StrictDualFeasible A c (inexIter A b θ s0 μ0 ey k).1 ∧
      proximity A b (inexIter A b θ s0 μ0 ey k).2 (inexIter A b θ s0 μ0 ey k).1 ≤ 1 / 2 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hs0, hδ0⟩
    | succ k ih =>
      intro hk
      have hkK : k < K := by omega
      have ih' := ih hkK.le
      rw [iter_succ]
      exact step_inv hA hn hθ (hmupos k) ih'.1 ih'.2 (hE k (hloop k hkK))
  have hK := hinv K le_rfl
  have hδK : proximity A b (inexIter A b θ s0 μ0 ey K).2 (inexIter A b θ s0 μ0 ey K).1 ≤ 1 := by
    linarith [hK.2]
  refine ⟨K, hloop, Nat.find_spec hex, Nat.find_min' hex hP, hinv, ?_, ?_⟩
  · exact (quadraticConvergence A b c _ _ hA (hmupos _) hK.1 hδK).1
  · have hgap := ((dualityGap A b c _ _ hA (hmupos _) hK.1).1 hδK).2
    have hspec := Nat.find_spec hex
    have hnμK : 0 ≤ (n : ℝ) * (inexIter A b θ s0 μ0 ey K).2 :=
      mul_nonneg (by linarith) (hmupos _).le
    have hprod := mul_le_mul_of_nonneg_left hK.2 hnμK
    nlinarith

end

end QCertBench.DLBMINEXACT
