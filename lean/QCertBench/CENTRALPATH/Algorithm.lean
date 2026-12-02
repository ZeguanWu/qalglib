import QCertBench.CENTRALPATH.Newton

/-!
# CENTRALPATH: the full-Newton-step algorithm (RTV §6.1, §6.7)

Proofs of `BarrierUpdateCount` (Lemma II.17) and `FullNewtonAlgorithm` (Theorem II.25 with the
corrected count). The invariant `δ(s, µ) ≤ 1/√2` is RTV's proof from Lemma II.26; the count is
Lemma II.17's estimate `(1 − θ)ᵏ ≤ e^{−θk}`, applied to the loop test `nµ ≥ (1 − θ)ε`.
-/

namespace QCertBench.CENTRALPATH

open Matrix Finset

noncomputable section

variable {m n : ℕ}

/-! ## Lemma II.17 -/

theorem one_sub_pow_le_exp {θ : ℝ} (hθ1 : θ ≤ 1) (k : ℕ) :
    (1 - θ) ^ k ≤ Real.exp (-θ * k) := by
  rw [show -θ * (k : ℝ) = k * (-θ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-θ)]) k

theorem barrierUpdateCount : BarrierUpdateCount := by
  intro n θ μ0 ε hθ0 hθ1 hμ0 hε k hk
  rw [Nat.ceil_le] at hk
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simpa using hε.le
  have hnμ : 0 < (n : ℝ) * μ0 := mul_pos (by exact_mod_cast hn) hμ0
  have h2 : Real.log (n * μ0 / ε) ≤ θ * k := by
    have := mul_le_mul_of_nonneg_left hk hθ0.le
    rwa [← mul_assoc, mul_one_div_cancel hθ0.ne', one_mul] at this
  have h3 : Real.exp (-θ * k) ≤ ε / (n * μ0) := by
    have he : ε / (n * μ0) = Real.exp (-Real.log (n * μ0 / ε)) := by
      rw [Real.exp_neg, Real.exp_log (div_pos hnμ hε), inv_div]
    rw [he]
    exact Real.exp_le_exp.2 (by linarith)
  calc (n : ℝ) * ((1 - θ) ^ k * μ0) = (1 - θ) ^ k * (n * μ0) := by ring
    _ ≤ ε / (n * μ0) * (n * μ0) :=
        mul_le_mul_of_nonneg_right ((one_sub_pow_le_exp hθ1.le k).trans h3) hnμ.le
    _ = ε := div_mul_cancel₀ _ hnμ.ne'

/-! ## The iterates -/

variable {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}

theorem dlbIter_succ (θ : ℝ) (s0 : Fin n → ℝ) (μ0 : ℝ) (k : ℕ) :
    dlbIter A b θ s0 μ0 (k + 1) = dlbStep A b θ (dlbIter A b θ s0 μ0 k) := by
  unfold dlbIter
  exact Function.iterate_succ_apply' _ _ _

theorem dlbIter_mu (θ : ℝ) (s0 : Fin n → ℝ) (μ0 : ℝ) (k : ℕ) :
    (dlbIter A b θ s0 μ0 k).2 = (1 - θ) ^ k * μ0 := by
  induction k with
  | zero => simp [dlbIter]
  | succ k ih => rw [dlbIter_succ, dlbStep, ih]; ring

theorem one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem inv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
  rw [div_lt_one (by linarith [one_lt_sqrt_two])]
  exact one_lt_sqrt_two

theorem inv_sqrt_two_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- One iteration from `δ(s, µ) ≤ 1/√2` keeps strict feasibility and `δ ≤ 1/√2`, when
`θ²n/(1 − θ)² ≤ 1/4` (RTV's proof of Theorem II.25, through Lemma II.26). -/
theorem step_invariant (hA : A.rank = m) {θ μ : ℝ} {s : Fin n → ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hθn : θ ^ 2 * n / (1 - θ) ^ 2 ≤ 1 / 4) (hμ : 0 < μ) (hs : StrictDualFeasible A c s)
    (hδ : proximity A b μ s ≤ 1 / Real.sqrt 2) :
    StrictDualFeasible A c (s + newtonDs A b μ s) ∧
      proximity A b ((1 - θ) * μ) (s + newtonDs A b μ s) ≤ 1 / Real.sqrt 2 := by
  have hδ1 : proximity A b μ s < 1 := lt_of_le_of_lt hδ inv_sqrt_two_lt_one
  have hpos : EntrywisePos (s + newtonDs A b μ s) := by
    intro j
    simp only [Pi.add_apply]
    rw [step_entry hs.2 j]
    have := (abs_le_norm2 (scaledStep A b μ s) j).trans_lt hδ1
    exact mul_pos (hs.2 j) (by linarith [neg_abs_le (scaledStep A b μ s j)])
  have hfeas : StrictDualFeasible A c (s + newtonDs A b μ s) := by
    obtain ⟨⟨y, hy⟩, _⟩ := hs
    exact ⟨⟨y + newtonDy A b μ s, step_dual_eq hy⟩, hpos⟩
  refine ⟨hfeas, ?_⟩
  have hμ' : 0 < (1 - θ) * μ := mul_pos (by linarith) hμ
  rw [proximity_eq_proximityInf hA hμ' hpos]
  have hII26 := proximityAfterUpdate A b c μ θ s hA hμ hs hδ1.le hθ0 hθ1
  have hnn : 0 ≤ proximityInf A b ((1 - θ) * μ) (s + newtonDs A b μ s) :=
    proximityInf_nonneg hμ' ⟨_, A_mulVec_xOf (b := b) hA hμ.ne' hs.2⟩
  have hδ0 : 0 ≤ proximity A b μ s := norm2_nonneg _
  have hδsq : proximity A b μ s ^ 2 ≤ 1 / 2 := by
    rw [← inv_sqrt_two_sq]
    exact pow_le_pow_left₀ hδ0 hδ 2
  have hδ4 : proximity A b μ s ^ 4 ≤ 1 / 4 := by
    have h := mul_le_mul hδsq hδsq (sq_nonneg _) (by norm_num)
    have e : proximity A b μ s ^ 4 = proximity A b μ s ^ 2 * proximity A b μ s ^ 2 := by ring
    rw [e]
    linarith
  have hsq : proximityInf A b ((1 - θ) * μ) (s + newtonDs A b μ s) ^ 2 ≤
      (1 / Real.sqrt 2) ^ 2 := by
    rw [inv_sqrt_two_sq]
    linarith
  exact (pow_le_pow_iff_left₀ hnn (by positivity) two_ne_zero).1 hsq

/-! ## Theorem II.25 -/

theorem fullNewtonAlgorithm : FullNewtonAlgorithm := by
  intro m n A b c ε μ0 θ s0 hA hn hε hμ0 hθ hs0 hδ0
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn'
  have hsn0 : 0 < Real.sqrt n := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ13 : θ ≤ 1 / 3 := by
    rw [hθ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hθ1 : θ < 1 := by linarith
  have hθsqn : θ * Real.sqrt n = 1 / 3 := by
    rw [hθ]
    field_simp
  have hθn : θ ^ 2 * n / (1 - θ) ^ 2 ≤ 1 / 4 := by
    have e : θ ^ 2 * (n : ℝ) = (θ * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h23 : 2 / 3 ≤ 1 - θ := by linarith
    have h49 : 4 / 9 ≤ (1 - θ) ^ 2 := by nlinarith
    rw [e, hθsqn, div_le_iff₀ (by nlinarith)]
    nlinarith
  have hmupos : ∀ k, 0 < (dlbIter A b θ s0 μ0 k).2 := fun k => by
    rw [dlbIter_mu]
    exact mul_pos (pow_pos (by linarith) k) hμ0
  have hinv : ∀ k, StrictDualFeasible A c (dlbIter A b θ s0 μ0 k).1 ∧
      proximity A b (dlbIter A b θ s0 μ0 k).2 (dlbIter A b θ s0 μ0 k).1 ≤ 1 / Real.sqrt 2 := by
    intro k
    induction k with
    | zero => exact ⟨hs0, hδ0⟩
    | succ k ih =>
      rw [dlbIter_succ]
      exact step_invariant hA hθ0.le hθ1 hθn (hmupos k) ih.1 ih.2
  -- the count
  have hnμ0 : 0 < (n : ℝ) * μ0 := mul_pos (by linarith) hμ0
  have hJlt := Nat.lt_floor_add_one (3 * Real.sqrt n * Real.log (n * μ0 / ε))
  set J := ⌊3 * Real.sqrt n * Real.log (n * μ0 / ε)⌋₊ with hJ
  have hθJ : Real.log (n * μ0 / ε) < θ * ((J + 1 : ℕ) : ℝ) := by
    have e : Real.log (n * μ0 / ε) =
        θ * (3 * Real.sqrt n * Real.log (n * μ0 / ε)) := by
      rw [show θ * (3 * Real.sqrt n * Real.log (n * μ0 / ε)) =
        3 * (θ * Real.sqrt n) * Real.log (n * μ0 / ε) by ring, hθsqn]
      ring
    rw [e]
    push_cast
    exact mul_lt_mul_of_pos_left hJlt hθ0
  have hJmu : (n : ℝ) * (dlbIter A b θ s0 μ0 (J + 1)).2 < ε := by
    rw [dlbIter_mu]
    have h1 := one_sub_pow_le_exp hθ1.le (J + 1)
    have h2 : Real.exp (-θ * ((J + 1 : ℕ) : ℝ)) < ε / (n * μ0) := by
      have he : ε / (n * μ0) = Real.exp (-Real.log (n * μ0 / ε)) := by
        rw [Real.exp_neg, Real.exp_log (div_pos hnμ0 hε), inv_div]
      rw [he]
      exact Real.exp_lt_exp.2 (by linarith)
    calc (n : ℝ) * ((1 - θ) ^ (J + 1) * μ0) = (1 - θ) ^ (J + 1) * (n * μ0) := by ring
      _ < ε / (n * μ0) * (n * μ0) := mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) hnμ0
      _ = ε := div_mul_cancel₀ _ hnμ0.ne'
  have hP : (n : ℝ) * (dlbIter A b θ s0 μ0 (J + 2)).2 < (1 - θ) * ε := by
    rw [show J + 2 = (J + 1) + 1 by ring, dlbIter_succ]
    simp only [dlbStep]
    rw [show (n : ℝ) * ((1 - θ) * (dlbIter A b θ s0 μ0 (J + 1)).2) =
      (1 - θ) * ((n : ℝ) * (dlbIter A b θ s0 μ0 (J + 1)).2) by ring]
    exact mul_lt_mul_of_pos_left hJmu (by linarith)
  classical
  have hex : ∃ k, (n : ℝ) * (dlbIter A b θ s0 μ0 k).2 < (1 - θ) * ε := ⟨J + 2, hP⟩
  have hK := hinv (Nat.find hex)
  have hδK : proximity A b (dlbIter A b θ s0 μ0 (Nat.find hex)).2
      (dlbIter A b θ s0 μ0 (Nat.find hex)).1 ≤ 1 :=
    hK.2.trans inv_sqrt_two_lt_one.le
  refine ⟨Nat.find hex, fun k hk => not_lt.1 (Nat.find_min hex hk), Nat.find_spec hex,
    Nat.find_min' hex hP, fun k _ => hinv k, ?_, ?_⟩
  · exact (quadraticConvergence A b c _ _ hA (hmupos _) hK.1 hδK).1
  · have hgap := ((dualityGap A b c _ _ hA (hmupos _) hK.1).1 hδK).2
    have hspec := Nat.find_spec hex
    have hnμK : 0 ≤ (n : ℝ) * (dlbIter A b θ s0 μ0 (Nat.find hex)).2 :=
      mul_nonneg (by linarith) (hmupos _).le
    have hprod := mul_le_mul_of_nonneg_left hδK hnμK
    nlinarith

end

end QCertBench.CENTRALPATH
