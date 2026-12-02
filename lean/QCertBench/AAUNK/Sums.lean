import QCertBench.AAUNK.Eq9

/-!
# AAUNK: BHMT's `T₁ + T₂`

`expected_sum_le` bounds the sum of `lintegral_cost_le` by `qsearchConst c / √a`. With `c₀ = 1 − c/2`,
`p₀ = (1 + c₀)/2` and `M₀ = 1/(c₀√a)` (BHMT print `1/(2c₀√a)`; see `items/AAUNK/ITEM.md`, R4), let
`l₀` be the first round with `c^(l₀+1) ≥ M₀`:
* before `l₀` (BHMT's `T₁`), the terms are at most `5 c^(l+1)`, and they sum to at most
  `5 c^(l₀+1)/(c − 1)`;
* from `l₀` on (BHMT's `T₂`), each round fails with probability at most `p₀`, so the terms sum to
  at most `5 c^(l₀+1) ∑_m (c p₀)^m = 5 c^(l₀+1)/c₀²`, as `c p₀ = 1 − c₀²`;
* and `c^(l₀+1) ≤ c M₀`.
-/

namespace QCertBench.AAUNK

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix
open scoped ENNReal

noncomputable section

variable {n : ℕ}

lemma sum_pow_succ_le {c : ℝ} (hc : 1 < c) (L : ℕ) :
    ∑ l ∈ Finset.range L, c ^ (l + 1) ≤ c ^ (L + 1) / (c - 1) := by
  have hc1 : 0 < c - 1 := by linarith
  induction L with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have : c ^ (L + 1) / (c - 1) + c ^ (L + 1) = c ^ (L + 1 + 1) / (c - 1) := by
      field_simp
      ring
    linarith

/-- The sum of `T₁` and `T₂`, for any `g` that is at most `1` and decays as `p^m` after `l₀`. -/
theorem tsum_le_of_split {c p : ℝ} (hc : 1 < c) (hp : 0 ≤ p) (hcp : c * p < 1) (g : ℕ → ℝ≥0∞)
    (l₀ : ℕ) (hg1 : ∀ l, g l ≤ 1) (hg2 : ∀ m, g (m + l₀) ≤ ENNReal.ofReal (p ^ m)) :
    ∑' l, g l * ENNReal.ofReal (5 * c ^ (l + 1)) ≤
      ENNReal.ofReal (5 * c ^ (l₀ + 1) * (1 / (c - 1) + 1 / (1 - c * p))) := by
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < c - 1 := by linarith
  have hq : 0 < 1 - c * p := by linarith
  have hcp0 : 0 ≤ c * p := by positivity
  have hX : 0 < 5 * c ^ (l₀ + 1) := by positivity
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := l₀)]
  have h1 : ∑ l ∈ Finset.range l₀, g l * ENNReal.ofReal (5 * c ^ (l + 1)) ≤
      ENNReal.ofReal (5 * c ^ (l₀ + 1) * (1 / (c - 1))) := by
    calc ∑ l ∈ Finset.range l₀, g l * ENNReal.ofReal (5 * c ^ (l + 1))
        ≤ ∑ l ∈ Finset.range l₀, ENNReal.ofReal (5 * c ^ (l + 1)) :=
          Finset.sum_le_sum fun l _ => mul_le_of_le_one_left' (hg1 l)
      _ = ENNReal.ofReal (∑ l ∈ Finset.range l₀, 5 * c ^ (l + 1)) :=
          (ENNReal.ofReal_sum_of_nonneg fun l _ => by positivity).symm
      _ ≤ ENNReal.ofReal (5 * c ^ (l₀ + 1) * (1 / (c - 1))) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.mul_sum]
          have := sum_pow_succ_le hc l₀
          calc 5 * ∑ l ∈ Finset.range l₀, c ^ (l + 1) ≤ 5 * (c ^ (l₀ + 1) / (c - 1)) := by
                linarith
            _ = 5 * c ^ (l₀ + 1) * (1 / (c - 1)) := by ring
  have h2 : ∑' m, g (m + l₀) * ENNReal.ofReal (5 * c ^ (m + l₀ + 1)) ≤
      ENNReal.ofReal (5 * c ^ (l₀ + 1) * (1 / (1 - c * p))) := by
    have hsum : Summable fun m : ℕ => 5 * c ^ (l₀ + 1) * (c * p) ^ m :=
      (summable_geometric_of_lt_one hcp0 hcp).mul_left _
    calc ∑' m, g (m + l₀) * ENNReal.ofReal (5 * c ^ (m + l₀ + 1))
        ≤ ∑' m, ENNReal.ofReal (5 * c ^ (l₀ + 1) * (c * p) ^ m) := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          refine (mul_le_mul_left (hg2 m) _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_mul (pow_nonneg hp m), mul_pow]
          congr 1
          ring
      _ = ENNReal.ofReal (∑' m : ℕ, 5 * c ^ (l₀ + 1) * (c * p) ^ m) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum).symm
      _ = ENNReal.ofReal (5 * c ^ (l₀ + 1) * (1 / (1 - c * p))) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hcp0 hcp, one_div]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]

lemma rangeSize_add_three_le {c : ℝ} (hc : 1 < c) (l : ℕ) :
    (rangeSize c l : ℝ≥0∞) + 3 ≤ ENNReal.ofReal (5 * c ^ (l + 1)) := by
  have hc0 : 0 ≤ c := by linarith
  have h1 : (1 : ℝ) ≤ c ^ (l + 1) := one_le_pow₀ hc.le
  have h2 : (rangeSize c l : ℝ) < c ^ (l + 1) + 1 := Nat.ceil_lt_add_one (pow_nonneg hc0 _)
  have h3 : (rangeSize c l : ℝ≥0∞) + 3 = ENNReal.ofReal ((rangeSize c l : ℝ) + 3) := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  rw [h3]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The bound on the sum of `lintegral_cost_le`.** -/
theorem expected_sum_le {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c < 2) (ha0 : 0 < goodProb χ (act U (ket 0))) :
    ∑' l : ℕ, (∏ i ∈ Finset.range l, ENNReal.ofReal (failProb U χ (rangeSize c i))) *
        ((rangeSize c l : ℝ≥0∞) + 3) ≤
      ENNReal.ofReal (qsearchConst c / Real.sqrt (goodProb χ (act U (ket 0)))) := by
  set a := goodProb χ (act U (ket 0)) with ha
  have ha1 : a ≤ 1 := goodProb_le_one (norm_act_ket_zero hU) χ
  have hroot : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hroot1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha1
  set c₀ := 1 - c / 2 with hc₀
  have hc₀0 : 0 < c₀ := by rw [hc₀]; linarith
  have hc₀1 : c₀ < 1 / 2 := by rw [hc₀]; linarith
  have hc0 : 0 < c := by linarith
  have hc1' : 0 < c - 1 := by linarith
  set p := (1 + c₀) / 2 with hp
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  have hcp : c * p = 1 - c₀ ^ 2 := by
    rw [hp, hc₀]
    ring
  have hcp1 : c * p < 1 := by
    rw [hcp]
    have := pow_pos hc₀0 2
    linarith
  set M₀ := 1 / (c₀ * Real.sqrt a) with hM₀
  have hprod_pos : 0 < c₀ * Real.sqrt a := mul_pos hc₀0 hroot
  have hM₀1 : 1 ≤ M₀ := by
    rw [hM₀, le_div_iff₀ hprod_pos, one_mul]
    nlinarith
  have hex : ∃ l : ℕ, M₀ ≤ c ^ (l + 1) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M₀ hc1
    exact ⟨k, hk.le.trans (pow_le_pow_right₀ hc1.le (Nat.le_succ k))⟩
  classical
  set l₀ := Nat.find hex with hl₀
  have hl₀spec : M₀ ≤ c ^ (l₀ + 1) := Nat.find_spec hex
  have hX : c ^ (l₀ + 1) ≤ c * M₀ := by
    rcases Nat.eq_zero_or_pos l₀ with h0 | hpos
    · rw [h0, zero_add, pow_one]
      nlinarith
    · have hmin : ¬ M₀ ≤ c ^ (l₀ - 1 + 1) := Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)
      rw [not_le, Nat.sub_add_cancel hpos] at hmin
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left hmin.le hc0.le
  set g : ℕ → ℝ≥0∞ := fun l =>
    ∏ i ∈ Finset.range l, ENNReal.ofReal (failProb U χ (rangeSize c i)) with hg
  have hf1 : ∀ i, ENNReal.ofReal (failProb U χ (rangeSize c i)) ≤ 1 := fun i =>
    ENNReal.ofReal_le_one.2 (failProb_le_one hU χ (rangeSize_pos hc1 i))
  have hg1 : ∀ l, g l ≤ 1 := fun l => Finset.prod_le_one fun i _ => hf1 i
  have hfp : ∀ m : ℕ, ENNReal.ofReal (failProb U χ (rangeSize c (m + l₀))) ≤ ENNReal.ofReal p := by
    intro m
    refine ENNReal.ofReal_le_ofReal (failProb_le hU χ ha0 hc₀0 (rangeSize_pos hc1 _) ?_)
    have h1 : c ^ (l₀ + 1) ≤ c ^ (m + l₀ + 1) := pow_le_pow_right₀ hc1.le (by omega)
    have h2 : c ^ (m + l₀ + 1) ≤ (rangeSize c (m + l₀) : ℝ) := Nat.le_ceil _
    exact hl₀spec.trans (h1.trans h2)
  have hg2 : ∀ m, g (m + l₀) ≤ ENNReal.ofReal (p ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [zero_add, pow_zero, ENNReal.ofReal_one]
      exact hg1 l₀
    | succ m ih =>
      have hrw : g (m + 1 + l₀) = g (m + l₀) * ENNReal.ofReal (failProb U χ (rangeSize c (m + l₀))) := by
        rw [hg, show m + 1 + l₀ = m + l₀ + 1 by omega]
        exact Finset.prod_range_succ _ _
      rw [hrw, pow_succ, ENNReal.ofReal_mul (pow_nonneg hp0 m)]
      exact mul_le_mul' ih (hfp m)
  calc ∑' l : ℕ, g l * ((rangeSize c l : ℝ≥0∞) + 3)
      ≤ ∑' l : ℕ, g l * ENNReal.ofReal (5 * c ^ (l + 1)) :=
        ENNReal.tsum_le_tsum fun l => mul_le_mul_right (rangeSize_add_three_le hc1 l) _
    _ ≤ ENNReal.ofReal (5 * c ^ (l₀ + 1) * (1 / (c - 1) + 1 / (1 - c * p))) :=
        tsum_le_of_split hc1 hp0 hcp1 g l₀ hg1 hg2
    _ ≤ ENNReal.ofReal (qsearchConst c / Real.sqrt a) := by
        apply ENNReal.ofReal_le_ofReal
        have hsum : 0 ≤ 1 / (c - 1) + 1 / (1 - c * p) := by
          have : 0 < 1 - c * p := by linarith
          positivity
        have heq : qsearchConst c / Real.sqrt a =
            5 * (c * M₀) * (1 / (c - 1) + 1 / (1 - c * p)) := by
          have h1cp : 1 - c * p = c₀ ^ 2 := by rw [hcp]; ring
          rw [h1cp, qsearchConst, ← hc₀, hM₀]
          field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_right (by linarith) hsum

end

end QCertBench.AAUNK
