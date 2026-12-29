import QAlgLib.GKWLOWER2.Statement
import QAlgLib.GKWLOWER.Sanity

/-!
# GKWLOWER2: sanity checks

1. **The range of `ε`** is not empty for any `ε₀ > 0`, and whatever the constants it is not contained
   in item `GKWLOWER`'s: `ε = ε₀` is in the new range for every `n`, and outside `2^n ε ≤ ε₁` and
   `4^n ε ≤ ε₁` for a large enough `n` (`range_nonempty`, `range_not_contained`).
2. **The hypotheses of both claims hold together**, for every `n`, every `a` (Theorem 4.3) and every
   `ε ≥ 0`, so for the whole range `0 < ε ≤ ε₀`; they are met with the identity as the unitary
   (`theorem_4_3_hyps`, `proposition_4_13_hyps`, item `GKWLOWER`'s checks, which have no condition on
   `ε` and `n`).
3. **The conclusions are not trivial**: both fail for the circuits of check 2, for every `c > 0` and
   `0 < ε < 1` (`theorem_4_3_conclusion_fails_at_one`, `proposition_4_13_conclusion_fails_at_zero`).
   So the unitary that the claims assert is not the identity.
4. **The new claims extend item `GKWLOWER`'s**: each implies the restricted claim, with the same
   constants (`restricted_of_theorem_4_3`, `restricted_of_proposition_4_13`).
5. **A fixed error**: `Theorem_4_3` gives one `ε` and one `c' > 0` such that for every `n ≥ 1` some
   `n`-qubit unitary needs at least `c' 2^n` expected T gates at error `ε` (`bound_at_fixed_error`).
   The range `4^n ε ≤ ε₁` gives no bound at one fixed `ε` for large `n`. (The introduction of the
   source, "We can prove an `Ω̃(2^n)` T-count lower bound (see Theorem 4.3 for details)", pp. 6–7,
   names no `ε`.)

Not shown here: the flagged result itself (that is the flag; item `GKWPACK2`'s sanity checks show
only that its premise can hold), and that some circuit implements the unitary that the claims
assert (the universality of Clifford+T in the diamond norm; `items/GKWLOWER2/ITEM.md`, the
checklist's row on this file).
-/

namespace QAlgLib.GKWLOWER2

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open scoped ENNReal

noncomputable section

/-! ## 1. The range -/

/-- For every `ε₀ > 0` the range of `ε` is not empty; it does not depend on `n`. -/
theorem range_nonempty {ε₀ : ℝ} (h₀ : 0 < ε₀) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ :=
  ⟨ε₀, h₀, le_rfl⟩

/-- For any constants `ε₀ > 0` and `ε₁`, some `n ≥ 1` has `ε = ε₀` outside the ranges `2^n ε ≤ ε₁`
and `4^n ε ≤ ε₁` of item `GKWLOWER`. -/
theorem range_not_contained {ε₀ : ℝ} (h₀ : 0 < ε₀) (ε₁ : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ ¬ (2 : ℝ) ^ n * ε₀ ≤ ε₁ ∧ ¬ (4 : ℝ) ^ n * ε₀ ≤ ε₁ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ε₁ / ε₀) (one_lt_two : (1 : ℝ) < 2)
  have h2 : ε₁ < (2 : ℝ) ^ (n + 1) * ε₀ := by
    have h := (div_lt_iff₀ h₀).1 hn
    have hle : (2 : ℝ) ^ n * ε₀ ≤ (2 : ℝ) ^ (n + 1) * ε₀ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two n.le_succ) h₀.le
    exact h.trans_le hle
  have h4 : (2 : ℝ) ^ (n + 1) * ε₀ ≤ (4 : ℝ) ^ (n + 1) * ε₀ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two (by norm_num) _) h₀.le
  exact ⟨n + 1, Nat.le_add_left 1 n, not_le.2 h2, not_le.2 (h2.trans_le h4)⟩

/-! ## 2. The hypotheses hold together -/

/-- **The hypotheses of Theorem 4.3 hold together**, for every `n`, `a` and `ε ≥ 0`: the circuit with
no gate and no measurement ends with probability one and implements the identity, a unitary. -/
theorem theorem_4_3_hyps (n a : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ ∧ (ofProgram ([] : Program (n + a))).Halts ∧
      (ofProgram ([] : Program (n + a))).Implements 1 ε :=
  GKWLOWER.theorem_4_3_hyps n a hε

/-- **The hypotheses of Proposition 4.13 hold together**, with `t = 0` and `U = I`, for every `n` and
every `ε ≥ 0`. -/
theorem proposition_4_13_hyps (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (a : ℕ) (𝒞 : PostCircuit (n + n + 0 + a)) (φ : State (n + n)),
      ‖φ‖ = 1 ∧ 𝒞.Maps (ket 0) φ ∧ traceDist (ketbra φ) (ketbra (choiState (1 : Op n))) ≤ ε :=
  GKWLOWER.proposition_4_13_hyps n hε

/-! ## 3. The conclusions are not trivial -/

/-- The circuit of `theorem_4_3_hyps` has `𝒯 = 0 < c · 2^n · √(log₂(1/ε))`. -/
theorem theorem_4_3_conclusion_fails_at_one (n a : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hε1 : ε < 1) :
    ¬ ENNReal.ofReal (c * 2 ^ n * √(Real.logb 2 (1 / ε))) ≤
      (ofProgram ([] : Program (n + a))).Tworst :=
  GKWLOWER.theorem_4_3_conclusion_fails_at_one n a hc hε hε1

/-- The conclusion of Proposition 4.13 fails for `t = 0`, the circuit of `proposition_4_13_hyps`. -/
theorem proposition_4_13_conclusion_fails_at_zero (n : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hε1 : ε < 1) : ¬ c * 2 ^ n * √(Real.logb 2 (1 / ε)) ≤ ((0 : ℕ) : ℝ) :=
  GKWLOWER.proposition_4_13_conclusion_fails_at_zero n hc hε hε1

/-! ## 4. The new claims extend item `GKWLOWER`'s -/

/-- `ε ≤ b^n ε` for `b ≥ 1`: with the same constant, the ranges of item `GKWLOWER` lie inside the
new one. -/
lemma le_of_pow_mul_le {b ε ε₀ : ℝ} {n : ℕ} (hb : 1 ≤ b) (hε : 0 < ε) (h : b ^ n * ε ≤ ε₀) :
    ε ≤ ε₀ :=
  (le_mul_of_one_le_left hε.le (one_le_pow₀ hb)).trans h

/-- `Theorem_4_3` gives item `GKWLOWER`'s `Theorem_4_3_restricted`, with the same constants. -/
theorem restricted_of_theorem_4_3 (h : Theorem_4_3) : GKWLOWER.Theorem_4_3_restricted := by
  obtain ⟨c, ε₀, hc, h₀, h⟩ := h
  exact ⟨c, ε₀, hc, h₀, fun n hn ε hε hεn =>
    h n hn ε hε (le_of_pow_mul_le (by norm_num) hε hεn)⟩

/-- `Proposition_4_13` gives item `GKWLOWER`'s `Proposition_4_13_restricted`, with the same
constants. -/
theorem restricted_of_proposition_4_13 (h : Proposition_4_13) :
    GKWLOWER.Proposition_4_13_restricted := by
  obtain ⟨c, ε₀, hc, h₀, h⟩ := h
  exact ⟨c, ε₀, hc, h₀, fun n hn ε hε hεn =>
    h n hn ε hε (le_of_pow_mul_le one_le_two hε hεn)⟩

/-! ## 5. A fixed error -/

/-- **At one fixed error, `Ω(2^n)` expected T gates for every `n`**, from `Theorem_4_3` at
`ε = min(ε₀, 1/2)`, where `log₂(1/ε) ≥ 1`. -/
theorem bound_at_fixed_error (h : Theorem_4_3) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ U : Op n, U ∈ unitaryGroup (Qubits n) ℂ ∧
        ∀ (a : ℕ) (𝒜 : AdaptiveCircuit n a), 𝒜.Halts → 𝒜.Implements U ε →
          ENNReal.ofReal (c * 2 ^ n) ≤ 𝒜.Tworst := by
  obtain ⟨c, ε₀, hc, h₀, h⟩ := h
  have hε : 0 < min ε₀ (1 / 2) := lt_min h₀ (by norm_num)
  refine ⟨c, min ε₀ (1 / 2), hc, hε, fun n hn => ?_⟩
  obtain ⟨U, hU, hA⟩ := h n hn _ hε (min_le_left _ _)
  refine ⟨U, hU, fun a 𝒜 hH hI => le_trans (ENNReal.ofReal_le_ofReal ?_) (hA a 𝒜 hH hI)⟩
  have h2 : (2 : ℝ) ≤ 1 / min ε₀ (1 / 2) := by
    rw [le_div_iff₀ hε]
    linarith [min_le_right ε₀ (1 / 2 : ℝ)]
  have hlog : 1 ≤ Real.logb 2 (1 / min ε₀ (1 / 2)) := by
    have h3 := Real.logb_le_logb_of_le one_lt_two two_pos h2
    rwa [Real.logb_self_eq_one one_lt_two] at h3
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.2 hlog)

end

end QAlgLib.GKWLOWER2
