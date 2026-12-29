import QAlgLib.GKWLOWER.Arith
import QAlgLib.GKWLOWER.Count
import QAlgLib.CTADAPTIVE.Main

/-!
# GKWLOWER: Proposition 4.13 gives Theorem 4.3 (GKW24 p. 26, through Claim 4.11)

Item `GKWLOWER` (`items/GKWLOWER/ITEM.md`, R11). "By Claim 4.11, it suffices to prove the following
Proposition 4.12 and Proposition 4.13 to obtain Theorem 4.2 and Theorem 4.3 respectively" (p. 26).
A circuit `𝒜` that implements `U` to error `ε < 1/6` with `𝒯(𝒜) < ∞` gives, by Claim 4.11 (item
`CTADAPTIVE`), a Clifford circuit with Pauli postselection and `t = ⌊2𝒯(𝒜)⌋` magic states whose
output is at trace distance at most `√(6ε)` from `|ι_U⟩`. Proposition 4.13 at the error `√(6ε)`
then bounds `t`, so `𝒯(𝒜) ≥ t/2`, and `log₂(1/√(6ε)) ≥ ¼ log₂(1/ε)` for `ε ≤ 1/36`. A circuit with
`𝒯(𝒜) = ∞` meets the bound trivially.
-/

namespace QAlgLib.GKWLOWER

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open scoped ENNReal

noncomputable section

/-- The integer part `t` of `2x` for `x < ∞`, with `t ≤ 2x` as real numbers. -/
theorem exists_isFloor {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ∃ t : ℕ, IsFloor t (2 * x) ∧ (t : ℝ) ≤ 2 * x.toReal := by
  have h2x : 2 * x = ENNReal.ofReal (2 * x.toReal) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_toReal hx, ENNReal.ofReal_ofNat]
  have h0 : 0 ≤ 2 * x.toReal := by positivity
  refine ⟨⌊2 * x.toReal⌋₊, ?_, Nat.floor_le h0⟩
  rw [IsFloor, h2x, ← ENNReal.ofReal_natCast]
  refine ⟨ENNReal.ofReal_le_ofReal (Nat.floor_le h0), ?_⟩
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (Nat.lt_floor_add_one _)

/-- **The reduction through Claim 4.11** (GKW24 p. 26; p. 28: "prove Proposition 4.12 and
Proposition 4.13, which, combined with Claim 4.11, complete the proof of Theorem 4.2 and
Theorem 4.3"). Proposition 4.13 with constants `c, ε₁` gives Theorem 4.3 with `c/4` and
`min(ε₁²/6, 1/9)`. -/
theorem reduction_4_11 : Reduction_4_11 := by
  rintro ⟨c, ε₁, hc, hε₁, h⟩
  refine ⟨c / 4, min (ε₁ ^ 2 / 6) (1 / 9), div_pos hc (by norm_num),
    lt_min (div_pos (pow_pos hε₁ 2) (by norm_num)) (by norm_num), ?_⟩
  intro n hn ε hε hεn
  have h4n : (4 : ℝ) ≤ 4 ^ n := by
    calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hεa : (4 : ℝ) ^ n * ε ≤ ε₁ ^ 2 / 6 := hεn.trans (min_le_left _ _)
  have hεb : (4 : ℝ) ^ n * ε ≤ 1 / 9 := hεn.trans (min_le_right _ _)
  have h4ε : 4 * ε ≤ (4 : ℝ) ^ n * ε := mul_le_mul_of_nonneg_right h4n hε.le
  have hε36 : ε ≤ 1 / 36 := by linarith
  have hε6 : ε < 1 / 6 := by linarith
  have hδ : 0 < √(6 * ε) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨U, hU, hP⟩ := h n hn (√(6 * ε)) hδ (pow_mul_sqrt_le hε₁.le hεa)
  refine ⟨U, hU, fun a 𝒜 hH hI => ?_⟩
  rcases eq_or_ne 𝒜.Tworst ⊤ with htop | htop
  · rw [htop]
    exact le_top
  obtain ⟨t, ht, htT⟩ := exists_isFloor htop
  obtain ⟨m, a', 𝒞, φ, -, hφ, hM, hd⟩ := claim_4_11 n a 𝒜 U ε t hH hU hε6 hI ht
  have hd' : traceDist (ketbra φ) (ketbra (choiState U)) ≤ √(6 * ε) := by
    rw [traceDist_symm]
    exact hd
  have key := hP t a' 𝒞 φ hφ hM hd'
  have hsq := sqrt_logb_le hε hε36
  have h2n : 0 ≤ c * 2 ^ n := mul_nonneg hc.le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsq h2n
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  linarith

end

end QAlgLib.GKWLOWER
