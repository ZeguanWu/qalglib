import QAlgLib.GKWLOWER.Reduction
import QAlgLib.GKWPACK.Main

/-!
# GKWLOWER: the claims of the statement

Item `GKWLOWER` (`items/GKWLOWER/ITEM.md`). Proofs of the three claims of `Statement`:

* `reduction_4_11` (`Reduction.lean`): Proposition 4.13 gives Theorem 4.3, through Claim 4.11. It
  uses no condition.
* `counting_4_13`: the counting argument of the proof of Proposition 4.13 (GKW24 p. 28), with the
  number of Clifford unitaries, `CliffordCount`, as its condition. **A local result under an extra
  condition, not Proposition 4.13**: `CliffordCount` is not proved.
* `theorem_4_3_of_cliffordCount`: the two together. **A local result under an extra condition, not
  Theorem 4.3.**

The target, `Theorem_4_3_restricted`, is not proved: it would need `CliffordCount`, which the source
asserts without proof and whose use is the owner's decision (`AGENTS.md` §2 rule 4).

The counting (R10): take Fact 4.16 (item `GKWPACK`, restricted range) at the error `3ε`, giving
`N ≥ (1/(3ε))^{c₁ 4^n}` unitaries whose Choi states are pairwise at trace distance at least `3ε`.
If each had a circuit with fewer than `T = ⌈c 2^n √(log₂(1/ε))⌉` magic states, the canonical forms of
Lemma 4.8 (item `GKWCOUNT`) would separate them (`card_le_of_bad`), so `N` would be at most the
number of canonical forms, `2^{T + c₀(2n+T)² + (1+2(2n+T))T}` (`card_code_le`), which is smaller
for `c² = c₁/(8(2 + c₀))` and `log₂(1/ε) > 4 + (26 + 24c₀)/c₁` (`count_arith`).
-/

namespace QAlgLib.GKWLOWER

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE
open QAlgLib.PAULI (UOp cliffordGroup)

noncomputable section

/-- **The counting argument of Proposition 4.13** (GKW24 p. 28), with `CliffordCount` as its
condition. A local result under an extra condition, not Proposition 4.13: `CliffordCount` is not
proved. With `CliffordCount`'s constant `c₀` and the constants `c₁, ε₀` of Fact 4.16, the constants
are `c = √(c₁/(8(2 + c₀)))` and `ε₁ = min(1/3, 2ε₀/3, 2^{−(4 + (26 + 24c₀)/c₁)})`. -/
theorem counting_4_13 : Counting_4_13 := by
  rintro ⟨c0, hc0, hCC⟩
  choose S hScard hScover using hCC
  obtain ⟨c₁, c₂, ε₀, hc₁, -, hε₀, hF⟩ := GKWPACK.fact_4_16_restricted
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ, L0 = (4 * c₁ + 26 + 24 * c0) / c₁ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √(c₁ / (8 * (2 + c0))) := ⟨_, rfl⟩
  have hL0pos : 0 < L0 := by
    rw [hL0]
    positivity
  have hc_pos : 0 < c := by
    rw [hc]
    exact Real.sqrt_pos.2 (by positivity)
  have hcc : c ^ 2 * (8 * (2 + c0)) = c₁ := by
    rw [hc, Real.sq_sqrt (show (0 : ℝ) ≤ c₁ / (8 * (2 + c0)) by positivity)]
    exact div_mul_cancel₀ c₁ (by positivity)
  refine ⟨c, min (min (1 / 3) (2 * ε₀ / 3)) ((2 : ℝ) ^ (-L0)), hc_pos,
    lt_min (lt_min (by norm_num) (by linarith)) (Real.rpow_pos_of_pos two_pos _), ?_⟩
  intro n hn ε hε hεn
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  have h2ε : 2 * ε ≤ (2 : ℝ) ^ n * ε := mul_le_mul_of_nonneg_right h2n hε.le
  have hε1 : (2 : ℝ) ^ n * ε ≤ 1 / 3 := hεn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : (2 : ℝ) ^ n * ε ≤ 2 * ε₀ / 3 :=
    hεn.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : (2 : ℝ) ^ n * ε ≤ (2 : ℝ) ^ (-L0) := hεn.trans (min_le_right _ _)
  have h3ε0 : 3 * ε ≤ ε₀ := by linarith
  have h3εn : 3 * ε ≤ ((2 : ℝ) ^ n)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith
  -- `log₂(1/ε) > L0`
  have hL : L0 < Real.logb 2 (1 / ε) := by
    have hpos : (0 : ℝ) < 2 ^ L0 := Real.rpow_pos_of_pos two_pos L0
    have hεL : ε < ((2 : ℝ) ^ L0)⁻¹ := by
      rw [← Real.rpow_neg zero_le_two]
      linarith
    have h1 : (2 : ℝ) ^ L0 < 1 / ε := (lt_one_div hpos hε).2 (by rwa [one_div])
    have h2 := Real.logb_lt_logb one_lt_two hpos h1
    rwa [Real.logb_rpow two_pos (by norm_num)] at h2
  -- the packing of Fact 4.16 at the error `3ε`
  obtain ⟨N, hNlow, -, U, hU, hsep⟩ := hF n hn (3 * ε) (by positivity) h3ε0 h3εn
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈c * 2 ^ n * √(Real.logb 2 (1 / ε))⌉₊ := ⟨_, rfl⟩
  by_contra hcon
  have hbad : ∀ j : Fin N, ∃ (t a : ℕ) (𝒞 : PostCircuit (n + n + t + a)) (φ : State (n + n)),
      ‖φ‖ = 1 ∧ 𝒞.Maps (ket 0) φ ∧ traceDist (ketbra φ) (ketbra (choiState (U j))) ≤ ε ∧
        t < T := by
    intro j
    by_contra hj
    apply hcon
    refine ⟨U j, hU j, fun t a 𝒞 φ hφ hM hd => ?_⟩
    by_contra ht
    rw [not_le] at ht
    exact hj ⟨t, a, 𝒞, φ, hφ, hM, hd, by rw [hT]; exact Nat.lt_ceil.2 ht⟩
  have hcard := card_le_of_bad S hScover (fun j => ketbra (choiState (U j))) hε hsep hbad
  have hup := card_code_le hc0.le S hScard n T
  have hchain : (1 / (3 * ε)) ^ (c₁ * (4 : ℝ) ^ n) ≤
      (2 : ℝ) ^ ((T : ℝ) + c0 * (2 * n + T : ℝ) ^ 2 + (1 + 2 * (2 * n + T : ℝ)) * T) :=
    hNlow.trans ((Nat.cast_le.2 hcard).trans hup)
  have hlog := log_step hc₁ hε hchain
  have hB : 0 ≤ c * 2 ^ n * √(Real.logb 2 (1 / ε)) :=
    mul_nonneg (mul_nonneg hc_pos.le (by positivity)) (Real.sqrt_nonneg _)
  have hTle : (T : ℝ) ≤ c * 2 ^ n * √(Real.logb 2 (1 / ε)) + 1 := by
    rw [hT]
    exact (Nat.ceil_lt_add_one hB).le
  have hn2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  have key := count_arith hc0.le hc_pos.le hcc (one_le_two.trans h2n) (Nat.cast_nonneg n) hn2
    (hL0pos.le.trans hL.le) (Nat.cast_nonneg T) hTle rfl hlog
  have hL' : 4 * c₁ + 26 + 24 * c0 < c₁ * Real.logb 2 (1 / ε) := by
    rw [hL0, div_lt_iff₀ hc₁] at hL
    linarith
  linarith

/-- **Theorem 4.3 under the condition `CliffordCount`.** A local result under an extra condition,
not Theorem 4.3: `CliffordCount` is not proved. -/
theorem theorem_4_3_of_cliffordCount : Theorem_4_3_of_CliffordCount :=
  fun h => reduction_4_11 (counting_4_13 h)

/-- **The claims that item `GKWLOWER` proves**: the reduction through Claim 4.11, and the two local
results under the extra condition `CliffordCount`. The target, `Theorem_4_3_restricted`, is not among
them. -/
theorem statement : Statement :=
  ⟨reduction_4_11, counting_4_13, theorem_4_3_of_cliffordCount⟩

end

end QAlgLib.GKWLOWER
