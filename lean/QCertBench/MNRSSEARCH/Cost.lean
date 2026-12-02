import QCertBench.MNRSSEARCH.Search
import QCertBench.SZEGEDYSPEC.Main

/-!
# MNRSSEARCH: MNRS Theorem 7, cost (p. 11)

* `two_pow_sBits_le`: `2^s ≤ 8/√δ` for `s = ⌈log₂(2π/Δ(P))⌉`: item SZEGEDYSPEC's `Δ(P) ≥ 2√δ` on at
  least two states; a one-state chain has `Δ(P) = 0` and `s = 0` (`phaseGap_card_one`).
* `kBits_le`: `k = ⌈log₂ T⌉ + 5 ≤ 6 log₂(2/√ε)` for `T ≤ 1/√ε`.
* `cost7_of`: the claim `Cost7` with `K = 385`, from the claim `Calls`: one set-up and
  `1 + 8Tk(2^s − 1)` update calls, `T` check calls, five rounds of step 1 and a final test.
-/

namespace QCertBench.MNRSSEARCH

open QCertBench.CIRCUIT QCertBench.Query Matrix
open QCertBench.SZEGEDYSPEC (phaseGap)

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A one-state chain has no singular value `cos θ` with `θ ∈ (0, π/2]`, so `Δ(P) = 0`. -/
lemma phaseGap_card_one {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    (h1 : Fintype.card X = 1) : phaseGap P = 0 := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h1
  have hPxx : P x x = 1 := by
    have := congrFun (mem_rowStochastic.1 hP).2 x
    simp only [Matrix.mulVec, dotProduct] at this
    rw [Fintype.sum_eq_single x fun y hy => absurd (hx y) hy] at this
    simpa using this
  have hD : SZEGEDYSPEC.halfDiscr P = 1 := by
    ext i j
    rw [hx i, hx j, SZEGEDYSPEC.halfDiscr, Matrix.of_apply, hPxx, mul_one, Real.sqrt_one,
      Matrix.one_apply_eq, Complex.ofReal_one]
  have hempty : {θ : ℝ | θ ∈ Set.Ioc 0 (Real.pi / 2) ∧
      SZEGEDYSPEC.IsSingularValue (SZEGEDYSPEC.halfDiscr P) (Real.cos θ)} = ∅ := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hθ hsv
    rw [hD] at hsv
    obtain ⟨hnn, hev⟩ := hsv
    rw [conjTranspose_one, one_mul, Matrix.toLin'_one] at hev
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have hv1 := hv.apply_eq_smul
    have hv0 := hv.2
    rw [LinearMap.id_apply] at hv1
    have hc : ((Real.cos θ : ℂ) ^ 2) = 1 := by
      by_contra hne
      apply hv0
      have : ((1 : ℂ) - (Real.cos θ : ℂ) ^ 2) • v = 0 := by
        rw [sub_smul, one_smul, ← hv1, sub_self]
      exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))
    have hc' : Real.cos θ ^ 2 = 1 := by exact_mod_cast hc
    have hlt : Real.cos θ < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
        (hθ.2.trans (by linarith [Real.pi_pos])) hθ.1
      rwa [Real.cos_zero] at this
    nlinarith [hnn]
  rw [phaseGap, hempty, Real.sInf_empty, mul_zero]

/-- **`2^s ≤ 8/√δ`.** -/
lemma two_pow_sBits_le {P : Matrix X X ℝ} {π : X → ℝ} {δ ε : ℝ} {M : Finset X}
    (hch : MARKOV.ChainHyps P π δ ε M) :
    (2 : ℝ) ^ APPROXREFL.sBits (phaseGap P) ≤ 8 * (1 / Real.sqrt δ) := by
  have hδ0 := hch.δ_pos
  have hδ1 : δ ≤ 1 := hch.δ_le.trans (MARKOV.eigGap_le_one P)
  have hD1 : 1 ≤ 1 / Real.sqrt δ := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hδ0), one_mul]
    exact Real.sqrt_le_one.2 hδ1
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hch.stationary.sum_eq_one
    simp at this
  by_cases h2 : 2 ≤ Fintype.card X
  · have hgap := (SZEGEDYSPEC.phaseGapBound X P π hch.stochastic hch.ergodic hch.stationary
      hch.reversible (by omega)).2
    have hsq : Real.sqrt δ ≤ Real.sqrt (MARKOV.eigGap P) := Real.sqrt_le_sqrt hch.δ_le
    have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ0
    have hΔ : 2 * Real.sqrt δ ≤ phaseGap P := by linarith
    have hΔ0 : 0 < phaseGap P := by linarith
    set y := Real.logb 2 (2 * Real.pi / phaseGap P) with hy
    have hratio : 2 * Real.pi / phaseGap P ≤ Real.pi * (1 / Real.sqrt δ) := by
      rw [div_le_iff₀ hΔ0, mul_one_div, mul_comm]
      rw [div_mul_eq_mul_div, le_div_iff₀ hsδ]
      nlinarith [Real.pi_pos]
    by_cases hy0 : y ≤ 0
    · rw [APPROXREFL.sBits, ← hy, Nat.ceil_eq_zero.2 hy0, pow_zero]
      linarith
    · push Not at hy0
      have hs : (APPROXREFL.sBits (phaseGap P) : ℝ) < y + 1 := by
        rw [APPROXREFL.sBits, ← hy]
        exact Nat.ceil_lt_add_one hy0.le
      have hpos : 0 < 2 * Real.pi / phaseGap P := by positivity
      calc (2 : ℝ) ^ APPROXREFL.sBits (phaseGap P)
          = (2 : ℝ) ^ ((APPROXREFL.sBits (phaseGap P) : ℕ) : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ (y + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.le
        _ = 2 * (2 * Real.pi / phaseGap P) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, hy, Real.rpow_logb (by norm_num)
            (by norm_num) hpos, mul_comm]
        _ ≤ 2 * (Real.pi * (1 / Real.sqrt δ)) := by linarith
        _ ≤ 8 * (1 / Real.sqrt δ) := by nlinarith [Real.pi_le_four]
  · have h1 : Fintype.card X = 1 := by
      have := Fintype.card_pos (α := X)
      omega
    rw [phaseGap_card_one hch.stochastic h1, APPROXREFL.sBits, div_zero, Real.logb_zero,
      Nat.ceil_zero, pow_zero]
    linarith

/-- **`k ≤ 6 log₂(2/√ε)`** for `T ≤ 1/√ε`. -/
lemma kBits_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {T : ℕ} (hT : (T : ℝ) ≤ 1 / Real.sqrt ε) :
    (kBits T : ℝ) ≤ 6 * Real.logb 2 (2 / Real.sqrt ε) := by
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hE1 : 1 ≤ 1 / Real.sqrt ε := by
    rw [le_div_iff₀ hsε, one_mul]
    exact Real.sqrt_le_one.2 hε1
  have hL : Real.logb 2 (2 / Real.sqrt ε) = 1 + Real.logb 2 (1 / Real.sqrt ε) := by
    rw [show 2 / Real.sqrt ε = 2 * (1 / Real.sqrt ε) by ring,
      Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  have hLE : 0 ≤ Real.logb 2 (1 / Real.sqrt ε) :=
    Real.logb_nonneg (by norm_num) hE1
  have hclog : (Nat.clog 2 T : ℝ) ≤ Real.logb 2 (2 / Real.sqrt ε) := by
    by_cases hT1 : T ≤ 1
    · rw [Nat.clog_of_right_le_one hT1, Nat.cast_zero, hL]
      linarith
    · push Not at hT1
      have hlt := Nat.pow_pred_clog_lt_self one_lt_two hT1
      have hpos : 0 < Nat.clog 2 T := Nat.clog_pos one_lt_two hT1
      have h1 : ((Nat.clog 2 T).pred : ℝ) < Real.logb 2 T := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]
        exact_mod_cast hlt
      have h2 : Real.logb 2 T ≤ Real.logb 2 (1 / Real.sqrt ε) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hT
      have h3 : (Nat.clog 2 T : ℝ) = ((Nat.clog 2 T).pred : ℝ) + 1 := by
        rw [← Nat.cast_succ, Nat.succ_pred_eq_of_pos hpos]
      rw [h3, hL]
      linarith
  have hL1 : 1 ≤ Real.logb 2 (2 / Real.sqrt ε) := by rw [hL]; linarith
  rw [kBits]
  push_cast
  linarith

/-- **MNRS Theorem 7, cost**, given item APPROXREFL's `Calls`: `K = 385`. -/
theorem cost7_of (hCalls : APPROXREFL.Calls) : Cost7 := by
  refine ⟨385, by norm_num, ?_⟩
  intro X _ _ P π δ ε M hch r S U C hS hU hC j T hT
  have hε0 := hch.ε_pos
  have hε1 := hch.ε_le
  have hδ0 := hch.δ_pos
  have hδ1 : δ ≤ 1 := hch.δ_le.trans (MARKOV.eigGap_le_one P)
  set E := 1 / Real.sqrt ε with hE
  set D := 1 / Real.sqrt δ with hD
  set L := Real.logb 2 (2 / Real.sqrt ε) with hL
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have hE1 : 1 ≤ E := by
    rw [hE, le_div_iff₀ hsε, one_mul]
    exact Real.sqrt_le_one.2 hε1
  have hD1 : 1 ≤ D := by
    rw [hD, le_div_iff₀ (Real.sqrt_pos.2 hδ0), one_mul]
    exact Real.sqrt_le_one.2 hδ1
  have hT' : (T : ℝ) ≤ E := by
    have h1 : T ≤ ⌊1 / Real.sqrt ε⌋₊ := by rw [tCount] at hT; omega
    exact (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))
  have hk := kBits_le hε0 hε1 hT'
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one,
      le_div_iff₀ hsε]
    nlinarith [Real.sqrt_le_one.2 hε1]
  set s := APPROXREFL.sBits (phaseGap P) with hs
  have h2s := two_pow_sBits_le hch
  obtain ⟨c1, c2, c3, -⟩ := calls_claim hCalls T (kBits T) s r
  have hupd : (updates (searchProg T (kBits T) s r) : ℝ) ≤ 385 * (E * (D * L)) := by
    rw [c2]
    have hle : 1 + 8 * T * (kBits T * (2 ^ s - 1)) ≤ 1 + 8 * T * (kBits T * 2 ^ s) := by
      have := Nat.sub_le (2 ^ s) 1
      gcongr
    have hcast : ((1 + 8 * T * (kBits T * (2 ^ s - 1)) : ℕ) : ℝ) ≤
        1 + 8 * T * (kBits T * (2 : ℝ) ^ s) := by
      exact_mod_cast hle
    have hELD : 1 ≤ E * (D * L) := by
      have := mul_le_mul hD1 hL1 zero_le_one (by linarith)
      nlinarith
    have hk0 : (0 : ℝ) ≤ kBits T := Nat.cast_nonneg _
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    calc ((1 + 8 * T * (kBits T * (2 ^ s - 1)) : ℕ) : ℝ)
        ≤ 1 + 8 * T * (kBits T * (2 : ℝ) ^ s) := hcast
      _ ≤ 1 + 8 * E * (6 * L * (8 * D)) := by
          gcongr
      _ = 1 + 384 * (E * (D * L)) := by ring
      _ ≤ 385 * (E * (D * L)) := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hDL : 0 ≤ D * L := by positivity
  cases j with
  | some j =>
    show ((j : ℕ) + 1 : ℝ) * (S + C) ≤ 385 * (S + E * (D * L * U + C))
    have hj : ((j : ℕ) + 1 : ℝ) ≤ 5 := by
      have := j.isLt
      have : ((j : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.1 this
      linarith
    have : E * (D * L * U + C) ≥ C := by nlinarith [mul_nonneg hDL hU]
    nlinarith
  | none =>
    show 5 * (S + C) + S * (setups (searchProg T (kBits T) s r) : ℝ) +
        U * (updates (searchProg T (kBits T) s r) : ℝ) +
        C * ((checks (searchProg T (kBits T) s r) : ℝ) + 1) ≤
      385 * (S + E * (D * L * U + C))
    rw [c1, c3]
    have hUu : U * (updates (searchProg T (kBits T) s r) : ℝ) ≤ U * (385 * (E * (D * L))) :=
      mul_le_mul_of_nonneg_left hupd hU
    push_cast
    nlinarith [mul_nonneg hE0 hC, mul_nonneg (mul_nonneg hE0 hDL) hU]

end

end QCertBench.MNRSSEARCH
