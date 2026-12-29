import QAlgLib.TANUCU.Phase
import QAlgLib.RECURSIVECSD.Main

/-!
# TANUCU: Tan's Lemma 4.3 (main theorem)

Tan25 (arXiv:2509.25702v1) Lemma 4.3, proof on pp. 9–10, with `n = c + k`:

1. **The factorization** (p. 9): `W = U_1 U_2 ⋯ U_{2^k−1}`, each `U_i` a multi-controlled `U(2)` gate with
   target `t(i)` among the last `k` qubits (item `RECURSIVECSD`: `converse`, `tposBlocks`).
2. **The phases** (p. 10, `Phase.lean`): with one new qubit in `|0⟩`, `W` is a product of `2(2^k − 1)`
   multi-controlled `SU(2)` gates, with targets among the last `k + 1` of the `n + 1` qubits.
3. **Lemma 4.1** (p. 10; item `TANPROD`, moved to the last qubits in `Perm.lean`) with
   `m = 2(2^k − 1)` gives `W̃`.
4. **The count** (p. 10): `tanBound_le`.
-/

namespace QAlgLib.TANUCU

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "J" => EXACTUNIV.J

/-! ## The count -/

lemma two_rpow_half (r : ℕ) : (2 : ℝ) ^ ((r : ℝ) / 2) = Real.sqrt (2 ^ r) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- **The count** (p. 10): for `m = 2(2^k − 1)` gates on `n + 1` qubits with `k + 1` target qubits,
Lemma 4.1's bound is at most `12` times Lemma 4.3's. With `Λ = k + log₂(1/ε) ≥ 1`:
`log₂(2m/ε) ≤ Λ + 2 ≤ 3Λ` and `m ≤ 2^{k+1}`. -/
lemma tanBound_le (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    0 ≤ TANPROD.tanBound (n + 1) (2 * (2 ^ k - 1)) (k + 1) ε ∧
      TANPROD.tanBound (n + 1) (2 * (2 ^ k - 1)) (k + 1) ε ≤ 12 * ucuBound n k ε := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * (2 ^ k - 1) := ⟨_, rfl⟩
  have hk2 : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hk
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hmk : (m : ℝ) ≤ 2 ^ (k + 1) := by
    exact_mod_cast (show m ≤ 2 ^ (k + 1) by rw [pow_succ]; omega)
  -- the logarithms
  obtain ⟨a, ha⟩ : ∃ a, a = Real.logb 2 (1 / ε) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 (2 * m / ε) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL3 : L ≤ 3 * (k + a) := by
    have h1 : 2 * (m : ℝ) / ε ≤ 2 ^ (k + 2) * (1 / ε) := by
      rw [mul_one_div, pow_succ _ (k + 1)]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    have h2 : L ≤ Real.logb 2 (2 ^ (k + 2) * (1 / ε)) := by
      rw [hL]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      ← ha] at h2
    push_cast at h2
    linarith
  have hmL : m * L ≤ 2 ^ (k + 1) * (3 * (k + a)) := mul_le_mul hmk hL3 hL0 (by positivity)
  have hmL0 : 0 ≤ m * L := by positivity
  rw [← hm, TANPROD.tanBound, ucuBound, ← hL, ← ha, two_rpow_half, mul_assoc (2 ^ (k + 1))]
  refine ⟨by positivity, ?_⟩
  -- the first term
  have h1 : Real.sqrt (2 ^ (n + 1)) * Real.sqrt (m * L) ≤
      4 * ((2 : ℝ) ^ (((n : ℝ) + k) / 2) * Real.sqrt (k + a)) := by
    have e : (n : ℝ) + k = ((n + k : ℕ) : ℝ) := by push_cast; rfl
    have e16 : (4 : ℝ) = Real.sqrt 16 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e, two_rpow_half, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), e16,
      ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    calc (2 : ℝ) ^ (n + 1) * (m * L) ≤ 2 ^ (n + 1) * (2 ^ (k + 1) * (3 * (k + a))) := by gcongr
      _ = 12 * (2 ^ (n + k) * (k + a)) := by ring
      _ ≤ 16 * (2 ^ (n + k) * (k + a)) := by gcongr; norm_num
  -- the second term
  have h2 : (2 : ℝ) ^ (k + 1) * (m * L) ≤ 12 * (4 ^ k * (k + a)) := by
    have e4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ (k + 1) * (m * L) ≤ 2 ^ (k + 1) * (2 ^ (k + 1) * (3 * (k + a))) := by gcongr
      _ = 12 * (4 ^ k * (k + a)) := by rw [e4]; ring
  have h3 : 0 ≤ (2 : ℝ) ^ (((n : ℝ) + k) / 2) * Real.sqrt (k + a) := by positivity
  linarith

/-! ## The main theorem -/

/-- **Tan25 Lemma 4.3** (the claim `TanLemma43`), from Lemma 4.1. -/
theorem tanLemma43 (H : TANPROD.TanLemma41) : TanLemma43 := by
  obtain ⟨C, hC⟩ := lemma41_last H
  refine ⟨12 * |C|, fun c k hc hk V hV ε hε hε1 => ?_⟩
  -- `W = U_1 U_2 ⋯ U_{2^k−1}`
  obtain ⟨F, hF, hW⟩ := RECURSIVECSD.converse c k hc hk (RECURSIVECSD.ucOp V) ⟨V, hV, rfl⟩
  -- `(W ψ) ⊗ |0⟩ = ∏_i ((R_i ⊗ I₂) · D_i) · (ψ ⊗ |0⟩)`
  obtain ⟨l, hlen, hl, hprod⟩ := exists_list (c := c) ((List.range' 1 (2 ^ k - 1)).map F) (by
    intro U hU
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hU
    rw [List.mem_range'_1] at hi
    have hik : i < 2 ^ k := by omega
    obtain ⟨t, ht, V', hV', hFi⟩ := (hF i hi.1 hik).2
    have htc := (RECURSIVECSD.tposBlocks c k 0 i hi.1 hik (by positivity)).2.1
    exact ⟨t, by omega, V', hV', hFi⟩)
  rw [List.length_map, List.length_range'] at hlen
  have hk2 : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) hk
  have hl2 : 2 ≤ l.length := by omega
  have hεl : ε < l.length := by
    have : (2 : ℝ) ≤ l.length := by exact_mod_cast hl2
    linarith
  -- Lemma 4.1 for the last `k + 1` of the `n + 1` qubits
  obtain ⟨Wt, hWt, hn, ℓ, M, hE, hℓ, hM⟩ := hC c (k + 1) l hc (by omega)
    (List.ne_nil_of_length_pos (by omega)) hl ε hε hεl
  rw [hlen] at hℓ hM
  obtain ⟨hB0, hB⟩ := tanBound_le (c + k) hk hε hε1
  have hfin : C * TANPROD.tanBound (c + k + 1) (2 * (2 ^ k - 1)) (k + 1) ε ≤
      12 * |C| * ucuBound (c + k) k ε := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self C) hB0
    have h2 := mul_le_mul_of_nonneg_left hB (abs_nonneg C)
    linarith
  refine ⟨ℓ, M, ⟨Wt, hWt, ?_, hE⟩, hℓ.trans hfin, hM.trans hfin⟩
  -- the error: `‖W̃ J − J W‖ = ‖(W̃ − ∏) J‖ ≤ ‖∏ − W̃‖ ≤ ε`
  have e : Wt * J (c + k) 1 - J (c + k) 1 * RECURSIVECSD.ucOp V =
      (Wt - (l.map MC.op).prod) * J (c + k) 1 := by
    rw [Matrix.sub_mul, hprod, hW]
    rfl
  rw [implementsWithin_iff_norm, e]
  refine (l2_opNorm_mul _ _).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (norm_J_le (c + k) 1) (norm_nonneg (Wt - (l.map MC.op).prod))
  rw [mul_one, norm_sub_rev] at h1
  rw [norm_sub_rev]
  exact h1.trans hn

/-- **The statement of item `TANUCU`**: Tan25 Lemma 4.3. The flagged hypothesis (Tan's Lemma 2.4) is
used only through Lemma 4.1. -/
theorem statement (hCT : FLAGGED.SingleQubitCliffordTApprox) : Statement :=
  tanLemma43 (TANPROD.tanLemma41 hCT)

end

end QAlgLib.TANUCU
