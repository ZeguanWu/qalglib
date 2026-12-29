import QAlgLib.LIUUSYN.StatementPart2
import QAlgLib.LIUUSYN.Log
import QAlgLib.LIUQDRIFT.Sanity2

/-!
# LIUUSYN, part 2: the hypotheses can hold together

`AGENTS.md` §4 (well-formedness). The hypotheses of `LevelStep` and `CorrectionStep` hold together,
so neither claim of part 2 is vacuous. `C_A` is chosen by the statement, so `levelStep_hyps` holds
for every `C_A ≥ 1`.

* `levelStep_hyps`: for every `C_A ≥ 1` there are `β` and `B` such that, with `τ = 0`, `s = 1`,
  `e = 1/4`, `a = 2π` and `W = I`, every unitary `U` on `β` qubits has a principal logarithm `H` of
  `UW† = U`, and all hypotheses of `LevelStep` hold. The level is then the first level of the
  algorithm (`ε₀ = 1/4`, `a₀ = 2π`), and `U` is arbitrary, so its residual need not be trivial.
* `levelStep_hyps_general`: the parameter hypotheses hold together in every range of `b = 2^τ`,
  `s ≥ 1` and `e > 0` (so for every level `ε_l = 2^{−l}/4` with `s_l ≥ 1` pieces and blocks of any
  size): for every `C_A ≥ 1`, `τ`, `s ≥ 1` and `e > 0` there are `β` and `B` with `s ≤ N`,
  `sζ log²(8N) ≤ D/C_A²`, `sζ ≤ D`, `B ≥ 3n + 3` and (E1)'s inequality, and every pair `W = U` of
  unitaries has a principal logarithm `H` of `UW†` with `‖H₀‖ ≤ 8πe` (the remaining hypotheses,
  `0 < e ≤ 1/4`, `a = 8πe` and `1 ≤ s`, are then the choices themselves). Part 3 applies the step at
  the parameters (E1)–(E2), where the residuals are the algorithm's own.
* `correctionStep_hyps`: on one qubit (`β = 1`, `τ = 0`), `U = Z`, `W = I` and `B = 6`, every
  principal logarithm `G` of `Z` has `G₀ ≠ 0`, and all hypotheses of `CorrectionStep` hold.
-/

namespace QAlgLib.LIUUSYN.SanityPart2

open Matrix QAlgLib.CIRCUIT Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- `log(8·2^n) ≤ n + 3`. -/
lemma log_eight_mul_le (n : ℕ) : Real.log (8 * 2 ^ n) ≤ (n : ℝ) + 3 := by
  have h : (8 : ℝ) * 2 ^ n = 2 ^ (n + 3) := by ring
  rw [h, Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have h0 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  push_cast
  nlinarith

/-- `1 ≤ log(8·2^n)`. -/
lemma one_le_log_eight_mul (n : ℕ) : 1 ≤ Real.log (8 * 2 ^ n) := by
  have h : (8 : ℝ) * 2 ^ n = 2 ^ (n + 3) := by ring
  rw [h, Real.log_pow]
  have h2 := Real.log_two_gt_d9
  push_cast
  nlinarith

/-- `ζ = log(64·4^n) ≤ 2(n + 3)`. -/
lemma zeta_le (n : ℕ) : zeta n ≤ 2 * ((n : ℝ) + 3) := by
  unfold zeta
  have h : (64 : ℝ) * ((2 : ℝ) ^ n) ^ 2 = 2 ^ (2 * n + 6) := by ring
  rw [h, Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have h0 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  push_cast
  nlinarith

/-- `0 ≤ ζ`. -/
lemma zeta_nonneg (n : ℕ) : 0 ≤ zeta n := by
  unfold zeta
  apply Real.log_nonneg
  have : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  nlinarith

/-- For every `C` some `β` has `C(β + 3)³ ≤ 2^β`. -/
lemma exists_cube_le (C : ℝ) : ∃ β : ℕ, C * ((β : ℝ) + 3) ^ 3 ≤ 2 ^ β := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / (8 * (|C| + 1)) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
  refine ⟨max N 3, ?_⟩
  have h1 := hN (max N 3) (le_max_left _ _)
  have h3 : (3 : ℝ) ≤ ((max N 3 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 3
  set β : ℕ := max N 3
  have hpow : (0 : ℝ) < 2 ^ β := by positivity
  rw [div_lt_iff₀ hpow] at h1
  have h2 : ((β : ℝ) + 3) ^ 3 ≤ 8 * (β : ℝ) ^ 3 := by
    have hle : (β : ℝ) + 3 ≤ 2 * β := by linarith
    calc ((β : ℝ) + 3) ^ 3 ≤ (2 * (β : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hle 3
      _ = 8 * (β : ℝ) ^ 3 := by ring
  have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hcube : (0 : ℝ) ≤ ((β : ℝ) + 3) ^ 3 := by positivity
  calc C * ((β : ℝ) + 3) ^ 3 ≤ (|C| + 1) * ((β : ℝ) + 3) ^ 3 :=
        mul_le_mul_of_nonneg_right hC hcube
    _ ≤ (|C| + 1) * (8 * (β : ℝ) ^ 3) := by gcongr
    _ ≤ (|C| + 1) * (8 * (1 / (8 * (|C| + 1)) * 2 ^ β)) := by gcongr
    _ = 2 ^ β := by field_simp

/-- For every `x` and `k` some `B ≥ k` has `x/2^B ≤ y` (`y > 0`). -/
lemma exists_word (x y : ℝ) (hy : 0 < y) (k : ℕ) : ∃ B : ℕ, k ≤ B ∧ x / 2 ^ B ≤ y := by
  obtain ⟨B₀, hB₀⟩ := pow_unbounded_of_one_lt (x / y) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max B₀ k, le_max_right _ _, ?_⟩
  have hp : (2 : ℝ) ^ B₀ ≤ 2 ^ max B₀ k := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have hpos : (0 : ℝ) < 2 ^ max B₀ k := by positivity
  rw [div_le_iff₀ hpos]
  rw [div_lt_iff₀ hy] at hB₀
  nlinarith

/-- **`LevelStep`'s hypotheses hold together**, for every `C_A ≥ 1`. -/
theorem levelStep_hyps (CA : ℝ) (hCA : 1 ≤ CA) :
    ∃ β B : ℕ, ∀ U : Op (β + 0), U ∈ unitaryGroup (Qubits (β + 0)) ℂ →
      (1 : Op (β + 0)) ∈ unitaryGroup (Qubits (β + 0)) ℂ ∧
      ∃ H : Op (β + 0), H.IsHermitian ∧ PrincipalRange H ∧
        QDRIFT.expI H 1 = U * (1 : Op (β + 0))ᴴ ∧
        ‖traceless H‖ ≤ 2 * Real.pi ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 / 4 ∧
        2 * Real.pi ≤ 8 * Real.pi * (1 / 4) ∧ 1 ≤ 1 ∧ ((1 : ℕ) : ℝ) ≤ 2 ^ (β + 0) ∧
        ((1 : ℕ) : ℝ) * zeta (β + 0) * Real.log (8 * 2 ^ (β + 0)) ^ 2 ≤ 2 ^ β / CA ^ 2 ∧
        ((1 : ℕ) : ℝ) * zeta (β + 0) ≤ 2 ^ β ∧ 3 * (β + 0) + 3 ≤ B ∧
        9216 * Real.pi ^ 2 * CA * 2 ^ 0 * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + 0)) /
            2 ^ B ≤ 1 / ((2 : ℝ) ^ (β + 0)) ^ 2 := by
  obtain ⟨β, hβ⟩ := exists_cube_le (2 * CA ^ 2)
  have hCA2 : (0 : ℝ) < CA ^ 2 := by positivity
  have hpowβ : (0 : ℝ) < 2 ^ β := by positivity
  -- `ζ log²(8N) ≤ 2(β + 3)³ ≤ 2^β/C_A²`
  have hz := zeta_le β
  have hl := log_eight_mul_le β
  have hl1 := one_le_log_eight_mul β
  have hz0 := zeta_nonneg β
  have hmain : zeta β * Real.log (8 * 2 ^ β) ^ 2 ≤ 2 ^ β / CA ^ 2 := by
    rw [le_div_iff₀ hCA2]
    have hsq : Real.log (8 * 2 ^ β) ^ 2 ≤ ((β : ℝ) + 3) ^ 2 := by
      have h0 : 0 ≤ Real.log (8 * 2 ^ β) := by linarith
      nlinarith
    have hprod : zeta β * Real.log (8 * 2 ^ β) ^ 2 ≤ 2 * ((β : ℝ) + 3) * ((β : ℝ) + 3) ^ 2 :=
      mul_le_mul hz hsq (sq_nonneg _) (by positivity)
    nlinarith
  obtain ⟨B, hB, hBle⟩ := exists_word
    (9216 * Real.pi ^ 2 * CA * 2 ^ 0 * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + 0)))
    (1 / ((2 : ℝ) ^ (β + 0)) ^ 2) (by positivity) (3 * (β + 0) + 3)
  refine ⟨β, B, fun U hU => ⟨one_mem _, ?_⟩⟩
  have hR : U * (1 : Op (β + 0))ᴴ ∈ unitaryGroup (Qubits (β + 0)) ℂ := by
    rw [conjTranspose_one, mul_one]
    exact hU
  obtain ⟨H, hH, hP, hexp⟩ := exists_principal_log hR
  have hd := (residualData (β + 0) _ hR).2 H hH hP hexp
  refine ⟨H, hH, hP, hexp, ?_, by norm_num, le_refl _, by linarith, le_refl _, ?_, ?_, ?_, hB,
    hBle⟩
  · linarith [hd.2.2.2.2.2.2, hd.2.1]
  · have : (1 : ℝ) ≤ 2 ^ (β + 0) := one_le_pow₀ (by norm_num)
    simpa using this
  · simpa using hmain
  · have hle : zeta β ≤ zeta β * Real.log (8 * 2 ^ β) ^ 2 := by
      have : (1 : ℝ) ≤ Real.log (8 * 2 ^ β) ^ 2 := by nlinarith
      nlinarith
    have hdiv : 2 ^ β / CA ^ 2 ≤ (2 : ℝ) ^ β := by
      rw [div_le_iff₀ hCA2]
      have : (1 : ℝ) ≤ CA ^ 2 := by nlinarith
      nlinarith
    simpa using hle.trans (hmain.trans hdiv)

/-- `1 ≤ ζ`. -/
lemma one_le_zeta (n : ℕ) : 1 ≤ zeta n := by
  unfold zeta
  have h : (64 : ℝ) * ((2 : ℝ) ^ n) ^ 2 = 2 ^ (2 * n + 6) := by ring
  rw [h, Real.log_pow]
  have h2 := Real.log_two_gt_d9
  push_cast
  nlinarith

/-- **`LevelStep`'s parameter hypotheses hold together in every range** of `τ`, `s ≥ 1` and
`e > 0`, for every `C_A ≥ 1`; the residual hypotheses hold for `W = U`. -/
theorem levelStep_hyps_general (CA : ℝ) (hCA : 1 ≤ CA) (τ s : ℕ) (hs : 1 ≤ s) (e : ℝ)
    (he : 0 < e) :
    ∃ β B : ℕ, (s : ℝ) ≤ 2 ^ (β + τ) ∧
      (s : ℝ) * zeta (β + τ) * Real.log (8 * 2 ^ (β + τ)) ^ 2 ≤ 2 ^ β / CA ^ 2 ∧
      (s : ℝ) * zeta (β + τ) ≤ 2 ^ β ∧ 3 * (β + τ) + 3 ≤ B ∧
      9216 * Real.pi ^ 2 * CA * 2 ^ τ * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) / 2 ^ B ≤
        1 / ((2 : ℝ) ^ (β + τ)) ^ 2 ∧
      ∀ U : Op (β + τ), U ∈ unitaryGroup (Qubits (β + τ)) ℂ →
        ∃ H : Op (β + τ), H.IsHermitian ∧ PrincipalRange H ∧ QDRIFT.expI H 1 = U * Uᴴ ∧
          ‖traceless H‖ ≤ 8 * Real.pi * e := by
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hCA2 : (0 : ℝ) < CA ^ 2 := by positivity
  have hCA1 : (1 : ℝ) ≤ CA ^ 2 := by nlinarith
  obtain ⟨β, hβ⟩ := exists_cube_le (2 * s * CA ^ 2 * ((τ : ℝ) + 1) ^ 3)
  have hpowβ : (0 : ℝ) < 2 ^ β := by positivity
  have hz := zeta_le (β + τ)
  have hz1 := one_le_zeta (β + τ)
  have hl := log_eight_mul_le (β + τ)
  have hl1 := one_le_log_eight_mul (β + τ)
  have hnb : (((β + τ : ℕ) : ℝ) + 3) ≤ ((τ : ℝ) + 1) * ((β : ℝ) + 3) := by
    push_cast
    have : (0 : ℝ) ≤ (τ : ℝ) * β + 2 * τ := by positivity
    nlinarith
  have hmain : (s : ℝ) * zeta (β + τ) * Real.log (8 * 2 ^ (β + τ)) ^ 2 ≤ 2 ^ β / CA ^ 2 := by
    rw [le_div_iff₀ hCA2]
    have h0 : 0 ≤ Real.log (8 * 2 ^ (β + τ)) := by linarith
    have hsq : Real.log (8 * 2 ^ (β + τ)) ^ 2 ≤ (((β + τ : ℕ) : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ h0 hl 2
    have hprod : zeta (β + τ) * Real.log (8 * 2 ^ (β + τ)) ^ 2 ≤
        2 * (((β + τ : ℕ) : ℝ) + 3) * (((β + τ : ℕ) : ℝ) + 3) ^ 2 :=
      mul_le_mul hz hsq (sq_nonneg _) (by positivity)
    have hcube : (((β + τ : ℕ) : ℝ) + 3) ^ 3 ≤ (((τ : ℝ) + 1) * ((β : ℝ) + 3)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hnb 3
    calc (s : ℝ) * zeta (β + τ) * Real.log (8 * 2 ^ (β + τ)) ^ 2 * CA ^ 2
        = s * CA ^ 2 * (zeta (β + τ) * Real.log (8 * 2 ^ (β + τ)) ^ 2) := by ring
      _ ≤ s * CA ^ 2 * (2 * (((β + τ : ℕ) : ℝ) + 3) * (((β + τ : ℕ) : ℝ) + 3) ^ 2) := by
          gcongr
      _ = s * CA ^ 2 * (2 * (((β + τ : ℕ) : ℝ) + 3) ^ 3) := by ring
      _ ≤ s * CA ^ 2 * (2 * (((τ : ℝ) + 1) * ((β : ℝ) + 3)) ^ 3) := by gcongr
      _ = 2 * s * CA ^ 2 * ((τ : ℝ) + 1) ^ 3 * ((β : ℝ) + 3) ^ 3 := by ring
      _ ≤ 2 ^ β := hβ
  have hdiv : (2 : ℝ) ^ β / CA ^ 2 ≤ 2 ^ β := by
    rw [div_le_iff₀ hCA2]
    nlinarith
  have hsz0 : (0 : ℝ) ≤ s * zeta (β + τ) := by positivity
  have hsz : (s : ℝ) * zeta (β + τ) ≤ (s : ℝ) * zeta (β + τ) * Real.log (8 * 2 ^ (β + τ)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.log (8 * 2 ^ (β + τ)) ^ 2 := by nlinarith
    nlinarith
  have hs1 : (s : ℝ) ≤ s * zeta (β + τ) := by nlinarith
  have hβn : (2 : ℝ) ^ β ≤ 2 ^ (β + τ) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨B, hB, hBle⟩ := exists_word
    (9216 * Real.pi ^ 2 * CA * 2 ^ τ * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)))
    (1 / ((2 : ℝ) ^ (β + τ)) ^ 2) (by positivity) (3 * (β + τ) + 3)
  refine ⟨β, B, by linarith, hmain, by linarith, hB, hBle, fun U hU => ?_⟩
  have hUU : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.1 hU
    rwa [star_eq_conjTranspose] at h
  have hR : U * Uᴴ ∈ unitaryGroup (Qubits (β + τ)) ℂ := by
    rw [hUU]
    exact one_mem _
  obtain ⟨H, hH, hP, hexp⟩ := exists_principal_log hR
  have hd := (residualData (β + τ) _ hR).2 H hH hP hexp
  refine ⟨H, hH, hP, hexp, ?_⟩
  have hH0 := hd.1
  rw [hUU, sub_self, norm_zero, mul_zero] at hH0
  have h2 := hd.2.2.2.2.2.2
  have hpe : 0 ≤ 8 * Real.pi * e := by positivity
  linarith

/-- `Z = diag(1, −1)` (item `LIUQDRIFT`'s sanity operator) is unitary. -/
lemma zOp_mem : LIUQDRIFT.Sanity2.zOp ∈ unitaryGroup (Qubits 1) ℂ := by
  rw [mem_unitaryGroup_iff, LIUQDRIFT.Sanity2.zOp, LIUQDRIFT.signLayer, BOOLORCL.signOracle,
    star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  by_cases h : x 0 = 0 <;> simp [h]

/-- The two diagonal entries of `Z`. -/
lemma zOp_apply_zero : LIUQDRIFT.Sanity2.zOp (fun _ => 0) (fun _ => 0) = 1 := by
  simp [LIUQDRIFT.Sanity2.zOp, LIUQDRIFT.signLayer, BOOLORCL.signOracle]

lemma zOp_apply_one : LIUQDRIFT.Sanity2.zOp (fun _ => 1) (fun _ => 1) = -1 := by
  simp [LIUQDRIFT.Sanity2.zOp, LIUQDRIFT.signLayer, BOOLORCL.signOracle]

/-- **`CorrectionStep`'s hypotheses hold together**: on one qubit, with `U = Z`, `W = I` and
`B = 6`, every principal logarithm `G` of `Z` has a nonzero traceless part. -/
theorem correctionStep_hyps :
    LIUQDRIFT.Sanity2.zOp ∈ unitaryGroup (Qubits (1 + 0)) ℂ ∧
      (1 : Op (1 + 0)) ∈ unitaryGroup (Qubits (1 + 0)) ℂ ∧ 3 * (1 + 0) + 3 ≤ 6 ∧
      ∃ G : Op (1 + 0), G.IsHermitian ∧ PrincipalRange G ∧
        QDRIFT.expI G 1 = LIUQDRIFT.Sanity2.zOp * (1 : Op (1 + 0))ᴴ ∧ traceless G ≠ 0 := by
  have hZ := zOp_mem
  have hR : LIUQDRIFT.Sanity2.zOp * (1 : Op (1 + 0))ᴴ ∈ unitaryGroup (Qubits (1 + 0)) ℂ := by
    rw [conjTranspose_one, mul_one]
    exact hZ
  obtain ⟨G, hG, hP, hexp⟩ := exists_principal_log hR
  refine ⟨hZ, one_mem _, by norm_num, G, hG, hP, hexp, fun h0 => ?_⟩
  have hd := (residualData (1 + 0) _ hR).2 G hG hP hexp
  have hZeq := hd.2.2.2.2.1
  rw [conjTranspose_one, mul_one, h0] at hZeq
  have h1 : QDRIFT.expI (0 : Op (1 + 0)) 1 = 1 := by simp [QDRIFT.expI]
  rw [h1] at hZeq
  have e0 := congrFun (congrFun hZeq (fun _ => 0)) (fun _ => 0)
  have e1 := congrFun (congrFun hZeq (fun _ => 1)) (fun _ => 1)
  rw [zOp_apply_zero] at e0
  rw [zOp_apply_one] at e1
  simp at e0 e1
  rw [← e0] at e1
  norm_num at e1

end

end QAlgLib.LIUUSYN.SanityPart2
