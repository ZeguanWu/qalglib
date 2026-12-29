import QAlgLib.LIUUSYN.StatementPart1
import QAlgLib.LIUSELECT.SanityPart2

/-!
# LIUUSYN: sanity checks

The hypotheses of the frozen claims can hold together over the whole range, and the cost bound is
not vacuous.

* `theorem4_range`: for every `n ≥ 2` the hypotheses of `Theorem4` hold with `U = I` and
  `ε = 1/4` (then `L' = n + 2 ≤ 2^n`); since `n₀` is chosen by the theorem, every `n ≥ 2` matters.
  `theorem4_range_small`: for every `n ≥ 2` and every `ε` with `2^{n − 2^n} ≤ ε < 1/2` they hold
  too, so the range of `ε` reaches down to `2^{−(2^n − n)}`.
* `bound16_pos`: the bound of Eq. (16) is positive for `n ≥ 1` and `0 < ε < 1/2`.
* `residualData_hyps`, `expLipschitz_hyps`, `eq9_hyps`, `residualUpdate_hyps`,
  `catalystComparison_hyps`, `catalystPrep_range`, `segmentCompile_hyps`: the hypotheses of each
  claim of part 1 can hold together.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The target -/

/-- `L' = n + log₂ 4 = n + 2` at `ε = 1/4`. -/
theorem bigL_quarter (n : ℕ) : bigL n (1 / 4) = n + 2 := by
  unfold bigL
  have : (1 : ℝ) / (1 / 4) = 2 ^ (2 : ℕ) := by norm_num
  rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  push_cast
  ring

/-- `n + 2 ≤ 2^n` for `n ≥ 2`. -/
theorem add_two_le_two_pow {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) + 2 ≤ 2 ^ n := by
  have h : n + 2 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      omega
  exact_mod_cast h

/-- **The hypotheses of `Theorem4` hold** for every `n ≥ 2`, with `U = I` and `ε = 1/4`. -/
theorem theorem4_range (n : ℕ) (hn : 2 ≤ n) :
    (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ ∧ (0 : ℝ) < 1 / 4 ∧ (1 : ℝ) / 4 < 1 / 2 ∧
      bigL n (1 / 4) ≤ 2 ^ n := by
  refine ⟨one_mem _, by norm_num, by norm_num, ?_⟩
  rw [bigL_quarter]
  exact add_two_le_two_pow hn

/-- **The range of `ε`**: for `n ≥ 2`, every `ε` with `2^{n − 2^n} ≤ ε < 1/2` meets the hypotheses
`0 < ε < 1/2` and `L' ≤ 2^n` of `Theorem4`. -/
theorem theorem4_range_small (n : ℕ) (ε : ℝ) (hlo : (2 : ℝ) ^ ((n : ℝ) - 2 ^ n) ≤ ε)
    (hhi : ε < 1 / 2) : 0 < ε ∧ ε < 1 / 2 ∧ bigL n ε ≤ 2 ^ n := by
  have hpos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hlo
  refine ⟨hpos, hhi, ?_⟩
  unfold bigL
  have hlog : Real.logb 2 (1 / ε) ≤ (2 : ℝ) ^ n - n := by
    rw [one_div, Real.logb_inv]
    have h1 : (n : ℝ) - 2 ^ n ≤ Real.logb 2 ε := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
      exact hlo
    linarith
  linarith

/-- **The bound of Eq. (16) is positive** for `n ≥ 1` and `0 < ε < 1/2`. -/
theorem bound16_pos (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    0 < bound16 n ε := by
  have hL : 0 < bigL n ε := by
    unfold bigL
    have h1 : (1 : ℝ) < 1 / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    have h2 : 0 < Real.logb 2 (1 / ε) := Real.logb_pos (by norm_num) h1
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold bound16
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hA : 0 < ((2 : ℝ) ^ n) ^ ((8 : ℝ) / 7) * bigL n ε ^ ((3 : ℝ) / 7) :=
    mul_pos (Real.rpow_pos_of_pos h2n _) (Real.rpow_pos_of_pos hL _)
  have hB : 0 < (2 : ℝ) ^ n * bigL n ε := mul_pos h2n hL
  positivity

/-! ## Part 1 -/

/-- The zero matrix has the principal range (its only eigenvalue is `0`). -/
theorem principalRange_zero (n : ℕ) : PrincipalRange (0 : Op n) := by
  unfold PrincipalRange
  rw [spectrum.zero_eq]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

theorem expI_zero_one (n : ℕ) : QDRIFT.expI (0 : Op n) 1 = 1 := by
  unfold QDRIFT.expI
  rw [smul_zero, NormedSpace.exp_zero]

/-- **The hypotheses of `ResidualData` hold**: `R = I` with `H = 0`. -/
theorem residualData_hyps (n : ℕ) :
    (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ ∧ (0 : Op n).IsHermitian ∧ PrincipalRange (0 : Op n) ∧
      QDRIFT.expI (0 : Op n) 1 = 1 :=
  ⟨one_mem _, isHermitian_zero, principalRange_zero n, expI_zero_one n⟩

/-- **The hypotheses of `ExpLipschitz` hold**: `X = Y = 0`. -/
theorem expLipschitz_hyps (n : ℕ) : (0 : Op n).IsHermitian ∧ (0 : Op n).IsHermitian :=
  ⟨isHermitian_zero, isHermitian_zero⟩

/-- **The hypotheses of `Eq9` hold**: one piece `A = K̃ = I` with `α = 0`, `r = 1`, two samples, and
`E` the product itself. -/
theorem eq9_hyps (n : ℕ) :
    let A : Unit → Op n := fun _ => 1
    (∀ k, (A k).IsHermitian) ∧ (∀ k, (A k).IsHermitian) ∧ (∀ k, ‖A k - A k‖ ≤ 1 * (0 : ℝ)) ∧
      ‖LIUQDRIFT.orderedProd (LIUQDRIFT.segment A 2) (fun _ : Fin 2 => ()) -
          LIUQDRIFT.orderedProd (LIUQDRIFT.segment A 2) (fun _ : Fin 2 => ())‖ ≤ 0 := by
  intro A
  refine ⟨fun _ => isHermitian_one, fun _ => isHermitian_one, fun _ => ?_, ?_⟩
  · simp
  · simp

theorem realOp_one (n : ℕ) : realOp (1 : Matrix (Qubits n) (Qubits n) ℝ) = 1 := by
  unfold realOp
  exact Matrix.map_one _ (by simp) (by simp)

theorem eI_zero : eI 0 = 1 := by
  unfold eI
  simp

/-- **The hypotheses of `ResidualUpdate` hold**: `U = W = E = V = I`, `Q = I`, `φ = 0`. -/
theorem residualUpdate_hyps (n : ℕ) :
    (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ ∧
      (1 : Matrix (Qubits n) (Qubits n) ℝ)ᵀ * 1 = 1 ∧
      (1 : Op n) * (1 : Op n)ᴴ =
        eI 0 • ((realOp (1 : Matrix (Qubits n) (Qubits n) ℝ))ᵀ * 1 * realOp 1) := by
  refine ⟨one_mem _, by simp, ?_⟩
  rw [realOp_one, eI_zero]
  simp

/-- **The hypotheses of `CatalystComparison` hold**: `V = I`, `G = I`, `P = I`, `Φ = |0^c⟩`,
`e = δ = 0`. -/
theorem catalystComparison_hyps (k w c : ℕ) :
    (1 : Op ((k + w) + c)) ∈ unitaryGroup (Qubits ((k + w) + c)) ℂ ∧
      (1 : Op c) ∈ unitaryGroup (Qubits c) ℂ ∧ ‖(1 : Op k)‖ ≤ 1 ∧
      (∀ x : State k,
        ‖act (1 : Op ((k + w) + c)) (tensor (tensor x (ket (0 : Qubits w))) (ket (0 : Qubits c))) -
            tensor (tensor (act (1 : Op k) x) (ket (0 : Qubits w))) (ket (0 : Qubits c))‖ ≤
          0 * ‖x‖) ∧
      ‖act (1 : Op c) (ket (0 : Qubits c)) - ket (0 : Qubits c)‖ ≤ 0 := by
  refine ⟨one_mem _, one_mem _, (LIUSELECT.norm_one_op k).le, fun x => ?_, ?_⟩
  · simp [act_one]
  · simp [act_one]

/-- **The range of `CatalystPrep`**: `B = 2`, `δ = 1/2`, where `log(B/δ) = log 4 > 0`. -/
theorem catalystPrep_range : 2 ≤ (2 : ℕ) ∧ (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧
    0 < ((2 : ℕ) : ℝ) * Real.log (((2 : ℕ) : ℝ) / (1 / 2)) := by
  refine ⟨le_rfl, by norm_num, by norm_num, ?_⟩
  have : (1 : ℝ) < ((2 : ℕ) : ℝ) / (1 / 2) := by norm_num
  have h := Real.log_pos this
  positivity

/-- **The hypotheses of `SegmentCompile` hold**: `U = I`, the four queries implemented by the
empty program, `q = 0`, any `η ∈ (0, 1)`. -/
theorem segmentCompile_hyps (a n B : ℕ) :
    (1 : Op (a + n)) ∈ unitaryGroup (Qubits (a + n)) ℂ ∧
      LIUSELECT.ExactOp (n := a + n) (w := 0) (B := B) [] 1 ∧
      LIUSELECT.ExactOp (n := a + n) (w := 0) (B := B) [] (1 : Op (a + n))ᴴ ∧
      LIUSELECT.ExactOp (n := 1 + (a + n)) (w := 0) (B := B) [] (controlled (1 : Op (a + n))) ∧
      LIUSELECT.ExactOp (n := 1 + (a + n)) (w := 0) (B := B) []
        (controlled (1 : Op (a + n))ᴴ) ∧
      tCount ([] : Program (((a + n) + 0) + (B + 1))) ≤ 0 := by
  refine ⟨one_mem _, LIUSELECT.exactOp_nil _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_one]
    exact LIUSELECT.exactOp_nil _ _ _
  · rw [controlled_one]
    exact LIUSELECT.exactOp_nil _ _ _
  · rw [conjTranspose_one, controlled_one]
    exact LIUSELECT.exactOp_nil _ _ _
  · exact CTMODEL.tCount_nil.le

end

end QAlgLib.LIUUSYN
