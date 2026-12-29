import QAlgLib.LIUSELECT.StatementPart2
import QAlgLib.LIUSELECT.Sanity

/-!
# LIUSELECT, part 2: sanity checks

The hypotheses of `Lemma7C` and of `Lemma9` can hold together over the whole range, and their
conclusions are not vacuous:

* `lemma7C_hyps`: for all `σ, β, τ`, the identity `K = I` with `g = 1` meets every hypothesis of
  `Lemma7C` (a nonzero Hermitian matrix, blocks of norm at most `g`, one nonzero block per column).
* `lemma9_hyps`: for all `σ, β, τ` and `B ≥ τ + 3`, `K = 0` with `g = 1` and `m₀ = 2^σ − 1`
  meets every hypothesis of `Lemma9`, with `m = 2^σ` the least power of two `≥ m₀ + 1`.
  `lemma9_hyps_one`: for `σ ≥ 1` the nonzero `K = I` does too (for `σ = 0`, `m₀ = 0` forces
  `K = 0`).
* `blk_one`: the blocks of the identity, so that `blk` is the block of p. 8.
* `exactOp_unique`, `exactOp_nil`: "exact given the catalyst" determines the operator; the empty
  program satisfies it for the identity only.
* `bound15_lt_one`: for `g = 1` and `B ≥ σ + τ + 6` the error bound of Eq. (15) is at most
  `π/4 < 1`; for `K = I` it rules out `K̃ = 0`, since `‖I − 0‖ = 1`.
* `bound14_pos`: the cost bound of Eq. (14) at `Λ = B` is positive.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The blocks of the identity: `I_b` on the diagonal, `0` elsewhere. -/
theorem blk_one {β τ : ℕ} (I J : Qubits β) :
    blk (1 : Op (β + τ)) I J = if I = J then 1 else 0 := by
  ext x y
  by_cases h : I = J
  · subst h
    simp only [blk, of_apply, ite_true, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · have : Fin.append I x ≠ Fin.append I y := fun e => hxy (by
        funext i
        have := congrFun e (Fin.natAdd β i)
        simpa using this)
      simp [this, hxy]
  · have : ∀ x y : Qubits τ, Fin.append I x ≠ Fin.append J y := fun x y e => h (by
      funext i
      have := congrFun e (Fin.castAdd τ i)
      simpa using this)
    simp [blk, Matrix.one_apply, this x y, h]

lemma norm_one_op (τ : ℕ) : ‖(1 : Op τ)‖ = 1 := by
  have h : (1 : Op τ) ∈ unitaryGroup (Qubits τ) ℂ := one_mem _
  exact CStarRing.norm_of_mem_unitary h

/-- **The hypotheses of `Lemma7C` hold** for every `σ, β, τ`, with `K = I` and `g = 1`. -/
theorem lemma7C_hyps (σ β τ : ℕ) :
    ∃ (K : Op (β + τ)) (g : ℝ), K ≠ 0 ∧ Kᴴ = K ∧ 0 < g ∧ (∀ I J, ‖blk K I J‖ ≤ g) ∧
      ∀ J, colCount K J ≤ 2 ^ σ := by
  refine ⟨1, 1, one_ne_zero, conjTranspose_one, one_pos, fun I J => ?_, fun J => ?_⟩
  · rw [blk_one]
    split_ifs
    · rw [norm_one_op]
    · simp
  · have hc : colCount (1 : Op (β + τ)) J ≤ 1 := by
      unfold colCount
      refine Finset.card_le_one.2 fun I hI I' hI' => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk_one] at hI hI'
      by_cases h1 : I = J
      · by_cases h2 : I' = J
        · rw [h1, h2]
        · simp [h2] at hI'
      · simp [h1] at hI
    exact hc.trans Nat.one_le_two_pow

/-- **The hypotheses of `Lemma9` hold** for every `σ, β, τ` and `B ≥ τ + 3`, with `K = 0`,
`g = 1` and `m₀ = 2^σ − 1`. -/
theorem lemma9_hyps (σ β τ B : ℕ) (hB : τ + 3 ≤ B) :
    ∃ (K : Op (β + τ)) (g m₀ : ℝ), Kᴴ = K ∧ 0 < g ∧ (∀ I J, ‖blk K I J‖ ≤ g) ∧
      (∀ J, (colCount K J : ℝ) ≤ m₀) ∧ m₀ + 1 ≤ (2 : ℝ) ^ σ ∧
      (∀ σ' < σ, (2 : ℝ) ^ σ' < m₀ + 1) ∧ τ + 3 ≤ B := by
  have h0 : ∀ I J : Qubits β, blk (0 : Op (β + τ)) I J = 0 := fun I J => by
    ext x y
    simp [blk]
  refine ⟨0, 1, 2 ^ σ - 1, conjTranspose_zero, one_pos, fun I J => ?_, fun J => ?_, by linarith,
    fun σ' hσ' => ?_, hB⟩
  · rw [h0]
    simp
  · have : colCount (0 : Op (β + τ)) J = 0 := by
      unfold colCount
      simp [h0]
    rw [this, Nat.cast_zero, sub_nonneg]
    exact one_le_pow₀ (by norm_num)
  · rw [sub_add_cancel]
    exact pow_lt_pow_right₀ (by norm_num) hσ'

/-- **The hypotheses of `Lemma9` hold with a nonzero `K`**: for every `σ ≥ 1`, `β, τ` and
`B ≥ τ + 3`, with `K = I`, `g = 1` and `m₀ = 2^σ − 1`. -/
theorem lemma9_hyps_one (σ β τ B : ℕ) (hσ : 1 ≤ σ) (hB : τ + 3 ≤ B) :
    ∃ (K : Op (β + τ)) (g m₀ : ℝ), K ≠ 0 ∧ Kᴴ = K ∧ 0 < g ∧ (∀ I J, ‖blk K I J‖ ≤ g) ∧
      (∀ J, (colCount K J : ℝ) ≤ m₀) ∧ m₀ + 1 ≤ (2 : ℝ) ^ σ ∧
      (∀ σ' < σ, (2 : ℝ) ^ σ' < m₀ + 1) ∧ τ + 3 ≤ B := by
  obtain ⟨K, g, hK0, hKh, hg, hblk, hcol⟩ := lemma7C_hyps 0 β τ
  have h2 : (2 : ℝ) ≤ 2 ^ σ := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ σ := pow_le_pow_right₀ (by norm_num) hσ
  refine ⟨K, g, 2 ^ σ - 1, hK0, hKh, hg, hblk, fun J => ?_, by linarith, fun σ' hσ' => ?_, hB⟩
  · have h := hcol J
    simp only [pow_zero] at h
    have h' : (colCount K J : ℝ) ≤ 1 := by exact_mod_cast h
    linarith
  · rw [sub_add_cancel]
    exact pow_lt_pow_right₀ (by norm_num) hσ'

/-- `φ ⊗ |0^w⟩ ⊗ Φ` determines `φ` when `Φ ≠ 0`. -/
lemma tensor3_cancel {n w a : ℕ} (u v : State n) (Φ : State a) (hΦ : ∃ k, Φ k ≠ 0)
    (h : tensor (tensor u (ket (0 : Qubits w))) Φ = tensor (tensor v (ket (0 : Qubits w))) Φ) :
    u = v := by
  obtain ⟨k, hk⟩ := hΦ
  ext y
  have e := congrArg (fun φ : State ((n + w) + a) => φ (Fin.append (Fin.append y 0) k)) h
  simp only [tensor_apply, Fin.append_left, Fin.append_right, ket_apply] at e
  have e' : u y * Φ k = v y * Φ k := by
    simpa using e
  exact mul_right_cancel₀ hk e'

/-- **"Exact given the catalyst" determines the operator.** -/
theorem exactOp_unique {n w B : ℕ} {C : Program ((n + w) + (B + 1))} {U U' : Op n}
    (h : ExactOp C U) (h' : ExactOp C U') : U = U' :=
  op_ext_of_ket fun y =>
    tensor3_cancel _ _ (catalyst B) ⟨0, catalyst_apply_ne_zero B 0⟩
      ((h (ket y)).symm.trans (h' (ket y)))

/-- The empty program is exact given the catalyst for the identity, hence (by `exactOp_unique`)
for no other operator. -/
theorem exactOp_nil (n w B : ℕ) : ExactOp (n := n) (w := w) (B := B) [] 1 := by
  intro φ
  rw [progOp_nil, act_one, act_one]
  rfl

/-- For `g = 1` and `B ≥ σ + τ + 6`, the error bound of Eq. (15) is below `1`; for `K = I` the
error claim therefore rules out `K̃ = 0`, since `‖I − 0‖ = 1`. -/
theorem bound15_lt_one (σ τ B : ℕ) (hB : σ + τ + 6 ≤ B) :
    16 * Real.pi * 2 ^ σ * 1 * 2 ^ τ / 2 ^ B < 1 := by
  have h1 : (2 : ℝ) ^ (σ + τ + 6) ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) hB
  have h3 : (2 : ℝ) ^ (σ + τ + 6) = 64 * (2 ^ σ * 2 ^ τ) := by
    rw [pow_add, pow_add]
    ring
  have h2 : (0 : ℝ) < 2 ^ σ * 2 ^ τ := by positivity
  rw [div_lt_iff₀ (by positivity)]
  have := Real.pi_lt_four
  nlinarith

/-- The cost bound of Eq. (14) at `Λ = B` is positive. -/
theorem bound14_pos (σ β τ B : ℕ) (hB : 1 ≤ B) : 0 < bound14 σ β τ B := by
  have h1 : (0 : ℝ) < ((2 : ℝ) ^ τ) ^ 2 * B := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    positivity
  unfold bound14
  have h2 : 0 ≤ (2 : ℝ) ^ τ * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * B) := by positivity
  have h3 : 0 ≤ Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ)) :=
    Real.sqrt_nonneg _
  linarith

end

end QAlgLib.LIUSELECT
