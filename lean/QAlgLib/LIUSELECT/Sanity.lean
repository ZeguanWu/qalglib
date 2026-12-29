import QAlgLib.LIUSELECT.Statement
import QAlgLib.CTMODEL.Main

/-!
# LIUSELECT, part 1: sanity checks

The hypotheses of `Lemma11` can hold together for every `μ` and `κ`, and its conclusion is not
vacuous:

* `lemma11_hyps`: for all `μ`, `κ` and every `B ≥ κ + 2`, the branches `V_x = I` are unitary.
* `norm_catalyst`: the catalyst is a unit vector, and every amplitude of it is nonzero
  (`catalyst_apply_ne_zero`), so "exact given the catalyst" is not an empty condition.
* `exactGiven_unique`: (C3) determines the branches: two families of branches that the same program
  satisfies (C3) for are equal. `exactGiven_nil` shows that the empty program satisfies (C3) only for
  the identity branches.
* `errorBound_lt_two`: for `B ≥ κ + 3` the error bound `4π · 2^κ / 2^B` is below `2`, the distance
  any two unitaries are within, so the error claim says something there. (At `B = κ + 2` it is `π`.)
* `bound11_pos`: the cost bound is positive.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The hypotheses of `Lemma11` hold for every `μ`, `κ` and `B ≥ κ + 2`, with `V_x = I`. -/
theorem lemma11_hyps (μ κ B : ℕ) (hB : κ + 2 ≤ B) :
    κ + 2 ≤ B ∧ ∀ _x : Qubits μ, (1 : Op κ) ∈ unitaryGroup (Qubits κ) ℂ :=
  ⟨hB, fun _ => one_mem _⟩

/-- The amplitude of `|k⟩` in the catalyst. -/
lemma catalyst_apply (B : ℕ) (k : Qubits (B + 1)) :
    catalyst B k = ((Real.sqrt (2 ^ (B + 1)) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(2 * Real.pi * Complex.I * (toNat k : ℂ) / 2 ^ (B + 1))) := by
  simp [catalyst, ket_apply]

lemma norm_catalyst_apply (B : ℕ) (k : Qubits (B + 1)) :
    ‖catalyst B k‖ = (Real.sqrt (2 ^ (B + 1)))⁻¹ := by
  rw [catalyst_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have e : -(2 * Real.pi * Complex.I * (toNat k : ℂ) / 2 ^ (B + 1)) =
      ((-(2 * Real.pi * toNat k / 2 ^ (B + 1)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma catalyst_apply_ne_zero (B : ℕ) (k : Qubits (B + 1)) : catalyst B k ≠ 0 := by
  intro h
  have h1 := norm_catalyst_apply B k
  rw [h, norm_zero] at h1
  have h2 : 0 < (Real.sqrt (2 ^ (B + 1)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  linarith

/-- **The catalyst is a unit vector.** -/
theorem norm_catalyst (B : ℕ) : ‖catalyst B‖ = 1 := by
  have h : ‖catalyst B‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [norm_catalyst_apply]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, inv_pow, Real.sq_sqrt (by positivity)]
    push_cast
    field_simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma catalyst_ne_zero (B : ℕ) : catalyst B ≠ 0 := by
  intro h
  have := norm_catalyst B
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- `|x⟩|u⟩|0^w⟩|Φ⟩` determines `u` when `Φ ≠ 0`. -/
lemma tensor4_cancel {μ κ w a : ℕ} (x : Qubits μ) (u v : State κ) (Φ : State a)
    (hΦ : ∃ k, Φ k ≠ 0)
    (h : tensor (tensor (tensor (ket x) u) (ket (0 : Qubits w))) Φ =
      tensor (tensor (tensor (ket x) v) (ket (0 : Qubits w))) Φ) : u = v := by
  obtain ⟨k, hk⟩ := hΦ
  ext y
  have e := congrArg (fun φ : State (((μ + κ) + w) + a) =>
    φ (Fin.append (Fin.append (Fin.append x y) 0) k)) h
  simp only [tensor_apply, Fin.append_left, Fin.append_right, ket_apply] at e
  have e' : u y * Φ k = v y * Φ k := by
    simpa using e
  exact mul_right_cancel₀ hk e'

/-- **(C3) determines the branches.** -/
theorem exactGiven_unique {μ κ w B : ℕ} {C : Program (((μ + κ) + w) + (B + 1))}
    {G G' : Qubits μ → Op κ} (h : ExactGiven C G) (h' : ExactGiven C G') : G = G' :=
  funext fun x => op_ext_of_ket fun y =>
    tensor4_cancel x _ _ (catalyst B) ⟨0, catalyst_apply_ne_zero B 0⟩
      ((h x (ket y)).symm.trans (h' x (ket y)))

/-- The empty program satisfies (C3) for the identity branches, hence (by `exactGiven_unique`)
for no others. -/
theorem exactGiven_nil (μ κ w B : ℕ) :
    ExactGiven (μ := μ) (κ := κ) (w := w) (B := B) [] (fun _ => 1) := by
  intro x ψ
  rw [progOp_nil, act_one, act_one]
  rfl

/-- For `B ≥ κ + 3` the error bound of Lemma 11 is at most `π/2 < 2`. -/
theorem errorBound_lt_two (κ B : ℕ) (hB : κ + 3 ≤ B) :
    4 * Real.pi * 2 ^ κ / 2 ^ B < 2 := by
  have h1 : (2 : ℝ) ^ (κ + 3) ≤ 2 ^ B := pow_le_pow_right₀ (by norm_num) hB
  have h2 : (0 : ℝ) < 2 ^ κ := by positivity
  have h3 : (2 : ℝ) ^ (κ + 3) = 8 * 2 ^ κ := by rw [pow_add]; norm_num; ring
  rw [div_lt_iff₀ (by positivity)]
  have := Real.pi_lt_four
  nlinarith

/-- The cost bound of Lemma 11 is positive. -/
theorem bound11_pos (μ κ B : ℕ) (hB : 1 ≤ B) : 0 < bound11 μ κ B := by
  have h1 : (0 : ℝ) < ((2 : ℝ) ^ κ) ^ 2 * B := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    positivity
  have h2 : 0 ≤ (2 : ℝ) ^ κ * Real.sqrt ((2 : ℝ) ^ μ * B) := by positivity
  unfold bound11
  linarith

end

end QAlgLib.LIUSELECT
