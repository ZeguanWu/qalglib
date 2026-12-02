import QCertBench.FIXEDPOINT.Main
import QCertBench.UNCOMPUTE.Basic

/-!
# FIXEDPOINT: sanity checks of the statement

* **The representation.** `0.101 = 5/8`; the `3`-bit representation of `0.3` is `0.010 = 1/4`
  (the truncation, not the nearest value `0.011`).
* **Non-vacuity.** The only hypotheses are `0 ≤ a < 1` (`Truncation`), `ε > 0` (`Precision`),
  `d ≥ 1` (the evaluation claims) and `0 < C ≤ λ` (the angle claims); each holds in the examples
  below. The conclusions are not trivial: at `d' = 2` the angle error is `1/2` for `C = 1/4`,
  `λ = 1/2` (`angle_error_example`), within the bound `π/4` but not negligible.
* **`d ≥ 1`.** With no input bit there is no Boolean circuit for the constant `1`
  (`no_boolCircuit_zero_inputs`): ARITH's gates have no constants.
* **`C ≤ λ`.** For `λ < C`, `C/λ > 1` is not an amplitude, and the angle saturates at `1/2`
  (`below_range`).
* **Issue FXP-1.** The printed `n = ⌈log₂ ε⌉` bits do not give precision `ε`
  (`printedPrecision_false`, with `ε = 1/4`, `a = 1/2`).
* **Issue FXP-3.** Eq. (4.52) in place, `|λ⟩ ↦ |θ̃⟩` on the displayed qubits with any work
  register returned to `|0⟩`, is impossible for `d = d' = 2`, `C = 1/4`: the eigenvalues `1/2`
  and `3/4` both give `θ̃ = 0` (`inPlace_collision`, `no_inPlace_unitary`). The statement uses
  the out-of-place form `|λ⟩|0⟩ ↦ |λ⟩|θ̃⟩` (`angle_map`).
-/

namespace QCertBench.FIXEDPOINT

open QCertBench.CIRCUIT QCertBench.ARITH Matrix

noncomputable section

/-! ## The representation -/

lemma toNat_101 : toNat (![1, 0, 1] : Qubits 3) = 5 := by
  simp [CIRCUIT.toNat, Fin.sum_univ_three]

example : fracVal (![1, 0, 1] : Qubits 3) = 5 / 8 := by
  rw [fracVal_eq, toNat_101]
  norm_num

lemma toNat_010 : toNat (![0, 1, 0] : Qubits 3) = 2 := by
  simp [CIRCUIT.toNat, Fin.sum_univ_three]

/-- The `3`-bit representation of `0.3` is `0.010 = 1/4`. -/
example : trunc 3 (3 / 10) = (![0, 1, 0] : Qubits 3) := by
  refine (eq_trunc (by norm_num) (by norm_num) _ ?_ ?_).symm <;>
    rw [fracVal_eq, toNat_010] <;> norm_num

lemma fracVal_zero (n : ℕ) : fracVal (0 : Qubits n) = 0 := by
  simp [fracVal_eq, CIRCUIT.toNat]

/-! ## Issue FXP-1: the printed number of bits -/

/-- Lin Lin's sentence as printed: `n = ⌈log₂ ε⌉` bits represent every `a ∈ [0, 1)` to additive
precision `ε` (a negative ceiling read as `0` bits). -/
def PrintedPrecision : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ a : ℝ, 0 ≤ a → a < 1 →
    a - fracVal (trunc (⌈Real.logb 2 ε⌉).toNat a) < ε

lemma fracVal_zero_bits (x : Qubits 0) : fracVal x = 0 := by
  simp [fracVal_eq, CIRCUIT.toNat]

/-- **FXP-1**: the printed formula fails for `ε = 1/4` (it gives `0` bits) and `a = 1/2`. -/
theorem printedPrecision_false : ¬ PrintedPrecision := by
  intro h
  have hlog : Real.logb 2 (1 / 4) < 0 := Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
  have hn : (⌈Real.logb 2 (1 / 4 : ℝ)⌉).toNat = 0 := by
    rw [Int.toNat_eq_zero, Int.ceil_le]
    push_cast
    exact hlog.le
  have h' := h (1 / 4) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  rw [hn, fracVal_zero_bits] at h'
  norm_num at h'

/-- The corrected formula is non-vacuous: with `ε = 1/4`, `2` bits suffice and `1` does not. -/
example : (∀ a : ℝ, 0 ≤ a → a < 1 → a - fracVal (trunc 2 a) < 1 / 4) ∧
    ¬ ∀ a : ℝ, 0 ≤ a → a < 1 → a - fracVal (trunc 1 a) < 1 / 4 := by
  refine ⟨fun a ha0 ha1 => trunc_error_lt ha0 ha1 (by norm_num), fun h => ?_⟩
  have h' := h (1 / 4) (by norm_num) (by norm_num)
  have hz : trunc 1 (1 / 4 : ℝ) = 0 :=
    (eq_trunc (by norm_num) (by norm_num) 0 (by rw [fracVal_zero]; norm_num)
      (by rw [fracVal_zero]; norm_num)).symm
  rw [hz, fracVal_zero] at h'
  norm_num at h'

/-! ## `d ≥ 1`: no Boolean circuit without inputs -/

lemma boolGates_zero_inputs : ∀ {g : ℕ}, BoolGates 0 g → g = 0
  | _, .nil => rfl
  | _, .snoc gs G => by
    have h := boolGates_zero_inputs gs
    subst h
    cases G with
    | and a _ => exact a.elim0
    | or a _ => exact a.elim0
    | not a => exact a.elim0

/-- With `d = 0` input bits there is no Boolean circuit for the constant `1` on one output bit,
so the evaluation claims assume `d ≥ 1`. -/
theorem no_boolCircuit_zero_inputs :
    ¬ ∃ (g : ℕ) (c : BoolCircuit 0 1 g), c.eval = fun _ _ => 1 := by
  rintro ⟨g, c, -⟩
  have h := boolGates_zero_inputs c.gates
  subst h
  exact (c.out 0).elim0

/-! ## The HHL angle -/

lemma arcsin_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]

lemma hhlAngle_quarter_half : hhlAngle (1 / 4) (1 / 2) = 1 / 6 := by
  unfold hhlAngle
  rw [show (1 / 4 : ℝ) / (1 / 2) = 1 / 2 by norm_num, arcsin_half]
  field_simp [Real.pi_pos.ne']

lemma trunc_two_eq_zero {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1 / 4) : trunc 2 θ = 0 :=
  (eq_trunc h0 (by linarith) 0 (by rw [fracVal_zero]; exact h0)
    (by rw [fracVal_zero]; norm_num; linarith)).symm

/-- Hypotheses of `AngleRange` and `AngleError` that hold, and an error that is not negligible:
for `C = 1/4`, `λ = 1/2`, `d' = 2`, `θ = 1/6` truncates to `0`, so `sin πθ̃ = 0` while
`C/λ = 1/2`. -/
theorem angle_error_example :
    |Real.sin (Real.pi * fracVal (trunc 2 (hhlAngle (1 / 4) (1 / 2)))) - (1 / 4) / (1 / 2)| =
      1 / 2 := by
  rw [hhlAngle_quarter_half, trunc_two_eq_zero (by norm_num) (by norm_num), fracVal_zero]
  norm_num

/-- Inputs below `C`: `C/λ > 1` is not an amplitude, and the angle saturates at `1/2`, so
`sin πθ = 1 ≠ C/λ`. -/
theorem below_range :
    1 < (1 / 2 : ℝ) / (1 / 4) ∧ hhlAngle (1 / 2) (1 / 4) = 1 / 2 ∧
      Real.sin (Real.pi * hhlAngle (1 / 2) (1 / 4)) ≠ (1 / 2) / (1 / 4) := by
  have h : Real.arcsin ((1 / 2 : ℝ) / (1 / 4)) = Real.pi / 2 :=
    Real.arcsin_of_one_le (by norm_num)
  have hθ : hhlAngle (1 / 2) (1 / 4) = 1 / 2 := by
    unfold hhlAngle
    rw [h]
    field_simp [Real.pi_pos.ne']
  refine ⟨by norm_num, hθ, ?_⟩
  rw [hθ, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-! ## Issue FXP-3: Eq. (4.52) in place -/

lemma toNat_10 : toNat (![1, 0] : Qubits 2) = 2 := by
  simp [CIRCUIT.toNat]

lemma toNat_11 : toNat (![1, 1] : Qubits 2) = 3 := by
  simp [CIRCUIT.toNat]

/-- For `d = d' = 2` and `C = 1/4`, the eigenvalue registers `|10⟩` (`λ = 1/2`) and `|11⟩`
(`λ = 3/4`) both give the angle `θ̃ = 0`. -/
theorem inPlace_collision :
    (![1, 0] : Qubits 2) ≠ ![1, 1] ∧ 1 / 4 < fracVal (![1, 0] : Qubits 2) ∧
      1 / 4 < fracVal (![1, 1] : Qubits 2) ∧
      trunc 2 (hhlAngle (1 / 4) (fracVal (![1, 0] : Qubits 2))) = 0 ∧
      trunc 2 (hhlAngle (1 / 4) (fracVal (![1, 1] : Qubits 2))) = 0 := by
  have h10 : fracVal (![1, 0] : Qubits 2) = 1 / 2 := by
    rw [fracVal_eq, toNat_10]; norm_num
  have h11 : fracVal (![1, 1] : Qubits 2) = 3 / 4 := by
    rw [fracVal_eq, toNat_11]; norm_num
  refine ⟨fun h => by simpa using congrFun h 1, by rw [h10]; norm_num, by rw [h11]; norm_num,
    ?_, ?_⟩
  · rw [h10, hhlAngle_quarter_half]
    exact trunc_two_eq_zero (by norm_num) (by norm_num)
  · rw [h11]
    have hlt : Real.arcsin ((1 / 4 : ℝ) / (3 / 4)) < Real.arcsin (1 / 2) :=
      Real.arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
    rw [arcsin_half] at hlt
    have h0 : 0 ≤ Real.arcsin ((1 / 4 : ℝ) / (3 / 4)) := Real.arcsin_nonneg.2 (by norm_num)
    have hpi := Real.pi_pos
    apply trunc_two_eq_zero
    · exact div_nonneg h0 hpi.le
    · unfold hhlAngle
      rw [div_lt_iff₀ hpi]
      linarith

lemma ket_inj {N : ℕ} {y y' : Qubits N} (h : ket y = ket y') : y = y' := by
  have h' := congrArg (fun φ : State N => φ y') h
  simp only [ket_apply] at h'
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at h'
  simp at h'

/-- **FXP-3**: no unitary on the two displayed qubits and a work register of any size `w`,
returned to `|0⟩`, maps `|λ⟩|0⟩` to `|θ̃⟩|0⟩` for every eigenvalue register above `C = 1/4`. -/
theorem no_inPlace_unitary (w : ℕ) :
    ¬ ∃ U : Op (2 + w), U ∈ unitaryGroup (Qubits (2 + w)) ℂ ∧
      ∀ x : Qubits 2, 1 / 4 < fracVal x →
        act U (ket (Fin.append x (0 : Qubits w))) =
          ket (Fin.append (trunc 2 (hhlAngle (1 / 4) (fracVal x))) (0 : Qubits w)) := by
  rintro ⟨U, hU, h⟩
  obtain ⟨hne, h1, h2, e1, e2⟩ := inPlace_collision
  have e : act U (ket (Fin.append (![1, 0] : Qubits 2) (0 : Qubits w))) =
      act U (ket (Fin.append (![1, 1] : Qubits 2) (0 : Qubits w))) := by
    rw [h _ h1, h _ h2, e1, e2]
  have e' := congrArg (act Uᴴ) e
  rw [UNCOMPUTE.act_conjTranspose_act hU, UNCOMPUTE.act_conjTranspose_act hU] at e'
  apply hne
  funext i
  have := congrFun (ket_inj e') (Fin.castAdd w i)
  simpa only [Fin.append_left] using this

end

end QCertBench.FIXEDPOINT
