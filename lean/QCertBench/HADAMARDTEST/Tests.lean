import QCertBench.HADAMARDTEST.Basic

/-!
# HADAMARDTEST: the real and imaginary Hadamard tests

Proofs of `PhaseGate`, `RealTest`, `ImagTest`, `ImagTestS` and `Combined` of
`QCertBench.HADAMARDTEST.Statement`, by Lin Lin's computation (§3.1, the display before (3.3)):
linearity, `H|0⟩`, `H|1⟩` and `R_θ` on basis states (CIRCUIT's `GateActions`), controlled-`U` on
`|a⟩|v⟩` (CIRCUIT's `act_controlled_tensor`), then the Born rule on the control qubit.
-/

namespace QCertBench.HADAMARDTEST

open QCertBench.CIRCUIT QCertBench.KICKBACK Matrix
open scoped InnerProductSpace

noncomputable section

variable {k : ℕ}

/-! ## The phase gate -/

lemma exp_pi_div_two_I : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two, Complex.I_re]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two, Complex.I_im]

lemma exp_neg_pi_div_two_I :
    Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_two, Complex.neg_re,
      Complex.I_re, neg_zero]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two, Complex.neg_im,
      Complex.I_im]

theorem phase_gate : PhaseGate := by
  refine ⟨?_, ?_, (gates_unitary 1 gateS).2⟩
  · show op1 (phaseMat (Real.pi / 2)) = _
    rw [phaseMat, exp_pi_div_two_I]
  · show op1 (phaseMat (-(Real.pi / 2))) = _
    rw [phaseMat, exp_neg_pi_div_two_I]

/-! ## The states -/

/-- Fig. 3.2 with the phase gate `R_θ` after the first Hadamard maps `|0⟩|ψ⟩` to
`½|0⟩(ψ + e^{iθ}Uψ) + ½|1⟩(ψ - e^{iθ}Uψ)`. -/
lemma phaseTest_state (θ : ℝ) (U : Op k) (ψ : State k) :
    act (phaseTest (Gate.phase θ) U) (tensor (ket ![0]) ψ) =
      (1 / 2 : ℂ) • tensor (ket ![0]) (ψ + Complex.exp (θ * Complex.I) • act U ψ) +
        (1 / 2 : ℂ) • tensor (ket ![1]) (ψ - Complex.exp (θ * Complex.I) • act U ψ) := by
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hs
  set e : ℂ := Complex.exp (θ * Complex.I) with he
  have hss : s * s = 1 / 2 := inv_sqrt_two_mul_self
  have hg : act (Gate.phase θ).mat (s • (ket ![0] + ket ![1])) = s • ket ![0] + (s * e) • ket ![1] := by
    rw [map_smul, map_add, (gate_actions.2.2.1 θ).1, (gate_actions.2.2.1 θ).2, smul_add,
      smul_smul]
  rw [phaseTest, act_mul_apply, act_mul_apply, act_mul_apply, act_onControl, act_H_ket0,
    act_onControl, hg, act_controlled_superpos, map_add, map_smul, map_smul, act_onControl,
    act_onControl, act_H_ket0, act_H_ket1, ← hss]
  simp only [tensor_smul_left, tensor_add_left, tensor_sub_left, tensor_add_right,
    tensor_sub_right, tensor_smul_right]
  module

/-! ## The real test -/

theorem real_test : RealTest := by
  intro k U ψ hU
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hs
  have hss : s * s = 1 / 2 := inv_sqrt_two_mul_self
  have h1 : act (onControl Gate.H) (tensor (ket ![0]) ψ) = tensor (s • (ket ![0] + ket ![1])) ψ :=
    by rw [act_onControl, act_H_ket0]
  have h2 : act (controlled U * onControl Gate.H) (tensor (ket ![0]) ψ) =
      s • (tensor (ket ![0]) ψ + tensor (ket ![1]) (act U ψ)) := by
    rw [act_mul_apply, h1, smul_add s (ket ![0]) (ket ![1]), act_controlled_superpos, smul_add]
  have h3 : act (realTest U) (tensor (ket ![0]) ψ) =
      (1 / 2 : ℂ) • tensor (ket ![0]) (ψ + act U ψ) +
        (1 / 2 : ℂ) • tensor (ket ![1]) (ψ - act U ψ) := by
    rw [realTest, mul_assoc, act_mul_apply, h2, map_smul, map_add, act_onControl, act_onControl,
      act_H_ket0, act_H_ket1, ← hss]
    simp only [tensor_smul_left, tensor_add_left, tensor_sub_left, tensor_add_right,
      tensor_sub_right]
    module
  refine ⟨h1, h2, h3, fun hψ => ⟨?_, ?_⟩⟩
  · have hv : ‖act U ψ‖ = 1 := by rw [norm_act_unitary hU, hψ]
    have := controlProb_branches ψ (act U ψ) 1 norm_one hψ hv
    rw [one_smul, one_mul] at this
    rw [h3, this]
  · have hle : ‖⟪ψ, act U ψ⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪ψ, act U ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖act U ψ‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [norm_act_unitary hU, hψ, one_mul]
    exact abs_le.1 ((Complex.abs_re_le_norm _).trans hle)

/-! ## The imaginary tests -/

theorem imag_test : ImagTest := by
  intro k U ψ hU
  have hstate := phaseTest_state (-(Real.pi / 2)) U ψ
  rw [exp_neg_pi_div_two_I] at hstate
  have hS : phaseTest gateSdag U = phaseTest (Gate.phase (-(Real.pi / 2))) U := rfl
  refine ⟨?_, fun hψ => ?_⟩
  · rw [hS, hstate, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
  · have hv : ‖act U ψ‖ = 1 := by rw [norm_act_unitary hU, hψ]
    rw [hS, hstate, controlProb_branches ψ (act U ψ) _ (by rw [norm_neg, Complex.norm_I]) hψ hv]
    congr 2
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]

theorem imag_test_S : ImagTestS := by
  intro k U ψ hU
  have hstate := phaseTest_state (Real.pi / 2) U ψ
  rw [exp_pi_div_two_I] at hstate
  have hS : phaseTest gateS U = phaseTest (Gate.phase (Real.pi / 2)) U := rfl
  refine ⟨by rw [hS, hstate], fun hψ => ?_⟩
  have hv : ‖act U ψ‖ = 1 := by rw [norm_act_unitary hU, hψ]
  rw [hS, hstate, controlProb_branches ψ (act U ψ) _ Complex.norm_I hψ hv, Complex.I_mul_re]
  ring

/-! ## Combining the two tests -/

theorem combined : Combined := by
  intro k U ψ hU hψ
  rw [((real_test k U ψ hU).2.2.2 hψ).1, (imag_test k U ψ hU).2 hψ]
  rw [show (2 * ((1 + (⟪ψ, act U ψ⟫_ℂ).re) / 2) - 1 : ℝ) = (⟪ψ, act U ψ⟫_ℂ).re by ring,
    show (2 * ((1 + (⟪ψ, act U ψ⟫_ℂ).im) / 2) - 1 : ℝ) = (⟪ψ, act U ψ⟫_ℂ).im by ring,
    Complex.re_add_im]

end

end QCertBench.HADAMARDTEST
