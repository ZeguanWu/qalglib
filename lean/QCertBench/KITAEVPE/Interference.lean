import QCertBench.KITAEVPE.Run

/-!
# KITAEVPE: Kit (16)–(17) and the substitution of `iU`

`Ξ(U) = S Λ(U) S` maps `|0⟩|ξ⟩` to `(½(1 + λ)|0⟩ + ½(1 − λ)|1⟩)|ξ⟩` (the kickback of KICKBACK and two
Hadamards), with the probabilities of (17); `Λ(iU) = Λ(i) Λ(U)`, and with `iU` the probability of `1`
is `½(1 + sin 2πφ)`.
-/

namespace QCertBench.KITAEVPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix

noncomputable section

lemma act_H_combo (α β : ℂ) :
    act Gate.H.mat (α • ket ![0] + β • ket ![1]) =
      ((α + β) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • ket ![0] +
        ((α - β) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • ket ![1] := by
  rw [map_add, map_smul, map_smul, KICKBACK.act_H_ket0, KICKBACK.act_H_ket1]
  module

/-- `S Λ(U) S |0⟩|ξ⟩ = (½(1 + c)|0⟩ + ½(1 − c)|1⟩)|ξ⟩` when `Uξ = cξ` (Kit (16)). -/
lemma interference_state {q : ℕ} (U : Op q) (ξ : State q) (c : ℂ) (hξ : act U ξ = c • ξ) :
    act (embed (Fin.castAddEmb q) Gate.H.mat * controlled U * embed (Fin.castAddEmb q) Gate.H.mat)
        (tensor (ket ![0]) ξ) =
      tensor (((1 + c) / 2) • ket ![0] + ((1 - c) / 2) • ket ![1]) ξ := by
  rw [QFT.act_mul_apply, QFT.act_mul_apply, KICKBACK.act_H_first, KICKBACK.act_H_ket0, smul_add,
    KICKBACK.act_controlled_eigen U ξ c hξ, KICKBACK.act_H_first, act_H_combo]
  have h := inv_sqrt_two_mul_self
  have ha : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * c) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      (1 + c) / 2 := by
    linear_combination (1 + c) * h
  have hb : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ - ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * c) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      (1 - c) / 2 := by
    linear_combination (1 - c) * h
  rw [ha, hb]

lemma prob_interference {q : ℕ} (ξ : State q) (hξ1 : ‖ξ‖ = 1) (a b : ℂ) (x : Fin 2) :
    prob (measProj (Fin.castAddEmb q)) (tensor (a • ket ![0] + b • ket ![1]) ξ) ![x] =
      ‖if x = 0 then a else b‖ ^ 2 := by
  rw [prob_tensor, hξ1, one_pow, mul_one]
  fin_cases x <;> simp [ket_apply]

/-- `Λ(iU) = Λ(i) Λ(U)`, with `Λ(i)` the phase gate `diag(1, i)` on the control. -/
lemma controlled_I_smul {q : ℕ} (U : Op q) :
    controlled (Complex.I • U) =
      embed (Fin.castAddEmb q) (Gate.phase (Real.pi / 2)).mat * controlled U := by
  refine op_ext_ket fun z => ?_
  obtain ⟨x, u, rfl⟩ : ∃ (x : Qubits 1) (u : Qubits q), z = Fin.append x u :=
    ⟨_, _, (eq_append_iff z _ _).2 ⟨rfl, rfl⟩⟩
  rw [qubits1_eq x, ← tensor_ket, QFT.act_mul_apply, act_controlled_tensor, act_controlled_tensor,
    embed_castAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]
  have hP : (Gate.phase (Real.pi / 2)).mat = op1 (phaseMat (Real.pi / 2)) := rfl
  rw [hP, act_op1_ket]
  generalize x 0 = b
  fin_cases b
  · simp [phaseMat]
  · simp only [Fin.isValue, Fin.mk_one, pow_one]
    rw [act_smul, _root_.smul_apply, tensor_smul_right]
    simp [phaseMat, tensor_smul_left]

lemma exp_add_quarter (φ : ℝ) :
    Complex.I * Complex.exp (2 * Real.pi * Complex.I * φ) =
      Complex.exp (2 * Real.pi * Complex.I * ((φ + 1 / 4 : ℝ) : ℂ)) := by
  rw [show 2 * Real.pi * Complex.I * ((φ + 1 / 4 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I * φ by push_cast; ring,
    Complex.exp_add, exp_pi_div_two_mul_I]

/-- **Claim `Interference17`.** -/
theorem interference17 : Interference17 := by
  intro q U ξ φ _ hξ
  have hst := interference_state U ξ _ hξ
  have hξI : act (Complex.I • U) ξ = (Complex.I * Complex.exp (2 * Real.pi * Complex.I * φ)) • ξ := by
    rw [act_smul, _root_.smul_apply, hξ, smul_smul]
  have hstI := interference_state (Complex.I • U) ξ _ hξI
  refine ⟨hst, fun hξ1 => ?_, controlled_I_smul U, fun hξ1 => ?_⟩
  · rw [hst, prob_interference ξ hξ1, prob_interference ξ hξ1]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    constructor
    · rw [norm_div, div_pow, norm_sq_one_add_exp, Complex.norm_two]
      ring
    · rw [norm_div, div_pow, norm_sq_one_sub_exp, Complex.norm_two]
      ring
  · rw [hstI, prob_interference ξ hξ1]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [exp_add_quarter, norm_div, div_pow, norm_sq_one_sub_exp, Complex.norm_two,
      show 2 * Real.pi * (φ + 1 / 4) = 2 * Real.pi * φ + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    ring

end

end QCertBench.KITAEVPE
