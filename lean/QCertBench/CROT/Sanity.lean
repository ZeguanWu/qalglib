import QCertBench.CROT.Main
import QCertBench.FIXEDPOINT.Sanity

/-!
# CROT: sanity checks of the statement

* **Lin Lin's circuit for `d = 1`.** `R_y(π)` controlled by the only bit maps `|1⟩|0⟩` to
  `|1⟩|1⟩` (`rotCircuit_one`): the value `1/2` gives `cos(π/2)|0⟩ + sin(π/2)|1⟩`.
* **Non-vacuity.** `ControlledRotation`, `MultiplexedRotation` and `ComputedRotation` have no
  hypotheses beyond the data. `AmplitudeRotation` and `EigenvalueInversion` need `d ≥ 1` and, for
  the bounds, `0 ≤ a ≤ 1` or `0 < C ≤ λ`: with `d = d' = 1`, `λ = fracVal` and `C = 1/2`, the
  register `|1⟩` holds `λ = 1/2 = C`, the angle `1/2` is exact with one bit, and the inversion is
  exact, `|λ⟩|0⟩ ↦ |λ⟩|1⟩` (`exact_inversion_example`).
* **The error is not negligible for small `d'`.** For `C = 1/4`, `λ = 1/2`, `d' = 2` the
  rotation gives the amplitude `0` instead of `C/λ = 1/2` (`inversion_error_example`), within
  the bound `π/4`.
* **Issue CROT-1.** Dervovic (71)'s `θ = arccos(C/λ̃)` does not give (70): at `C/λ̃ = 1` the
  rotation `exp(-iθσ_y)|0⟩` is `|0⟩`, while (70) is `|1⟩` (`dervovic_arccos_false`); with
  `arcsin` it gives (70) for every `C/λ̃ ∈ [-1, 1]` (`rotState_arcsin`).
* **Issue HI1 (signed eigenvalues).** For a negative decoded value `λ < 0` and `C > 0`, the
  angle register is `0` and the flag stays `|0⟩` (`negative_eigenvalue_no_inversion`): the
  statement claims the inversion only where `0 < C ≤ λ`. A signed decoding is item `hhl`'s.
-/

namespace QCertBench.CROT

open QCertBench.CIRCUIT QCertBench.FIXEDPOINT Matrix

noncomputable section

lemma fracVal_one1 : fracVal (![1] : Qubits 1) = 1 / 2 := by
  simp [fracVal_eq, CIRCUIT.toNat]

lemma rotState_pi_div_two : rotState (Real.pi / 2) = ket ![1] := by
  simp [rotState]

/-- Lin Lin's circuit for `d = 1`: `|1⟩|0⟩ ↦ |1⟩|1⟩`. -/
theorem rotCircuit_one :
    act (Circuit.eval (fun _ g => g.mat) (rotCircuit Real.pi 1)) (tensor (ket ![1]) (ket ![0])) =
      tensor (ket ![1]) (ket ![1]) := by
  rw [(controlled_rotation Real.pi 1).2.2.2.2 ![1], fracVal_one1,
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, rotState_pi_div_two]

lemma hhlAngle_half_half : hhlAngle (1 / 2) (1 / 2) = 1 / 2 := by
  unfold hhlAngle
  rw [div_self (by norm_num), Real.arcsin_one]
  field_simp [Real.pi_pos.ne']

lemma trunc_one_half : trunc 1 (1 / 2) = (![1] : Qubits 1) :=
  (eq_trunc (by norm_num) (by norm_num) _ (by rw [fracVal_one1]) (by rw [fracVal_one1]; norm_num)).symm

/-- The hypotheses of `EigenvalueInversion` hold together, and its exact case occurs: `d = d' = 1`,
`λ = fracVal`, `C = 1/2`, register `|1⟩` (`λ = 1/2`). The angle `1/2` is exact with one bit, the
amplitude is `C/λ = 1`, and the output is `|1⟩`. -/
theorem exact_inversion_example :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ fracVal (![1] : Qubits 1) ∧
      fracVal (trunc 1 (hhlAngle (1 / 2) (fracVal (![1] : Qubits 1)))) =
        hhlAngle (1 / 2) (fracVal (![1] : Qubits 1)) ∧
      ampSin 1 ((1 / 2) / fracVal (![1] : Qubits 1)) = 1 ∧ invState 1 = ket ![1] := by
  rw [fracVal_one1, hhlAngle_half_half, trunc_one_half, fracVal_one1]
  refine ⟨by norm_num, le_refl _, rfl, ?_, by simp [invState]⟩
  rw [ampSin, ampAngle, div_self (by norm_num), Real.arcsin_one,
    show Real.pi / 2 / Real.pi = 1 / 2 by field_simp [Real.pi_pos.ne'], trunc_one_half,
    fracVal_one1, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]

/-- For `C = 1/4`, `λ = 1/2`, `d' = 2`, the amplitude is `0`, not `C/λ = 1/2`. -/
theorem inversion_error_example :
    ampSin 2 ((1 / 4) / (1 / 2)) = 0 ∧ (1 / 4 : ℝ) / (1 / 2) = 1 / 2 := by
  have h : ampAngle 2 ((1 / 4) / (1 / 2)) = trunc 2 (hhlAngle (1 / 4) (1 / 2)) := rfl
  refine ⟨?_, by norm_num⟩
  rw [ampSin, h, hhlAngle_quarter_half, trunc_two_eq_zero (by norm_num) (by norm_num), fracVal_zero,
    mul_zero, Real.sin_zero]

/-- **Issue CROT-1**: Dervovic (71) as printed, `θ = arccos(C/λ̃)` with `exp(-iθσ_y)|0⟩ =
cos θ|0⟩ + sin θ|1⟩`, does not give (70) at `C/λ̃ = 1`. -/
theorem dervovic_arccos_false : rotState (Real.arccos 1) ≠ invState 1 := by
  rw [Real.arccos_one]
  intro h
  have h1 := congrArg (fun φ : State 1 => φ ![1]) h
  simp [rotState, invState, ket_apply] at h1

/-- With `θ = arcsin(C/λ̃)` the rotation gives (70) for every `C/λ̃ ∈ [-1, 1]`. -/
theorem rotState_arcsin {t : ℝ} (h0 : -1 ≤ t) (h1 : t ≤ 1) :
    rotState (Real.arcsin t) = invState t := by
  rw [rotState, invState, Real.cos_arcsin, Real.sin_arcsin h0 h1]

/-- **Issue HI1**: a negative decoded eigenvalue gives the angle `0` and no inversion. -/
theorem negative_eigenvalue_no_inversion (d' : ℕ) {C l : ℝ} (hC : 0 < C) (hl : l < 0) :
    ampSin d' (C / l) = 0 := by
  have ha : Real.arcsin (C / l) / Real.pi < 0 :=
    div_neg_of_neg_of_pos (Real.arcsin_lt_zero.2 (div_neg_of_pos_of_neg hC hl)) Real.pi_pos
  rw [ampSin, ampAngle, fracVal_trunc_of_neg ha, mul_zero, Real.sin_zero]

end

end QCertBench.CROT
