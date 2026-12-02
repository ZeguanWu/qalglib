import QCertBench.LCU2.Basic

/-!
# LCU2: sanity checks

The hypotheses of the claims of `QCertBench.LCU2.Statement` hold together, and the definitions and
bounds are what the source says on the two degenerate cases the brief names:
* the hypotheses of `Lemma2`, `Subtract` hold for `κ = 1`, `U_a = U_b = I`, `ψ = |0⟩`, every `n`
  (`hyps_hold`); the weights `(κ, 1)` meet item LCUEXACT's hypotheses for every `κ ≥ 0`
  (`weights_ok`);
* `κ = 0`: `V_0 = [[0, −1], [1, 0]]` (`vK_zero`), and the failure bound `4κ/(κ+1)²` is `0`
  (`bound_kappa_zero`);
* `κ = 1`: `V_1 = (1/√2)[[1, −1], [1, 1]]` (`vK_one`);
* `U_a = U_b`: `Δ = 0`, so the failure bound `Δ²κ/(κ+1)²` is `0` (`bound_equal`).

Added after the proof (from `Lemma2`): with `U_a = U_b` the failure probability is exactly `0`
(`fail_zero_of_eq`); with `κ = 0` it is `0`, success is certain and leaves `|0⟩ ⊗ U_b|ψ⟩`
(`kappa_zero`).
-/

namespace QCertBench.LCU2

open Matrix QCertBench.CIRCUIT QCertBench.LCUEXACT
open scoped Matrix.Norms.L2Operator

noncomputable section

theorem hyps_hold (n : ℕ) :
    (0 : ℝ) ≤ 1 ∧ (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ ∧ ‖(ket 0 : State n)‖ = 1 := by
  refine ⟨zero_le_one, one_mem _, ?_⟩
  simp [ket]

theorem weights_ok {κ : ℝ} (hκ : 0 ≤ κ) : (∀ i, 0 ≤ weights κ i) ∧ weights κ ≠ 0 := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · fin_cases i <;> simp [weights, hκ]
  · have := congrFun h 1
    simp [weights] at this

theorem vK_zero : vK 0 = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vK]

theorem vK_one :
    vK 1 = !![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹;
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := by
  have h : Real.sqrt (1 / (1 + 1)) = (Real.sqrt 2)⁻¹ := by
    rw [show (1 : ℝ) / (1 + 1) = 2⁻¹ by norm_num, Real.sqrt_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vK, h, one_add_one_eq_two]

theorem bound_kappa_zero : 4 * (0 : ℝ) / (0 + 1) ^ 2 = 0 := by
  norm_num

theorem bound_equal (n : ℕ) (U : Op n) (κ : ℝ) : ‖U - U‖ ^ 2 * κ / (κ + 1) ^ 2 = 0 := by
  simp

/-- **Added after the proof.** `U_a = U_b`: the failure probability is exactly `0`. -/
theorem fail_zero_of_eq (n : ℕ) (κ : ℝ) (U : Op n) (ψ : State n) (hκ : 0 ≤ κ)
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hψ : ‖ψ‖ = 1) :
    prob (ancMeas n) (act (protocol κ U U) (tensor (ket 0) ψ)) 1 = 0 := by
  rw [(lemma2 n κ U U ψ hκ hU hU hψ).2.2.1, sub_self, act_zero]
  simp

/-- **Added after the proof.** `κ = 0`: failure probability `0`, success probability `1`, and the
state after success is `|0⟩ ⊗ U_b|ψ⟩`. -/
theorem kappa_zero (n : ℕ) (Ua Ub : Op n) (ψ : State n) (ha : Ua ∈ unitaryGroup (Qubits n) ℂ)
    (hb : Ub ∈ unitaryGroup (Qubits n) ℂ) (hψ : ‖ψ‖ = 1) :
    prob (ancMeas n) (act (protocol 0 Ua Ub) (tensor (ket 0) ψ)) 1 = 0 ∧
      prob (ancMeas n) (act (protocol 0 Ua Ub) (tensor (ket 0) ψ)) 0 = 1 ∧
      post (ancMeas n) (act (protocol 0 Ua Ub) (tensor (ket 0) ψ)) 0 = tensor (ket 0) (act Ub ψ) := by
  obtain ⟨_, _, h1, _, _, _, h0, hpost⟩ := lemma2 n 0 Ua Ub ψ le_rfl ha hb hψ
  have hUb : ‖act Ub ψ‖ = 1 := by rw [norm_act_of_mem hb, hψ]
  have hz : ((0 : ℝ) : ℂ) • Ua + Ub = Ub := by simp
  rw [hz] at h0 hpost
  have hp0 : prob (ancMeas n) (act (protocol 0 Ua Ub) (tensor (ket 0) ψ)) 0 = 1 := by
    rw [h0, hUb]
    norm_num
  refine ⟨by rw [h1]; simp, hp0, ?_⟩
  rw [hpost (by rw [hp0]; exact one_ne_zero), hUb]
  simp

end

end QCertBench.LCU2
