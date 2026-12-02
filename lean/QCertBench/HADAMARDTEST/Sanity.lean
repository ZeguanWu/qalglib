import QCertBench.HADAMARDTEST.Basic

/-!
# HADAMARDTEST: sanity checks (not part of the proof)

* The hypotheses of every claim in `Statement` can hold together, for every number of qubits
  (AGENTS.md §3 step 2.3).
* The probabilities are cross-checked against an independent computation: for an eigenvector of
  `U`, the state of Fig. 3.1 is the state of CEMM (1.2), which item `KICKBACK` (accepted
  2026-10-28) proved in `interference`. The checks compute the outcome probabilities from that
  state and compare them with the right-hand sides of `RealTest`, `ImagTest`, `ImagTestS` and
  `SwapTest`:
  - `U = I`: probability 1;
  - `U = Z` (CIRCUIT's `R_π`) on `|1⟩`: probability 0;
  - `U = S` on `|1⟩`: Fig. 3.2 with `S†` gives probability 1, and with `S` probability 0, so the
    sign convention of (3.6) is the one with `S†`;
  - Lin Lin Eq. (3.12): with `S` in place of `S†` and `U|ψ⟩ = e^{i2πφ}|ψ⟩`,
    `p(1) = ½(1 + sin(2πφ))`;
  - the SWAP test with `φ = ψ`: probability 1 (directly for one-qubit registers, where
    `regSwap 1` is CIRCUIT's `SWAP` gate; the formula for every `n`).
* Small checks that the definitions say what the source says.

These checks use only the statement's definitions and accepted lemmas of CIRCUIT and KICKBACK.
Their helper lemmas (`act_proj'`, `act_onControl`, `controlProb_tensor`, `inner_eigen`,
`smul_one_mem_unitaryGroup`) were written here before the freeze and moved unchanged to
`QCertBench.HADAMARDTEST.Basic` after it, so that the root import of both modules does not
declare them twice; none of the claims' proofs is used here.
-/

namespace QCertBench.HADAMARDTEST

open QCertBench.CIRCUIT QCertBench.KICKBACK Matrix
open scoped Kronecker InnerProductSpace

noncomputable section

variable {k : ℕ}

/-! ## The hypotheses can hold -/

/-- `RealTest`, `ImagTest`, `ImagTestS` and `Combined`: for every `k`, the identity is unitary and
`|0…0⟩` is a state. -/
theorem hypotheses_hold (k : ℕ) :
    (1 : Op k) ∈ unitaryGroup (Qubits k) ℂ ∧ ‖ket (0 : Qubits k)‖ = 1 :=
  ⟨one_mem _, norm_ket 0⟩

/-- `SwapTest`: for every `n`, two states of `n` qubits exist. -/
theorem swap_hypotheses_hold (n : ℕ) : ∃ φ ψ : State n, ‖φ‖ = 1 ∧ ‖ψ‖ = 1 :=
  ⟨ket 0, ket 0, norm_ket 0, norm_ket 0⟩

/-! ## Measuring the control qubit of a product state -/

/-- The state of CEMM (1.2), as KICKBACK proves it, measured on the control qubit. -/
lemma controlProb_interference (u : State k) (hu : ‖u‖ = 1) (φ : ℝ) :
    controlProb (tensor (Complex.exp ((φ / 2 : ℝ) * Complex.I) •
        ((Real.cos (φ / 2) : ℂ) • ket ![0] - (Complex.I * Real.sin (φ / 2)) • ket ![1])) u) 0 =
        Real.cos (φ / 2) ^ 2 ∧
      controlProb (tensor (Complex.exp ((φ / 2 : ℝ) * Complex.I) •
        ((Real.cos (φ / 2) : ℂ) • ket ![0] - (Complex.I * Real.sin (φ / 2)) • ket ![1])) u) 1 =
        Real.sin (φ / 2) ^ 2 := by
  have h01 : (![0] : Qubits 1) ≠ ![1] := vec1_zero_ne_one
  set E : ℂ := Complex.exp ((φ / 2 : ℝ) * Complex.I) with hEdef
  have hE : ‖E‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hv0 : (E • ((Real.cos (φ / 2) : ℂ) • ket ![0] - (Complex.I * Real.sin (φ / 2)) • ket ![1]))
      ![0] = E * Real.cos (φ / 2) := by
    simp [ket_apply, h01]
  have hv1 : (E • ((Real.cos (φ / 2) : ℂ) • ket ![0] - (Complex.I * Real.sin (φ / 2)) • ket ![1]))
      ![1] = E * (-(Complex.I * Real.sin (φ / 2))) := by
    simp [ket_apply, h01.symm]
  constructor
  · rw [controlProb_tensor, hu, hv0, norm_mul, hE, Complex.norm_real, Real.norm_eq_abs, one_mul,
      sq_abs, one_pow, mul_one]
  · rw [controlProb_tensor, hu, hv1, norm_mul, hE, norm_neg, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, one_mul, one_mul, sq_abs, one_pow, mul_one]

/-! ## The real test against KICKBACK -/

/-- **Fig. 3.1 on an eigenvector.** If `U|u⟩ = e^{iφ}|u⟩`, KICKBACK's `interference` gives the
state of Fig. 3.1, whose outcome 0 has probability `cos²(φ/2)`; the right-hand side of (3.3) in
`RealTest` is the same number. -/
theorem real_eigen_check (U : Op k) (u : State k) (φ : ℝ) (hU : U ∈ unitaryGroup (Qubits k) ℂ)
    (hu : ‖u‖ = 1) (h : act U u = Complex.exp (φ * Complex.I) • u) :
    controlProb (act (realTest U) (tensor (ket ![0]) u)) 0 = Real.cos (φ / 2) ^ 2 ∧
    (1 + (⟪u, act U u⟫_ℂ).re) / 2 = Real.cos (φ / 2) ^ 2 := by
  constructor
  · have hI := (interference k U u φ hU h).2.2
    rw [realTest, onControl, hI]
    exact (controlProb_interference u hu φ).1
  · rw [h, inner_eigen hu, Complex.exp_ofReal_mul_I_re, Real.cos_sq (φ / 2),
      show 2 * (φ / 2) = φ by ring]
    ring

/-- `U = I`: outcome 0 is certain, and (3.3) gives 1. -/
theorem check_identity (u : State k) (hu : ‖u‖ = 1) :
    controlProb (act (realTest (1 : Op k)) (tensor (ket ![0]) u)) 0 = 1 ∧
    (1 + (⟪u, act (1 : Op k) u⟫_ℂ).re) / 2 = 1 := by
  have h : act (1 : Op k) u = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • u := by
    rw [act_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rfl
  obtain ⟨h1, h2⟩ := real_eigen_check 1 u 0 (one_mem _) hu h
  rw [zero_div, Real.cos_zero, one_pow] at h1 h2
  exact ⟨h1, h2⟩

/-- `U = Z` (CIRCUIT's phase gate `R_π`) on `|1⟩`: outcome 0 never occurs, and (3.3) gives 0. -/
theorem check_Z :
    controlProb (act (realTest (Gate.phase Real.pi).mat) (tensor (ket ![0]) (ket ![1]))) 0 = 0 ∧
    (1 + (⟪ket ![1], act (Gate.phase Real.pi).mat (ket ![1])⟫_ℂ).re) / 2 = 0 := by
  have h := (gate_actions.2.2.1 Real.pi).2
  obtain ⟨h1, h2⟩ := real_eigen_check _ (ket ![1]) Real.pi (gates_unitary 1 _).1 (norm_ket _) h
  rw [Real.cos_pi_div_two, zero_pow two_ne_zero] at h1 h2
  exact ⟨h1, h2⟩

/-! ## The imaginary test against KICKBACK -/

/-- **Fig. 3.2 with the phase gate `R_θ` on an eigenvector.** If `U|u⟩ = e^{iφ}|u⟩`, the state
before the last Hadamard is `(1/√2)(|0⟩ + e^{i(θ+φ)}|1⟩)|u⟩`, which is the state of CEMM (1.2)
before its last Hadamard for the unitary `e^{i(θ+φ)} I`; KICKBACK's `interference` then gives
`p(0) = cos²((θ+φ)/2)` and `p(1) = sin²((θ+φ)/2)`. -/
theorem phase_eigen_check (U : Op k) (u : State k) (φ θ : ℝ)
    (_hU : U ∈ unitaryGroup (Qubits k) ℂ) (hu : ‖u‖ = 1)
    (h : act U u = Complex.exp (φ * Complex.I) • u) :
    controlProb (act (phaseTest (Gate.phase θ) U) (tensor (ket ![0]) u)) 0 =
        Real.cos ((θ + φ) / 2) ^ 2 ∧
    controlProb (act (phaseTest (Gate.phase θ) U) (tensor (ket ![0]) u)) 1 =
        Real.sin ((θ + φ) / 2) ^ 2 := by
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hs
  set e : ℂ := Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) with he
  have hθφ : Complex.exp (θ * Complex.I) * Complex.exp (φ * Complex.I) = e := by
    rw [he, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- the state before the last Hadamard
  have hpre : act (controlled U * onControl (Gate.phase θ) * onControl Gate.H)
      (tensor (ket ![0]) u) = tensor (s • (ket ![0] + e • ket ![1])) u := by
    rw [act_mul_apply, act_mul_apply, act_onControl, act_H_ket0, act_onControl, map_smul, map_add,
      (gate_actions.2.2.1 θ).1, (gate_actions.2.2.1 θ).2, smul_add, smul_smul,
      act_controlled_eigen U u _ h, ← hθφ, mul_assoc, ← smul_smul s, ← smul_add]
  -- the same state from KICKBACK's `interference` for `e I`
  have he1 : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
  have hV : act (e • (1 : Op k)) u = Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) • u := by
    rw [act_smul, act_one]
    rfl
  obtain ⟨_, hI2, hI3⟩ := interference k (e • (1 : Op k)) u (θ + φ)
    (smul_one_mem_unitaryGroup he1) hV
  have hpost : act (phaseTest (Gate.phase θ) U) (tensor (ket ![0]) u) =
      tensor (Complex.exp (((θ + φ) / 2 : ℝ) * Complex.I) •
        ((Real.cos ((θ + φ) / 2) : ℂ) • ket ![0] -
          (Complex.I * Real.sin ((θ + φ) / 2)) • ket ![1])) u := by
    rw [← hI3, mul_assoc, act_mul_apply, hI2, phaseTest, mul_assoc, mul_assoc, act_mul_apply,
      ← mul_assoc, hpre]
    rfl
  rw [hpost]
  exact controlProb_interference u hu (θ + φ)

/-- `U = S` on `|1⟩` (`⟨1|S|1⟩ = i`). Fig. 3.2 with `S†` gives outcome 0 with probability 1, as
(3.6) says; with `S` the probability is 0, as `ImagTestS` says. -/
theorem check_S :
    controlProb (act (phaseTest gateSdag gateS.mat) (tensor (ket ![0]) (ket ![1]))) 0 = 1 ∧
    (1 + (⟪ket ![1], act gateS.mat (ket ![1])⟫_ℂ).im) / 2 = 1 ∧
    controlProb (act (phaseTest gateS gateS.mat) (tensor (ket ![0]) (ket ![1]))) 0 = 0 ∧
    (1 - (⟪ket ![1], act gateS.mat (ket ![1])⟫_ℂ).im) / 2 = 0 := by
  have h := (gate_actions.2.2.1 (Real.pi / 2)).2
  have hU := (gates_unitary 1 gateS).1
  have hS1 : act gateS.mat (ket ![1]) = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) •
      ket ![1] := h
  have him : (⟪ket ![1], act gateS.mat (ket ![1])⟫_ℂ).im = 1 := by
    rw [hS1, inner_eigen (norm_ket _), Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  refine ⟨?_, by rw [him]; norm_num, ?_, by rw [him]; norm_num⟩
  · have := (phase_eigen_check gateS.mat (ket ![1]) (Real.pi / 2) (-(Real.pi / 2)) hU
      (norm_ket _) hS1).1
    rw [show (-(Real.pi / 2) + Real.pi / 2) / 2 = 0 by ring, Real.cos_zero, one_pow] at this
    exact this
  · have := (phase_eigen_check gateS.mat (ket ![1]) (Real.pi / 2) (Real.pi / 2) hU
      (norm_ket _) hS1).1
    rw [show (Real.pi / 2 + Real.pi / 2) / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two,
      zero_pow two_ne_zero] at this
    exact this

/-- **Lin Lin Eq. (3.12)** (Example 3.3): with `S` in place of `S†` in Fig. 3.2 and
`U|ψ⟩ = e^{i2πφ}|ψ⟩`, the probability of measuring 1 is `½(1 + sin(2πφ))`. -/
theorem check_eq_3_12 (U : Op k) (u : State k) (φ : ℝ) (hU : U ∈ unitaryGroup (Qubits k) ℂ)
    (hu : ‖u‖ = 1) (h : act U u = Complex.exp (((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I) • u) :
    controlProb (act (phaseTest gateS U) (tensor (ket ![0]) u)) 1 =
      (1 + Real.sin (2 * Real.pi * φ)) / 2 := by
  rw [show phaseTest gateS U = phaseTest (Gate.phase (Real.pi / 2)) U from rfl,
    (phase_eigen_check U u (2 * Real.pi * φ) (Real.pi / 2) hU hu h).2, Real.sin_sq, Real.cos_sq,
    show 2 * ((Real.pi / 2 + 2 * Real.pi * φ) / 2) = 2 * Real.pi * φ + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two]
  ring

/-! ## The SWAP test -/

lemma pairWires_zero_one : pairWires (0 : Fin 1) = Function.Embedding.refl (Fin 2) := by
  ext j
  fin_cases j <;> rfl

/-- For one-qubit registers the swap of the two registers is CIRCUIT's `SWAP` gate. -/
theorem regSwap_one : regSwap 1 = swapMat := by
  have hl : List.finRange 1 = [0] := rfl
  rw [regSwap, swapCircuit, hl, List.map_singleton, Circuit.eval, Circuit.eval,
    one_mul, Instr.eval, pairWires_zero_one, embed_refl]
  rfl

/-- `regSwap n` is a circuit of `n` SWAP gates. -/
theorem swapCircuit_size (n : ℕ) : (swapCircuit n).size = n := by
  simp [swapCircuit, Circuit.size]

/-- The SWAP test with `φ = ψ` on one-qubit registers holding `|a⟩|a⟩`: outcome 0 is certain
(computed through KICKBACK), and both right-hand sides of (3.7) are 1. -/
theorem check_swap_equal (a : Fin 2) :
    controlProb (act (realTest (regSwap 1)) (tensor (ket ![0]) (tensor (ket ![a]) (ket ![a]))))
        0 = 1 ∧
    (1 + (⟪tensor (ket ![a]) (ket ![a]), tensor (ket ![a]) (ket ![a])⟫_ℂ).re) / 2 = 1 ∧
    (1 + ‖⟪(ket ![a] : State 1), ket ![a]⟫_ℂ‖ ^ 2) / 2 = 1 := by
  have hab : tensor (ket ![a]) (ket ![a]) = ket ![a, a] := by
    rw [tensor_ket, ← vec2_eq_append]
  have h : act (regSwap 1) (tensor (ket ![a]) (ket ![a])) =
      Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • tensor (ket ![a]) (ket ![a]) := by
    have hs : act swapMat (ket ![a, a]) = ket ![a, a] := gate_actions.2.2.2.2.2 a a
    rw [regSwap_one, hab, hs, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul]
  have hU : regSwap 1 ∈ unitaryGroup (Qubits (1 + 1)) ℂ := by
    rw [regSwap_one]
    exact (gates_unitary 2 Gate.SWAP).1
  have hu : ‖tensor (ket ![a]) (ket ![a])‖ = 1 := by
    rw [norm_tensor, norm_ket, one_mul]
  have h1 := (real_eigen_check (regSwap 1) _ 0 hU hu h).1
  rw [zero_div, Real.cos_zero, one_pow] at h1
  refine ⟨h1, ?_, ?_⟩
  · rw [inner_self_eq_norm_sq_to_K, hu]
    norm_num
  · rw [inner_self_eq_norm_sq_to_K, norm_ket]
    norm_num

/-- The right-hand sides of (3.7) for `φ = ψ`, for every `n`, are 1. -/
theorem swap_formula_equal (n : ℕ) (ψ : State n) (hψ : ‖ψ‖ = 1) :
    (1 + (⟪tensor ψ ψ, tensor ψ ψ⟫_ℂ).re) / 2 = 1 ∧ (1 + ‖⟪ψ, ψ⟫_ℂ‖ ^ 2) / 2 = 1 := by
  constructor
  · rw [inner_self_eq_norm_sq_to_K, norm_tensor, hψ]
    norm_num
  · rw [inner_self_eq_norm_sq_to_K, hψ]
    norm_num

/-- For orthogonal states the right-hand side of (3.7) is `½`: the SWAP test distinguishes. -/
theorem swap_formula_orthogonal (n : ℕ) (φ ψ : State n) (h : ⟪φ, ψ⟫_ℂ = 0) :
    (1 + ‖⟪φ, ψ⟫_ℂ‖ ^ 2) / 2 = 1 / 2 := by
  rw [h]
  norm_num

/-! ## Definitions -/

/-- `S†` is CIRCUIT's phase gate `R_{-π/2}`. -/
theorem gateSdag_eq : gateSdag = Gate.phase (-(Real.pi / 2)) :=
  rfl

/-- Fig. 3.2's operator with `g = R_0 = I` is Fig. 3.1's. -/
theorem phaseTest_phase_zero (U : Op k) : phaseTest (Gate.phase 0) U = realTest U := by
  have h1 : onControl (k := k) (Gate.phase 0) = 1 := by
    have : (Gate.phase 0).mat = 1 := by
      show op1 (phaseMat 0) = 1
      rw [← op1_one]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [phaseMat]
    rw [onControl, this, embed_one]
  rw [phaseTest, h1, mul_one, realTest]

end

end QCertBench.HADAMARDTEST
