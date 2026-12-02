import QCertBench.KICKBACK.Main

/-!
# KICKBACK: sanity checks (not part of the proof)

* The hypotheses of every claim in `Statement` can hold together, for every number of qubits and
  every phase the sources allow (AGENTS.md §3 step 2.3).
* The conclusions are not trivial: a kicked-back phase really changes the state.
* Small checks that the definitions say what the sources say.
-/

namespace QCertBench.KICKBACK

open QCertBench.CIRCUIT Matrix
open scoped Kronecker

noncomputable section

/-! ## The hypotheses can hold -/

/-- A complex number of modulus one gives a unitary scalar `c I` on any number of qubits. -/
lemma smul_one_mem_unitaryGroup (k : ℕ) {c : ℂ} (hc : ‖c‖ = 1) :
    c • (1 : Op k) ∈ unitaryGroup (Qubits k) ℂ := by
  rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one, Complex.star_def,
    Complex.mul_conj', hc]
  simp

lemma norm_exp_two_pi_I (φ : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * φ)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

lemma act_smul_one_apply {k : ℕ} (c : ℂ) (ψ : State k) : act (c • (1 : Op k)) ψ = c • ψ := by
  rw [act_smul, act_one]
  rfl

/-- `Kickback` and `KickbackPow`: for every number `k` of target qubits and every phase `φ`, the
unitary `e^{2πiφ} I` has the unit eigenvector `|0…0⟩` with eigenvalue `e^{2πiφ}`. -/
example (k : ℕ) (φ : ℝ) :
    let U : Op k := Complex.exp (2 * Real.pi * Complex.I * φ) • 1
    U ∈ unitaryGroup (Qubits k) ℂ ∧ ‖ket (fun _ => 0 : Qubits k)‖ = 1 ∧
      act U (ket fun _ => 0) = Complex.exp (2 * Real.pi * Complex.I * φ) • ket fun _ => 0 :=
  ⟨smul_one_mem_unitaryGroup k (norm_exp_two_pi_I φ), norm_ket _, act_smul_one_apply _ _⟩

/-- The same with an elementary gate: `|1⟩` is an eigenvector of the phase gate `R_{2πφ}` with
eigenvalue `e^{2πiφ}` (de Wolf §1.4, through CIRCUIT's `GateActions`). -/
example (φ : ℝ) :
    (Gate.phase (2 * Real.pi * φ)).mat ∈ unitaryGroup (Qubits 1) ℂ ∧
      act (Gate.phase (2 * Real.pi * φ)).mat (ket ![1]) =
        Complex.exp (2 * Real.pi * Complex.I * φ) • ket ![1] := by
  refine ⟨(gates_unitary 1 _).1, ?_⟩
  rw [(gate_actions.2.2.1 _).2]
  congr 2
  push_cast
  ring

/-- `Interference`: for every `k` and `φ`, the unitary `e^{iφ} I` has the eigenvalue `e^{iφ}`. -/
example (k : ℕ) (φ : ℝ) :
    let U : Op k := Complex.exp (φ * Complex.I) • 1
    U ∈ unitaryGroup (Qubits k) ℂ ∧
      act U (ket fun _ => 0) = Complex.exp (φ * Complex.I) • ket fun _ => 0 :=
  ⟨smul_one_mem_unitaryGroup k (Complex.norm_exp_ofReal_mul_I φ), act_smul_one_apply _ _⟩

/-- `KickbackFamily`: for every `n`, `k` and every phase function `φ`, the unitaries
`V_x = e^{2πiφ(x)} I` share the eigenvector `|0…0⟩` with eigenvalues `e^{2πiφ(x)}`. -/
example (n k : ℕ) (φ : Qubits n → ℝ) :
    let V : Qubits n → Op k := fun x => Complex.exp (2 * Real.pi * Complex.I * φ x) • 1
    (∀ x, V x ∈ unitaryGroup (Qubits k) ℂ) ∧
      ∀ x, act (V x) (ket fun _ => 0) =
        Complex.exp (2 * Real.pi * Complex.I * φ x) • ket fun _ => 0 :=
  ⟨fun x => smul_one_mem_unitaryGroup k (norm_exp_two_pi_I (φ x)), fun _ => act_smul_one_apply _ _⟩

/-- `X^b` maps `|y⟩` to `|y ⊕ b⟩`. -/
lemma act_X_pow_ket (b y : Fin 2) : act (Gate.X.mat ^ (b : ℕ)) (ket ![y]) = ket ![y + b] := by
  rcases fin2_cases b with rfl | rfl
  · simp [act_one]
  · simp only [Fin.isValue, Fin.val_one, pow_one]
    rw [gate_actions.2.1 y]
    congr 2
    fin_cases y <;> rfl

/-- `BitOracleKickback`, first part: for every bit `b` the map `|y⟩ ↦ |y ⊕ b⟩` exists (`X^b`). -/
example (b : Fin 2) : ∀ y : Fin 2, act (Gate.X.mat ^ (b : ℕ)) (ket ![y]) = ket ![y + b] :=
  fun y => act_X_pow_ket b y

/-- `BitOracleKickback`, second part: for every `n` and every `f : {0,1}^n → {0,1}`, an oracle with
the action (54) exists: the conditional operator `∑_x |x⟩⟨x| ⊗ X^{f(x)}`, which is unitary. -/
example (n : ℕ) (f : Qubits n → Fin 2) :
    let O : Op (n + 1) := condOp fun x => Gate.X.mat ^ (f x : ℕ)
    O ∈ unitaryGroup (Qubits (n + 1)) ℂ ∧
      ∀ (x : Qubits n) (q : Fin 2),
        act O (tensor (ket x) (ket ![q])) = tensor (ket x) (ket ![q + f x]) := by
  refine ⟨condOp_mem_unitaryGroup fun x => pow_mem (gates_unitary 1 Gate.X).1 _, fun x q => ?_⟩
  rw [act_condOp_tensor, act_X_pow_ket]

/-! ## The conclusions are not trivial -/

lemma ketMinus_apply_zero : ketMinus ![0] = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [ketMinus, ket_apply]

lemma ketMinus_ne_zero : ketMinus ≠ 0 := by
  intro h
  have h0 := ketMinus_apply_zero
  rw [h] at h0
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne')
  exact hs (by rw [← h0]; rfl)

/-- For the constant function `f = 1`, phase kickback flips the sign of the nonzero vector
`|x⟩|−⟩`, so the output differs from the input. -/
example (n : ℕ) (x : Qubits n) (O : Op (n + 1))
    (hO : ∀ (x : Qubits n) (q : Fin 2),
      act O (tensor (ket x) (ket ![q])) = tensor (ket x) (ket ![q + 1])) :
    act O (tensor (ket x) ketMinus) = -tensor (ket x) ketMinus ∧
      act O (tensor (ket x) ketMinus) ≠ tensor (ket x) ketMinus := by
  have h := (statement.2.2.2.2.2.2 n (fun _ => 1) O hO).1 x
  have hneg : act O (tensor (ket x) ketMinus) = -tensor (ket x) ketMinus := by
    rw [h.2]
    simp
  refine ⟨hneg, fun h' => ?_⟩
  rw [hneg] at h'
  have hne : tensor (ket x) ketMinus ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [norm_tensor, norm_ket, one_mul, norm_zero, norm_eq_zero] at this
    exact ketMinus_ne_zero this
  exact hne (by
    have h2 : (2 : ℂ) • tensor (ket x) ketMinus = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h']
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-! ## The definitions say what the sources say -/

/-- `condOp` with one control qubit is controlled-`U` (also the claim `CondOpModel`). -/
example (k : ℕ) (U : Op k) : condOp (fun x : Qubits 1 => U ^ (x 0 : ℕ)) = controlled U :=
  condOp_pow_eq_controlled U

/-- `|−⟩` is `(|0⟩ - |1⟩)/√2` coordinatewise: `1/√2` at `0` and `-1/√2` at `1`. -/
example : ketMinus ![1] = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [ketMinus, ket_apply]

end

end QCertBench.KICKBACK
