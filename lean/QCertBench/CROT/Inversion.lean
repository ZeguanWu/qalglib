import QCertBench.CROT.Rotation
import QCertBench.UNCOMPUTE.Main

/-!
# CROT: compute, rotate, uncompute (Lin Lin Figure 4.2)

Proofs of `ComputedRotation`, `AmplitudeRotation` and `EigenvalueInversion`.
* `crCircuit R` is UNCOMPUTE's `useProgram` with the boxes `U = R` and the use `CV` = Lin Lin's
  rotation circuit on the angle register and the signal (`act_crCircuit`). `CV` applies
  `R_y(2π fracVal θ̃)` to the signal when the angle register holds `θ̃` and changes nothing else
  (`act_rotPart`), so UNCOMPUTE's `uncompute_controlled` gives the action on `|x⟩|0⟩|0⟩ ⊗ τ`
  and on superpositions (block edge `crot` → `uncompute`).
* `U_angle` is Bennett's circuit of UNCOMPUTE on a Boolean circuit for the angle (FIXEDPOINT's
  `ClassicalEvaluation`, `C = 6`); every angle function has one (FIXEDPOINT's
  `exists_boolCircuit`, block edge `crot` → `fixedpoint`).
* The amplitude bounds are FIXEDPOINT's `angle_error` at `C = a`, `λ = 1`; `θ̃ ≤ 1/2` makes
  `cos πθ̃ = √(1 - sin² πθ̃)`, so the output is `√(1 - s²)|0⟩ + s|1⟩`.
-/

namespace QCertBench.CROT

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.FIXEDPOINT QCertBench.QFT Matrix

noncomputable section

variable {d d' g : ℕ}

/-! ## The rotation on the angle register -/

lemma angleSignalWires_castAdd (j : Fin d') :
    angleSignalWires d d' g (Fin.castAdd 1 j) = Fin.castAdd 1 (Fin.castAdd g (Fin.natAdd d j)) := by
  apply Fin.ext
  show ((if h : (Fin.castAdd 1 j : ℕ) < d' then (⟨d + (Fin.castAdd 1 j : ℕ), by omega⟩ : Fin (d + d' + g + 1))
    else ⟨d + d' + g, by omega⟩ : Fin (d + d' + g + 1)) : ℕ) = _
  simp only [show (Fin.castAdd 1 j : ℕ) < d' from j.isLt, ↓reduceDIte]
  rfl

lemma angleSignalWires_natAdd :
    angleSignalWires d d' g (Fin.natAdd d' 0) = Fin.natAdd (d + d' + g) 0 := by
  apply Fin.ext
  show ((if h : (Fin.natAdd d' (0 : Fin 1) : ℕ) < d' then
      (⟨d + (Fin.natAdd d' (0 : Fin 1) : ℕ), by omega⟩ : Fin (d + d' + g + 1))
    else ⟨d + d' + g, by omega⟩ : Fin (d + d' + g + 1)) : ℕ) = _
  simp only [show ¬ ((Fin.natAdd d' (0 : Fin 1) : ℕ) < d') by simp, ↓reduceDIte]
  rfl

/-- The wires of the `j`-th rotation of `crCircuit`: angle wire `j` and the signal. -/
def rotPartWires (d d' g : ℕ) (j : Fin d') : Fin 2 ↪ Fin (d + d' + g + 1) :=
  (rotWires d' j).trans (angleSignalWires d d' g)

/-- The rotation part of `crCircuit`: Lin Lin's circuit on the angle register and the signal. -/
abbrev rotPart (d d' g : ℕ) : Circuit Gate (d + d' + g + 1) :=
  (rotCircuit Real.pi d').mapWires (angleSignalWires d d' g)

lemma rotPart_eq : rotPart d d' g =
    ctrlRyList ((List.finRange d').map fun j => (rotPartWires d d' g j, Real.pi / 2 ^ (j : ℕ))) := by
  rw [rotPart, rotCircuit, Circuit.mapWires, ctrlRyList, List.map_map, List.map_map]
  rfl

lemma rotPartWires_zero (j : Fin d') :
    rotPartWires d d' g j 0 = Fin.castAdd 1 (Fin.castAdd g (Fin.natAdd d j)) :=
  angleSignalWires_castAdd j

lemma rotPartWires_one (j : Fin d') : rotPartWires d d' g j 1 = Fin.natAdd (d + d' + g) 0 :=
  angleSignalWires_natAdd

/-- The rotation part on `|z⟩|y⟩ ⊗ τ` (basis states of `λ`, angle and work): the signal is rotated
by `R_y(2π fracVal θ̃)`, where `θ̃` is the angle register of `z`. -/
lemma act_rotPart_ket (z : Qubits (d + d')) (y : Qubits g) (τ : State 1) :
    act (Circuit.eval (fun _ s => s.mat) (rotPart d d' g)) (tensor (tensor (ket z) (ket y)) τ) =
      tensor (tensor (ket z) (ket y))
        (act (op1 (ryMat (2 * Real.pi * fracVal (fun j => z (Fin.natAdd d j))))) τ) := by
  have hW : tensor (tensor (ket z) (ket y)) τ = prodState (Fin.append
      (Fin.append (fun i => basisVec (z i)) (fun i => basisVec (y i))) ![fun b => τ ![b]]) := by
    rw [prodState_append, prodState_append, ← ket_eq_prodState, ← ket_eq_prodState,
      prodState_state1]
  have hb : ∀ j, Fin.append (Fin.append z y) ![0] (rotPartWires d d' g j 0) = z (Fin.natAdd d j) :=
    fun j => by rw [rotPartWires_zero, Fin.append_left, Fin.append_left]
  rw [hW, rotPart_eq, act_ctrlRyList (Fin.natAdd (d + d' + g) 0) (Fin.append (Fin.append z y) ![0])
      _ _
      (fun p hp => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
        exact rotPartWires_one j)
      (fun p hp => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hp
        show Fin.append _ _ (rotPartWires d d' g j 0) = _
        rw [hb, rotPartWires_zero, Fin.append_left, Fin.append_left]),
    sum_rot_angles Real.pi d' (rotPartWires d d' g) _ _ hb, update_append_natAdd,
    Fin.append_right, update_vec1, prodState_append, prodState_append, ← ket_eq_prodState,
    ← ket_eq_prodState, act_op1_state1]
  rfl

/-- The use of UNCOMPUTE's `UncomputeControlled`: on `|z⟩ ⊗ γ ⊗ τ`, with any state `γ` of the work
register, the rotation part applies `V_z = R_y(2π fracVal θ̃)` to the signal and nothing else. -/
lemma act_rotPart (z : Qubits (d + d')) (γ : State g) (τ : State 1) :
    act (Circuit.eval (fun _ s => s.mat) (rotPart d d' g)) (tensor (tensor (ket z) γ) τ) =
      tensor (tensor (ket z) γ)
        (act (op1 (ryMat (2 * Real.pi * fracVal (fun j => z (Fin.natAdd d j))))) τ) := by
  conv_lhs => rw [← UNCOMPUTE.sum_smul_ket γ]
  conv_rhs => rw [← UNCOMPUTE.sum_smul_ket γ]
  simp only [UNCOMPUTE.tensor_sum_right, tensor_smul_right, UNCOMPUTE.tensor_sum_left,
    tensor_smul_left, map_sum, map_smul, act_rotPart_ket]

/-! ## Compute, rotate, uncompute -/

lemma eval_gate_mem_unitaryGroup {N : ℕ} (C : Circuit Gate N) :
    Circuit.eval (fun _ s => s.mat) C ∈ unitaryGroup (Qubits N) ℂ :=
  Circuit.eval_mem_unitaryGroup _ (fun _ s => (gate_mat_mem_unitaryGroup_and_adjoint s).1) C

/-- `crCircuit R` runs as UNCOMPUTE's `useProgram` with `U = R` and the rotation part as the use. -/
lemma act_crCircuit (R : Circuit Gate (d + d' + g)) (φ : State (d + d' + g + 1)) :
    act (Circuit.eval (fun _ s => s.mat) (crCircuit d d' g R)) φ =
      (UNCOMPUTE.useProgram (d + d') g 1).run
        (UNCOMPUTE.useBoxes (d + d') g 1 (Circuit.eval (fun _ s => s.mat) R)
          (Circuit.eval (fun _ s => s.mat) (rotPart d d' g))) φ := by
  rw [UNCOMPUTE.run_useProgram, crCircuit, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_mapWires_castAdd, Circuit.eval_mapWires_castAdd, ← embed_castAddEmb,
    ← embed_castAddEmb,
    Circuit.eval_inverse _ _ (fun _ s => (gate_mat_mem_unitaryGroup_and_adjoint s).2),
    KICKBACK.act_mul_apply, KICKBACK.act_mul_apply]

/-- **Figure 4.2 on a basis state of `λ`**: if `R` maps `|x⟩|0⟩|0⟩` to `|x⟩|F(x)⟩|0⟩`, then
`crCircuit R` maps `|x⟩|0⟩|0⟩ ⊗ τ` to `|x⟩|0⟩|0⟩ ⊗ R_y(2π fracVal F(x)) τ`. -/
lemma crCircuit_ket (R : Circuit Gate (d + d' + g)) (F : Qubits d → Qubits d')
    (hR : ∀ x, act (Circuit.eval (fun _ s => s.mat) R)
        (ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g))) =
      ket (Fin.append (Fin.append x (F x)) (0 : Qubits g)))
    (x : Qubits d) (τ : State 1) :
    act (Circuit.eval (fun _ s => s.mat) (crCircuit d d' g R))
        (tensor (ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g))) τ) =
      tensor (ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g)))
        (act (op1 (ryMat (2 * Real.pi * fracVal (F x)))) τ) := by
  obtain ⟨-, -, -, -, h⟩ := UNCOMPUTE.uncompute_controlled (d + d') g 1
  obtain ⟨hone, -⟩ := h _ _ (fun z => op1 (ryMat (2 * Real.pi * fracVal (fun j => z (Fin.natAdd d j)))))
    (eval_gate_mem_unitaryGroup R) (eval_gate_mem_unitaryGroup _) act_rotPart
  rw [act_crCircuit, hone _ (Fin.append x (F x)) (ket 0) (by rw [hR, tensor_ket]) τ]
  simp only [Fin.append_right]

/-- **Figure 4.2 on a superposition of `λ`** (Lin Lin (4.42) form), with the signal in `|0⟩`. -/
lemma crCircuit_sum (R : Circuit Gate (d + d' + g)) (F : Qubits d → Qubits d')
    (hR : ∀ x, act (Circuit.eval (fun _ s => s.mat) R)
        (ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g))) =
      ket (Fin.append (Fin.append x (F x)) (0 : Qubits g)))
    (ψ : State d) :
    act (Circuit.eval (fun _ s => s.mat) (crCircuit d d' g R))
        (tensor (tensor (tensor ψ (ket (0 : Qubits d'))) (ket (0 : Qubits g))) (ket ![0])) =
      ∑ x, ψ x • tensor (ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g)))
        (rotState (Real.pi * fracVal (F x))) := by
  obtain ⟨-, -, -, -, h⟩ := UNCOMPUTE.uncompute_controlled (d + d') g 1
  obtain ⟨-, hsup⟩ := h _ _ (fun z => op1 (ryMat (2 * Real.pi * fracVal (fun j => z (Fin.natAdd d j)))))
    (eval_gate_mem_unitaryGroup R) (eval_gate_mem_unitaryGroup _) act_rotPart
  have hψ : tensor (tensor ψ (ket (0 : Qubits d'))) (ket (0 : Qubits g)) =
      ∑ x, ψ x • ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g)) := by
    conv_lhs => rw [← UNCOMPUTE.sum_smul_ket ψ]
    simp only [UNCOMPUTE.tensor_sum_left, tensor_smul_left, tensor_ket]
  rw [hψ, act_crCircuit, hsup (Qubits d) (fun x => ψ x)
    (fun x => ket (Fin.append (Fin.append x (0 : Qubits d')) (0 : Qubits g)))
    (fun x => Fin.append x (F x)) (fun _ => ket 0) (fun x => by rw [hR, tensor_ket]) (ket ![0])]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.append_right]
  rw [show 2 * Real.pi * fracVal (F x) = 2 * (Real.pi * fracVal (F x)) by ring,
    act_ryMat_ket_zero]

/-! ## Gate counts -/

lemma isCtrlRy_of_inGateSet {N : ℕ} {i : Instr Gate N} (h : InGateSet i) :
    isCtrlRy ⟨i.arity, i.gate⟩ = false := by
  rcases h with h | h | h <;> rw [h] <;> rfl

lemma size_crCircuit (R : Circuit Gate (d + d' + g)) :
    Circuit.size (crCircuit d d' g R) = 2 * Circuit.size R + d' := by
  simp [crCircuit, Circuit.size, Circuit.mapWires, Circuit.inverse, rotCircuit]
  ring


/-- The instructions of `crCircuit R` outside the rotation part come from instructions of `R` (or
their adjoints, in the inverse), so they are `X`, CNOT or Toffoli when those of `R` are. -/
lemma inGateSet_or_mem_rotPart {R : Circuit Gate (d + d' + g)} (hR : ∀ j ∈ R, InGateSet j)
    {i : Instr Gate (d + d' + g + 1)} (hi : i ∈ crCircuit d d' g R) :
    InGateSet i ∨ i ∈ rotPart d d' g := by
  simp only [crCircuit, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact Or.inl (hR j hj)
  · exact Or.inr hi
  · obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hj')
    exact Or.inl (UNCOMPUTE.inGateSet_adjoint (hR j hj))

lemma isCtrlRy_of_mem_rotPart {i : Instr Gate (d + d' + g + 1)} (hi : i ∈ rotPart d d' g) :
    isCtrlRy ⟨i.arity, i.gate⟩ = true := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hj
  rfl

lemma count_crCircuit (R : Circuit Gate (d + d' + g)) (hR : ∀ j ∈ R, InGateSet j) :
    Circuit.count (fun k s => isCtrlRy ⟨k, s⟩) (crCircuit d d' g R) = d' := by
  have hrest : ∀ C : Circuit Gate (d + d' + g + 1), (∀ i ∈ C, InGateSet i) →
      List.countP (fun i => isCtrlRy ⟨i.arity, i.gate⟩) C = 0 := fun C hC =>
    List.countP_eq_zero.2 fun i hi => by rw [isCtrlRy_of_inGateSet (hC i hi)]; decide
  have hA : ∀ i ∈ R.mapWires (Fin.castAddEmb 1), InGateSet i := fun i hi =>
    (inGateSet_or_mem_rotPart hR (by simp only [crCircuit, List.mem_append]; exact Or.inl (Or.inl hi))).resolve_right
      fun h => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
        have := isCtrlRy_of_mem_rotPart h
        rw [isCtrlRy_of_inGateSet (i := j) (hR j hj)] at this
        exact absurd this (by decide)
  have hC : ∀ i ∈ (Circuit.inverse (fun _ s => s.adjoint) R).mapWires (Fin.castAddEmb 1),
      InGateSet i := fun i hi => by
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hj')
    exact UNCOMPUTE.inGateSet_adjoint (hR j hj)
  have hB : List.countP (fun i => isCtrlRy ⟨i.arity, i.gate⟩) (rotPart d d' g) = d' := by
    rw [List.countP_eq_length.2 fun i hi => isCtrlRy_of_mem_rotPart hi]
    simp [Circuit.mapWires, rotCircuit]
  simp only [Circuit.count, crCircuit, List.countP_append]
  rw [hrest _ hA, hrest _ hC, hB]
  simp

/-- **Claim `ComputedRotation`**, with `K = 6` (Bennett's circuit of UNCOMPUTE, as in FIXEDPOINT's
`ClassicalEvaluation`). -/
theorem computed_rotation : ComputedRotation := by
  refine ⟨6, fun d d' g c => ?_⟩
  have hR := fun x : Qubits d => (UNCOMPUTE.act_bennett c x 0).trans (by rw [zero_add])
  have hgs : ∀ i ∈ UNCOMPUTE.bennett c, InGateSet i := fun _ hi => UNCOMPUTE.inGateSet_of_mem_bennett c hi
  refine ⟨UNCOMPUTE.bennett c, hgs, UNCOMPUTE.length_bennett_le c, UNCOMPUTE.act_bennett c,
    size_crCircuit _, count_crCircuit _ hgs, fun i hi => ?_, crCircuit_ket _ c.eval hR,
    crCircuit_sum _ c.eval hR⟩
  rcases inGateSet_or_mem_rotPart hgs hi with h | h
  · exact Or.inl h
  · exact Or.inr (isCtrlRy_of_mem_rotPart h)

/-! ## The amplitude -/

lemma fracVal_trunc_of_neg {a : ℝ} (ha : a < 0) (n : ℕ) : fracVal (trunc n a) = 0 := by
  rw [fracVal_eq, trunc, toNat_labelEquiv_symm, Fin.val_mk,
    Nat.floor_eq_zero.2 ((mul_neg_of_pos_of_neg (by positivity) ha).trans zero_lt_one)]
  simp

/-- The angle register's value `θ̃` lies in `[0, 1/2]`, for every amplitude. -/
lemma fracVal_ampAngle_le (d' : ℕ) (a : ℝ) : fracVal (ampAngle d' a) ≤ 1 / 2 := by
  have hθ : Real.arcsin a / Real.pi ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.arcsin_le_pi_div_two a]
  unfold ampAngle
  by_cases h : Real.arcsin a / Real.pi < 0
  · rw [fracVal_trunc_of_neg h]
    norm_num
  · exact (fracVal_trunc_le (not_lt.1 h) (by linarith)).trans hθ

/-- `cos πθ̃ = √(1 - sin² πθ̃)`, because `0 ≤ θ̃ ≤ 1/2`: the rotation's output is `invState`. -/
lemma cos_ampAngle (d' : ℕ) (a : ℝ) :
    Real.cos (Real.pi * fracVal (ampAngle d' a)) = Real.sqrt (1 - ampSin d' a ^ 2) := by
  have h0 := fracVal_nonneg (ampAngle d' a)
  have h1 := fracVal_ampAngle_le d' a
  have hpi := Real.pi_pos
  exact Real.cos_eq_sqrt_one_sub_sin_sq (by nlinarith) (by nlinarith)

lemma rotState_eq_invState (d' : ℕ) (a : ℝ) :
    rotState (Real.pi * fracVal (ampAngle d' a)) = invState (ampSin d' a) := by
  rw [rotState, invState, cos_ampAngle]
  rfl

/-- The amplitude errors (FIXEDPOINT's `AngleError` at `C = a`, `λ = 1`). -/
lemma ampSin_error (d' : ℕ) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    |ampSin d' a - a| < Real.pi / 2 ^ d' ∧
      |Real.sqrt (1 - ampSin d' a ^ 2) - Real.sqrt (1 - a ^ 2)| < Real.pi / 2 ^ d' := by
  have hb : 0 < Real.pi / 2 ^ d' := by positivity
  rcases h0.eq_or_lt with rfl | ha
  · have hz : fracVal (ampAngle d' 0) = 0 := by
      have := fracVal_trunc_le (n := d') (le_refl (0 : ℝ)) zero_lt_one
      unfold ampAngle
      rw [Real.arcsin_zero, zero_div]
      exact le_antisymm this (fracVal_nonneg _)
    have hs : ampSin d' 0 = 0 := by rw [ampSin, hz, mul_zero, Real.sin_zero]
    rw [hs]
    simpa using hb
  · obtain ⟨-, -, hs, hc⟩ := angle_error a 1 d' ha h1
    simp only [hhlAngle, div_one] at hs hc
    rw [← cos_ampAngle]
    exact ⟨hs, hc⟩

/-- Where `arcsin(a)/π` has an exact `d'`-bit representation, the amplitude is exact. -/
lemma ampSin_exact (d' : ℕ) {a : ℝ} (h0 : -1 ≤ a) (h1 : a ≤ 1)
    (h : fracVal (ampAngle d' a) = Real.arcsin a / Real.pi) : ampSin d' a = a := by
  rw [ampSin, h, mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arcsin h0 h1]

/-- **Claim `AmplitudeRotation`**. -/
theorem amplitude_rotation : AmplitudeRotation := by
  intro d d' a hd
  obtain ⟨g, c, hc⟩ := exists_boolCircuit hd (fun x => ampAngle d' (a x))
  have hR : ∀ (x : Qubits d) (y : Qubits d'),
      act (Circuit.eval (fun _ s => s.mat) (UNCOMPUTE.bennett c))
          (ket (Fin.append (Fin.append x y) (0 : Qubits g))) =
        ket (Fin.append (Fin.append x (y + ampAngle d' (a x))) (0 : Qubits g)) := fun x y => by
    rw [UNCOMPUTE.act_bennett, hc]
  refine ⟨g, UNCOMPUTE.bennett c, fun _ hi => UNCOMPUTE.inGateSet_of_mem_bennett c hi, hR,
    fun ψ => ?_, fun x h0 h1 =>
      ⟨(ampSin_error d' h0 h1).1, (ampSin_error d' h0 h1).2, ampSin_exact d' (by linarith) h1⟩⟩
  rw [crCircuit_sum _ (fun x => ampAngle d' (a x)) (fun x => (hR x 0).trans (by rw [zero_add])) ψ]
  simp only [rotState_eq_invState]

/-- **Claim `EigenvalueInversion`**: `AmplitudeRotation` with `a = C/λ`. -/
theorem eigenvalue_inversion : EigenvalueInversion := by
  intro C d d' lam hd
  obtain ⟨g, R, hR1, hR2, hR3, hR4⟩ := amplitude_rotation d d' (fun x => C / lam x) hd
  refine ⟨g, R, hR1, hR2, hR3, fun x hC hl => ?_⟩
  have hlam : 0 < lam x := hC.trans_le hl
  obtain ⟨h1, h2, h3⟩ := hR4 x (div_nonneg hC.le hlam.le) ((div_le_one hlam).2 hl)
  refine ⟨h1, h2, fun hex => ?_⟩
  have h3' : ampSin d' (C / lam x) = C / lam x := h3 hex
  rw [h3', invState, div_pow]

end

end QCertBench.CROT
