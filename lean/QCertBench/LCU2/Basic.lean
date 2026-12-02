import QCertBench.LCU2.Statement
import QCertBench.LCUEXACT.Basic
import QCertBench.CIRCUIT.Gates
import QCertBench.CIRCUIT.Measure
import QCertBench.HYBRID.Basic

/-!
# LCU2: the computation (3), the failure branch (4) and the gates of Fig. 1

* One general expansion (`act_sandwich`): for one-qubit matrices `W`, `V` on the ancilla,
  `(W ⊗ I) SELECT (V ⊗ I)|0⟩|ψ⟩ = |0⟩(W₀₀V₀₀ U_a + W₀₁V₁₀ U_b)ψ + |1⟩(W₁₀V₀₀ U_a + W₁₁V₁₀ U_b)ψ`.
  With `W = V_κ†`, `V = V_κ` this is (3); with `W = V = V_κ` it is the subtraction variant.
* The entries of `V_κ` (`a = √(κ/(κ+1))`, `c = 1/√(κ+1)`) satisfy `a² = κ/(κ+1)`, `c² = 1/(κ+1)`,
  `ac = √κ/(κ+1)`.
* The success branch is item LCUEXACT's lemma with `m = 2`, one index qubit, weights `(κ, 1)`.
-/

namespace QCertBench.LCU2

open Matrix QCertBench.CIRCUIT QCertBench.LCUEXACT
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {n : ℕ}

/-! ## One qubit and tensors -/

lemma qubit1_zero : (0 : Qubits 1) = ![0] := by
  funext i
  fin_cases i
  rfl

lemma qubit1_one : (1 : Qubits 1) = ![1] := by
  funext i
  fin_cases i
  rfl

lemma tensor_add_right {m : ℕ} (u : State m) (v v' : State n) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp [tensor_apply, mul_add]

lemma tensor_ket_zero_inj {v w : State n} (h : tensor (ket (![0] : Qubits 1)) v = tensor (ket ![0]) w) :
    v = w := by
  ext y
  have := congrFun (congrArg (fun φ : State (1 + n) => fun y => φ (Fin.append ![0] y)) h) y
  simpa [tensor_append, ket_apply] using this

/-- A one-qubit operator on the ancilla acts on the first factor. -/
lemma act_anc_tensor (A : Op 1) (u : State 1) (ψ : State n) :
    act (embed (Fin.castAddEmb n) A) (tensor u ψ) = tensor (act A u) ψ := by
  rw [embed_castAddEmb, act_reindex_kronecker, act_one, ContinuousLinearMap.one_apply]

lemma measProj_tensor_ket (a b : Qubits 1) (v : State n) :
    measProj (Fin.castAddEmb n) a (tensor (ket b) v) = if b = a then tensor (ket b) v else 0 := by
  rw [measProj, act_anc_tensor, act_proj_ket]
  split_ifs
  · rfl
  · exact tensor_zero_left v

/-! ## SELECT on one index qubit -/

lemma act_select_tensor {m : ℕ} (U : Fin m → Op n) (a : Qubits 1) (ψ : State n) :
    act (select 1 U) (tensor (ket a) ψ) = tensor (ket a) (act (selOp U a) ψ) := by
  have h : select 1 U = ∑ x : Qubits 1,
      reindex (Fin.appendEquiv 1 n) (Fin.appendEquiv 1 n) (proj x ⊗ₖ selOp U x) := by
    rw [select, ← reindexLinearEquiv_apply ℂ ℂ, map_sum]
    rfl
  rw [h, act_sum, ContinuousLinearMap.sum_apply]
  simp_rw [act_reindex_kronecker, act_proj_ket]
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl]
  · intro x _ hx
    rw [if_neg (Ne.symm hx), tensor_zero_left]
  · simp

lemma toNat_v0 : CIRCUIT.toNat (![0] : Qubits 1) = 0 := by
  unfold CIRCUIT.toNat
  simp

lemma toNat_v1 : CIRCUIT.toNat (![1] : Qubits 1) = 1 := by
  unfold CIRCUIT.toNat
  simp

lemma selOp_pair_zero (Ua Ub : Op n) : selOp (pair Ua Ub) (![0] : Qubits 1) = Ua := by
  simp [selOp, pair, toNat_v0]

lemma selOp_pair_one (Ua Ub : Op n) : selOp (pair Ua Ub) (![1] : Qubits 1) = Ub := by
  simp [selOp, pair, toNat_v1]

lemma act_sub' (A B : Op n) : act (A - B) = act A - act B :=
  map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) A B

/-- The general expansion: `(W ⊗ I) SELECT (V ⊗ I)|0⟩|ψ⟩`. -/
lemma act_sandwich (W V : Matrix (Fin 2) (Fin 2) ℂ) (Ua Ub : Op n) (ψ : State n) :
    act (embed (Fin.castAddEmb n) (op1 W) * select 1 (pair Ua Ub) * embed (Fin.castAddEmb n) (op1 V))
        (tensor (ket ![0]) ψ) =
      tensor (ket ![0]) ((W 0 0 * V 0 0) • act Ua ψ + (W 0 1 * V 1 0) • act Ub ψ) +
        tensor (ket ![1]) ((W 1 0 * V 0 0) • act Ua ψ + (W 1 1 * V 1 0) • act Ub ψ) := by
  rw [act_mul, act_mul]
  simp only [ContinuousLinearMap.mul_apply]
  rw [act_anc_tensor, act_op1_ket, tensor_add_left, tensor_smul_left, tensor_smul_left, map_add,
    map_smul, map_smul, act_select_tensor, act_select_tensor, selOp_pair_zero, selOp_pair_one,
    map_add, map_smul, map_smul, act_anc_tensor, act_anc_tensor, act_op1_ket, act_op1_ket]
  simp only [tensor_add_left, tensor_smul_left, tensor_add_right, tensor_smul_right, smul_add,
    smul_smul]
  module

/-! ## The entries of `V_κ` -/

section Entries

variable {κ : ℝ}

lemma sq_a (hκ : 0 ≤ κ) : Real.sqrt (κ / (κ + 1)) ^ 2 = κ / (κ + 1) :=
  Real.sq_sqrt (div_nonneg hκ (by linarith))

lemma sq_c (hκ : 0 ≤ κ) : ((Real.sqrt (κ + 1))⁻¹) ^ 2 = 1 / (κ + 1) := by
  rw [inv_pow, Real.sq_sqrt (by linarith), one_div]

lemma a_mul_c (hκ : 0 ≤ κ) : Real.sqrt (κ / (κ + 1)) * (Real.sqrt (κ + 1))⁻¹ = Real.sqrt κ / (κ + 1) := by
  have h1 : (0 : ℝ) ≤ κ + 1 := by linarith
  rw [Real.sqrt_div' κ h1, div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt h1, ← div_eq_mul_inv]

lemma sqrt_one_div (hκ : 0 ≤ κ) : Real.sqrt (1 / (κ + 1)) = (Real.sqrt (κ + 1))⁻¹ := by
  rw [one_div, Real.sqrt_inv]

lemma vK_conjTranspose_apply (i j : Fin 2) : (vK κ)ᴴ i j = vK κ j i := by
  rw [conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [vK, Complex.conj_ofReal]

lemma vK00 : vK κ 0 0 = ((Real.sqrt (κ / (κ + 1)) : ℝ) : ℂ) := by simp [vK]
lemma vK01 : vK κ 0 1 = -(((Real.sqrt (κ + 1))⁻¹ : ℝ) : ℂ) := by simp [vK]
lemma vK10 : vK κ 1 0 = (((Real.sqrt (κ + 1))⁻¹ : ℝ) : ℂ) := by simp [vK]
lemma vK11 : vK κ 1 1 = ((Real.sqrt (κ / (κ + 1)) : ℝ) : ℂ) := by simp [vK]

end Entries

/-! ## (3) -/

theorem act_protocol (κ : ℝ) (Ua Ub : Op n) (ψ : State n) :
    act (protocol κ Ua Ub) (tensor (ket 0) ψ) =
      tensor (ket ![0]) (((vK κ)ᴴ 0 0 * vK κ 0 0) • act Ua ψ + ((vK κ)ᴴ 0 1 * vK κ 1 0) • act Ub ψ) +
        tensor (ket ![1])
          (((vK κ)ᴴ 1 0 * vK κ 0 0) • act Ua ψ + ((vK κ)ᴴ 1 1 * vK κ 1 0) • act Ub ψ) := by
  rw [protocol, lcuOp, ← op1_conjTranspose, qubit1_zero, act_sandwich]

theorem transform : Transform := by
  intro n κ Ua Ub ψ hκ _ _
  rw [act_protocol, qubit1_zero, qubit1_one]
  simp only [vK_conjTranspose_apply]
  have e00 : vK κ 0 0 * vK κ 0 0 = ((κ / (κ + 1) : ℝ) : ℂ) := by
    rw [vK00, ← Complex.ofReal_mul, ← sq, sq_a hκ]
  have e10 : vK κ 1 0 * vK κ 1 0 = ((1 / (κ + 1) : ℝ) : ℂ) := by
    rw [vK10, ← Complex.ofReal_mul, ← sq, sq_c hκ]
  have e01 : vK κ 0 1 * vK κ 0 0 = -((Real.sqrt κ / (κ + 1) : ℝ) : ℂ) := by
    rw [vK01, vK00, neg_mul, ← Complex.ofReal_mul, mul_comm, a_mul_c hκ]
  have e11 : vK κ 1 1 * vK κ 1 0 = ((Real.sqrt κ / (κ + 1) : ℝ) : ℂ) := by
    rw [vK11, vK10, ← Complex.ofReal_mul, a_mul_c hκ]
  rw [e00, e10, e01, e11]
  simp only [act_add, act_smul, act_sub', ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply]
  congr 2
  module

/-! ## `V_κ` is the rotation `R_y`, hence unitary -/

lemma vK_eq_ryMat {κ : ℝ} (hκ : 0 ≤ κ) :
    vK κ = ryMat (2 * Real.arccos (Real.sqrt (κ / (κ + 1)))) := by
  have ha1 : Real.sqrt (κ / (κ + 1)) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one (by linarith)).2 (by linarith))
  have ha0 : 0 ≤ Real.sqrt (κ / (κ + 1)) := Real.sqrt_nonneg _
  have hcos : Real.cos (2 * Real.arccos (Real.sqrt (κ / (κ + 1))) / 2) = Real.sqrt (κ / (κ + 1)) := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos (by linarith) ha1]
  have hsin : Real.sin (2 * Real.arccos (Real.sqrt (κ / (κ + 1))) / 2) = (Real.sqrt (κ + 1))⁻¹ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos, sq_a hκ, ← sqrt_one_div hκ]
    congr 1
    field_simp
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [ryMat, hcos]; exact vK00
  · simp only [ryMat, hsin]; exact vK01
  · simp only [ryMat, hsin]; exact vK10
  · simp only [ryMat, hcos]; exact vK11

lemma vK_mul_conjTranspose {κ : ℝ} (hκ : 0 ≤ κ) : vK κ * (vK κ)ᴴ = 1 := by
  rw [vK_eq_ryMat hκ, ryMat_conjTranspose, ryMat_mul_neg]

lemma vK_mem_unitaryGroup {κ : ℝ} (hκ : 0 ≤ κ) : vK κ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact vK_mul_conjTranspose hκ

lemma protocol_mem_unitaryGroup {κ : ℝ} (hκ : 0 ≤ κ) {Ua Ub : Op n}
    (ha : Ua ∈ unitaryGroup (Qubits n) ℂ) (hb : Ub ∈ unitaryGroup (Qubits n) ℂ) :
    protocol κ Ua Ub ∈ unitaryGroup (Qubits (1 + n)) ℂ := by
  refine lcuOp_mem_unitaryGroup (op1_mem_unitaryGroup (vK_mul_conjTranspose hκ))
    (select_mem_unitaryGroup fun i => ?_)
  fin_cases i
  · exact ha
  · exact hb

/-! ## The gates (2) and Fig. 1 -/

lemma act_vK_ket_zero {κ : ℝ} (hκ : 0 ≤ κ) : act (op1 (vK κ)) (ket 0) = prepState 1 (weights κ) := by
  have hn : normOne (weights κ) = κ + 1 := by
    simp [normOne, weights, Fin.sum_univ_two, abs_of_nonneg hκ]
  rw [qubit1_zero, act_op1_ket]
  ext x
  rw [prepState_apply, qubits1_eq x, hn]
  generalize x 0 = b
  fin_cases b
  · simp [QCertBench.CIRCUIT.toNat, ket_apply, weights, vK00, vK10]
  · simp [QCertBench.CIRCUIT.toNat, ket_apply, weights, vK00, vK10]

lemma act_zeroControlled_tensor (U : Op n) (a : Fin 2) (v : State n) :
    act (zeroControlled U) (tensor (ket ![a]) v) =
      tensor (ket ![a]) (act (U ^ (1 - (a : ℕ))) v) := by
  rw [zeroControlled, act_mul, act_mul]
  simp only [ContinuousLinearMap.mul_apply]
  rw [onAnc, act_anc_tensor, act_op1_ket]
  fin_cases a
  · simp only [pauliXMat]
    simp [act_controlled_tensor, act_anc_tensor, act_op1_ket, tensor_zero_left]
  · simp only [pauliXMat]
    simp [act_controlled_tensor, act_anc_tensor, act_op1_ket, tensor_zero_left, act_one]

lemma op_ext_tensor {M N : Op (1 + n)}
    (h : ∀ (a : Fin 2) (y : Qubits n),
      act M (tensor (ket ![a]) (ket y)) = act N (tensor (ket ![a]) (ket y))) :
    M = N := by
  refine op_ext_append fun x y x' y' => ?_
  have hc := congrArg (fun φ : State (1 + n) => φ (Fin.append x y)) (h (x' 0) y')
  simp only [← qubits1_eq x', tensor_ket, act_ket] at hc
  exact hc

lemma select_eq_controlled (Ua Ub : Op n) :
    select 1 (pair Ua Ub) = controlled Ub * zeroControlled Ua := by
  refine op_ext_tensor fun a y => ?_
  rw [act_mul, ContinuousLinearMap.mul_apply, act_zeroControlled_tensor, act_controlled_tensor,
    act_select_tensor]
  fin_cases a
  · simp [selOp_pair_zero, act_one]
  · simp [selOp_pair_one, act_one]

theorem gates : Gates := by
  intro n κ Ua Ub hκ
  refine ⟨vK_mem_unitaryGroup hκ, vK_eq_ryMat hκ, act_vK_ket_zero hκ, ?_⟩
  rw [protocol, lcuOp, select_eq_controlled, ← op1_conjTranspose]
  simp only [onAnc, mul_assoc]

/-! ## Lemma 2 -/

lemma norm_act_le (M : Op n) (ψ : State n) : ‖act M ψ‖ ≤ ‖M‖ * ‖ψ‖ := by
  have h := (act M).le_opNorm ψ
  rwa [act, Matrix.l2_opNorm_toEuclideanCLM] at h

lemma lcu_weights (κ : ℝ) (Ua Ub : Op n) : lcu (weights κ) (pair Ua Ub) = (κ : ℂ) • Ua + Ub := by
  simp [lcu, weights, pair, Fin.sum_univ_two]

lemma normOne_weights {κ : ℝ} (hκ : 0 ≤ κ) : normOne (weights κ) = κ + 1 := by
  simp [normOne, weights, Fin.sum_univ_two, abs_of_nonneg hκ]

lemma weights_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : ∀ i, 0 ≤ weights κ i := by
  intro i
  fin_cases i <;> simp [weights, hκ]

lemma weights_ne_zero (κ : ℝ) : weights κ ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [weights] at this

/-- The success branch from item LCUEXACT: probability and post-measurement state of outcome `0`. -/
theorem success {κ : ℝ} (hκ : 0 ≤ κ) {Ua Ub : Op n} (ha : Ua ∈ unitaryGroup (Qubits n) ℂ)
    (hb : Ub ∈ unitaryGroup (Qubits n) ℂ) {ψ : State n} (hψ : ‖ψ‖ = 1) :
    prob (ancMeas n) (act (protocol κ Ua Ub) (tensor (ket 0) ψ)) 0 =
        ‖act ((κ : ℂ) • Ua + Ub) ψ‖ ^ 2 / (κ + 1) ^ 2 ∧
      (prob (ancMeas n) (act (protocol κ Ua Ub) (tensor (ket 0) ψ)) 0 ≠ 0 →
        post (ancMeas n) (act (protocol κ Ua Ub) (tensor (ket 0) ψ)) 0 =
          tensor (ket 0)
            (((‖act ((κ : ℂ) • Ua + Ub) ψ‖ : ℂ))⁻¹ • act ((κ : ℂ) • Ua + Ub) ψ)) := by
  have hU : ∀ i, pair Ua Ub i ∈ unitaryGroup (Qubits n) ℂ := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
  have h := (lcuLemma 2 1 n (weights κ) (pair Ua Ub) (op1 (vK κ)) (by norm_num) (weights_nonneg hκ)
    (weights_ne_zero κ) hU (op1_mem_unitaryGroup (vK_mul_conjTranspose hκ)) (act_vK_ket_zero hκ)).2.2.2.2
    ψ hψ
  rw [lcu_weights, normOne_weights hκ] at h
  exact ⟨h.2.1, h.2.2⟩

theorem lemma2 : Lemma2 := by
  intro n κ Ua Ub ψ hκ ha hb hψ
  have hκ1 : 0 < κ + 1 := by linarith
  have hfail : prob (ancMeas n) (act (protocol κ Ua Ub) (tensor (ket 0) ψ)) 1 =
      κ / (κ + 1) ^ 2 * ‖act (Ub - Ua) ψ‖ ^ 2 := by
    rw [transform n κ Ua Ub ψ hκ ha hb]
    simp only [prob, ancMeas, map_add, qubit1_zero, qubit1_one, measProj_tensor_ket, vec1_inj,
      if_true, ite_true, zero_add]
    simp only [show (0 : Fin 2) ≠ 1 by decide, if_false, ite_false, zero_add]
    rw [norm_tensor, norm_ket, one_mul, act_smul,
      ContinuousLinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg (Real.sqrt_nonneg _) hκ1.le), mul_pow, div_pow, Real.sq_sqrt hκ]
  have hΔ : ‖Ua - Ub‖ ≤ 2 := by
    calc ‖Ua - Ub‖ ≤ ‖Ua‖ + ‖Ub‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (HYBRID.norm_le_one_of_mem_unitaryGroup ha)
          (HYBRID.norm_le_one_of_mem_unitaryGroup hb)
      _ = 2 := by norm_num
  have hle : ‖act (Ub - Ua) ψ‖ ≤ ‖Ua - Ub‖ := by
    calc ‖act (Ub - Ua) ψ‖ ≤ ‖Ub - Ua‖ * ‖ψ‖ := norm_act_le _ _
      _ = ‖Ua - Ub‖ := by rw [hψ, mul_one, norm_sub_rev]
  have hsucc := success hκ ha hb hψ
  refine ⟨isProjMeas_measProj _, ?_, hfail, ?_, hΔ, ?_, hsucc.1, hsucc.2⟩
  · rw [norm_act_of_mem (protocol_mem_unitaryGroup hκ ha hb), norm_tensor, norm_ket, hψ, one_mul]
  · rw [hfail, mul_comm, mul_div_assoc', mul_div_assoc]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2)
      (div_nonneg hκ (by positivity))
  · have h4 : ‖Ua - Ub‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (Ua - Ub)]
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right h4 (div_nonneg hκ (by positivity))

/-! ## Subtraction -/

lemma neg_mem_unitaryGroup {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    -U ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff] at hU ⊢
  rw [star_neg, neg_mul_neg, hU]

theorem subtract : Subtract := by
  intro n κ Ua Ub ψ hκ ha hb hψ
  have hnb := neg_mem_unitaryGroup hb
  obtain ⟨_, _, _, h1, _, h3, h4, h5⟩ := lemma2 n κ Ua (-Ub) ψ hκ ha hnb hψ
  rw [sub_neg_eq_add] at h1 h3
  rw [← sub_eq_add_neg] at h4 h5
  exact ⟨hnb, h1, h1.trans h3, h4, h5⟩

theorem subtractAlt : SubtractAlt := by
  intro n κ Ua Ub hκ
  apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)).injective
  refine ContinuousLinearMap.ext fun ψ => ?_
  change act _ ψ = act _ ψ
  have h := measProj_act_tensor_zero (onAnc (n := n) (vK κ) * select 1 (pair Ua Ub) * onAnc (vK κ)) ψ
  rw [qubit1_zero, onAnc, act_sandwich, map_add, measProj_tensor_ket, measProj_tensor_ket,
    if_pos rfl, if_neg (by simp [vec1_inj]), add_zero] at h
  have h' := tensor_ket_zero_inj h.symm
  simp only [onAnc]
  rw [h']
  have e00 : vK κ 0 0 * vK κ 0 0 = ((κ / (κ + 1) : ℝ) : ℂ) := by
    rw [vK00, ← Complex.ofReal_mul, ← sq, sq_a hκ]
  have e01 : vK κ 0 1 * vK κ 1 0 = -((1 / (κ + 1) : ℝ) : ℂ) := by
    rw [vK01, vK10, neg_mul, ← Complex.ofReal_mul, ← sq, sq_c hκ]
  have c1 : ((κ / (κ + 1) : ℝ) : ℂ) = (((κ + 1 : ℝ) : ℂ))⁻¹ * (κ : ℂ) := by
    push_cast
    ring
  have c2 : ((1 / (κ + 1) : ℝ) : ℂ) = (((κ + 1 : ℝ) : ℂ))⁻¹ := by
    push_cast
    ring
  rw [e00, e01, c1, c2]
  simp only [act_smul, act_sub', ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply]
  module

end

end QCertBench.LCU2
