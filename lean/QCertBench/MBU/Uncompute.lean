import QCertBench.MBU.Compute

/-!
# MBU: the bottom circuit of Figure 3

`H` on the ancilla and the projection on outcome `b` are linear, so they are computed on basis
states: on a state whose ancilla holds `xy`, the projected vector is `(1/√2)` times a unitary image
of `ψ` (`kraus_zero`, `kraus_one`). These two lemmas hold for vectors of any norm, and are stated for
later items that compose the measured uncomputation with other steps. The probabilities and the
final states follow from them.
-/

namespace QCertBench.MBU

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH Matrix

noncomputable section

variable {n : ℕ} (W : AndWires n)

lemma andOp_mem : andOp W ∈ unitaryGroup (Qubits n) ℂ :=
  gateOp_mem _

/-- `H` and the outcome `0` on a basis state. -/
lemma meas_H_zero (y : Qubits n) :
    measProj (wire W.a) ![0] (act (gateOp (oneC Gate.H W.a)) (ket y)) =
      κ • ket (Function.update y W.a 0) := by
  rw [act_H_wire, map_smul, map_add, map_smul, measProj_ket, measProj_ket, Function.update_self,
    Function.update_self, ite_eq_left rfl, ite_eq_right (by decide), smul_zero, add_zero]

/-- `H` and the outcome `1` on a basis state. -/
lemma meas_H_one (y : Qubits n) :
    measProj (wire W.a) ![1] (act (gateOp (oneC Gate.H W.a)) (ket y)) =
      (κ * sgn (y W.a)) • ket (Function.update y W.a 1) := by
  rw [act_H_wire, map_smul, map_add, map_smul, measProj_ket, measProj_ket, Function.update_self,
    Function.update_self, ite_eq_right (by decide), ite_eq_left rfl, zero_add, smul_smul]

/-- **Outcome `0`.** If the ancilla holds `xy`, the projected vector is `(1/√2) · andOp ψ`. -/
lemma kraus_zero {ψ : State n} (hψ : AndHolds W ψ) :
    measProj (wire W.a) ![0] (act (gateOp (oneC Gate.H W.a)) ψ) = κ • act (andOp W) ψ := by
  have := clm_eq_of_ket ((measProj (wire W.a) ![0]).comp (act (gateOp (oneC Gate.H W.a))))
    (κ • act (andOp W)) ψ fun y hy => by
      have hya : y W.a = y W.x * y W.y := by
        by_contra h
        exact hy (hψ y h)
      have hb : ∀ b : Fin 2, b + b = 0 := by decide
      rw [ContinuousLinearMap.comp_apply, meas_H_zero, _root_.smul_apply,
        act_andOp_ket, sig, hya, hb]
  simpa using this

/-- **Outcome `1`.** If the ancilla holds `xy`, the projected vector is `(1/√2)` times `andOp ψ` with
the ancilla at `1` and the phase `(-1)^{xy}`, which is what the `CZ` takes off. -/
lemma kraus_one {ψ : State n} (hψ : AndHolds W ψ) :
    measProj (wire W.a) ![1] (act (gateOp (oneC Gate.H W.a)) ψ) =
      κ • act (gateOp (czC W.x W.y)) (act (xOp W.a) (act (andOp W) ψ)) := by
  have := clm_eq_of_ket ((measProj (wire W.a) ![1]).comp (act (gateOp (oneC Gate.H W.a))))
    (κ • (act (gateOp (czC W.x W.y))).comp ((act (xOp W.a)).comp (act (andOp W)))) ψ fun y hy => by
      have hya : y W.a = y W.x * y W.y := by
        by_contra h
        exact hy (hψ y h)
      have hb : ∀ b : Fin 2, b + b = 0 := by decide
      have h1 : sig W y = Function.update y W.a 0 := by
        rw [sig, hya, hb]
      have hX : act (xOp W.a) (ket (Function.update y W.a 0)) =
          ket (Function.update y W.a 1) := by
        rw [xOp, act_X_wire, Function.update_idem, Function.update_self]
        rfl
      have hx : Function.update y W.a 1 W.x = y W.x := Function.update_of_ne W.hxa _ _
      have hy' : Function.update y W.a 1 W.y = y W.y := Function.update_of_ne W.hya _ _
      rw [ContinuousLinearMap.comp_apply, meas_H_one, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, act_andOp_ket, h1, hX,
        act_czC W.hxy, hx, hy', hya, smul_smul]
  simpa using this

/-- A projected vector that is `(1/√2)` times a unit vector has probability `1/2`. -/
lemma prob_of_kraus {P : Qubits 1 → State n →L[ℂ] State n} {φ v : State n} {m : Qubits 1}
    (hP : P m φ = κ • v) (hv : ‖v‖ = 1) : prob P φ m = 1 / 2 := by
  rw [prob, hP, norm_smul, hv, mul_one, norm_κ_sq]

/-- A projected vector that is `(1/√2)` times a unit vector leaves that unit vector. -/
lemma post_of_kraus {P : Qubits 1 → State n →L[ℂ] State n} {φ v : State n} {m : Qubits 1}
    (hP : P m φ = κ • v) (hv : ‖v‖ = 1) : post P φ m = v := by
  rw [post, hP, norm_smul, hv, mul_one, norm_κ_cast, smul_smul, inv_mul_cancel₀ κ_ne, one_smul]

/-- The claim `AndUncomputeCorrect`. -/
theorem and_uncompute_correct : AndUncomputeCorrect := by
  intro n W ψ hn hψ
  have hv0 : ‖act (andOp W) ψ‖ = 1 := by
    rw [norm_act_unitary (andOp_mem W), hn]
  have hv1 : ‖act (gateOp (czC W.x W.y)) (act (xOp W.a) (act (andOp W) ψ))‖ = 1 := by
    rw [norm_act_unitary (gateOp_mem _), norm_act_unitary (xOp_mem _), hv0]
  have h0 := kraus_zero W hψ
  have h1 := kraus_one W hψ
  refine ⟨prob_of_kraus h0 hv0, prob_of_kraus h1 hv1, ?_, ?_⟩
  · show act (gateOp (if (0 : Fin 2) = 1 then czC W.x W.y else []))
      (post (measProj (wire W.a)) (act (gateOp (oneC Gate.H W.a)) ψ) ![0]) = _
    rw [ite_eq_right (by decide), post_of_kraus h0 hv0]
    show act (1 : Op n) _ = _
    rw [act_one]
    rfl
  · show act (gateOp (if (1 : Fin 2) = 1 then czC W.x W.y else []))
      (post (measProj (wire W.a)) (act (gateOp (oneC Gate.H W.a)) ψ) ![1]) = _
    rw [ite_eq_left rfl, post_of_kraus h1 hv1, act_czC_czC W.hxy]

end

end QCertBench.MBU
