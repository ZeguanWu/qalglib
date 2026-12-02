import QCertBench.MBU.Uncompute
import QCertBench.MBU.Cost

/-!
# MBU: the main theorem

`statement : Statement`. `act_andCompute` is the computation in the form later items use.
-/

namespace QCertBench.MBU

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH Matrix

noncomputable section

variable {n : ℕ}

/-- The whole computation acts as the ideal AND on a state with the ancilla in `|0⟩`. -/
theorem act_andCompute (W : AndWires n) {φ : State n} (hφ : AncillaZero W.a φ) :
    act (gateOp (andCompute W)) φ = act (andOp W) φ :=
  clm_eq_of_ket (act (gateOp (andCompute W))) (act (andOp W)) φ fun y hy => by
    have hya : y W.a = 0 := by
      by_contra h
      exact hy (hφ y h)
    rw [act_compute_ket W hya, act_andOp_ket]

/-- The claim `TStateInput`. -/
theorem t_state_input : TStateInput := by
  intro n a φ hφ z
  have hprep : ∀ y : Qubits n, y a = 0 →
      act (gateOp (tPrep a)) (ket y) =
        κ • (ket y + pv (Real.pi / 4) 1 • ket (Function.update y a 1)) := by
    intro y hy
    have h0 : ∀ θ, pv θ 0 = 1 := fun _ => rfl
    have h1 : Function.update y a 0 = y := by
      rw [← hy, Function.update_eq_self]
    have hsy : sgn (y a) = 1 := by
      rw [hy]
      rfl
    rw [tPrep, act_app, act_H_wire, h1, hsy, one_smul]
    simp only [map_smul, map_add, act_T_wire, hy, Function.update_self, h0, one_smul]
  rw [tInput, act_eq_sum_ket, Finset.sum_eq_single (Function.update z a 0)]
  · have hu : Function.update z a 0 a = 0 := Function.update_self ..
    rw [hprep _ hu, Function.update_idem]
    have hb := bit_eq_zero_or_one (z a)
    rcases hb with hb | hb
    · have h1 : Function.update z a 0 = z := by
        rw [← hb, Function.update_eq_self]
      have h2 : z ≠ Function.update z a 1 := fun h => by
        have := congrFun h a
        rw [Function.update_self, hb] at this
        exact absurd this (by decide)
      simp [h1, hb, ket_apply, h2, κ]
    · have h1 : Function.update z a 1 = z := by
        rw [← hb, Function.update_eq_self]
      have h2 : z ≠ Function.update z a 0 := fun h => by
        have := congrFun h a
        rw [Function.update_self, hb] at this
        exact absurd this (by decide)
      simp [h1, hb, ket_apply, h2, pv, κ]
  · intro y _ hy
    by_cases hya : y a = 0
    · rw [hprep y hya]
      have h1 : z ≠ y := by
        rintro rfl
        exact hy (by rw [← hya, Function.update_eq_self])
      have h2 : z ≠ Function.update y a 1 := by
        rintro rfl
        apply hy
        rw [Function.update_idem, ← hya, Function.update_eq_self]
      simp [ket_apply, h1, h2]
    · rw [hφ y hya, mul_zero]
  · simp

/-- The claim `AndComputeCorrect`. -/
theorem and_compute_correct : AndComputeCorrect := by
  intro n W φ hφ
  refine ⟨?_, act_andOp_entry W hφ, andHolds_of_ancillaZero W hφ⟩
  rw [← act_andCompute W hφ, andCompute, act_app]
  rfl

/-- The claim `TemporaryAnd`. -/
theorem temporary_and : TemporaryAnd := by
  intro n W φ hn hφ
  rw [act_andCompute W hφ]
  have hnorm : ‖act (andOp W) φ‖ = 1 := by
    rw [norm_act_unitary (andOp_mem W), hn]
  obtain ⟨h1, h2, h3, h4⟩ := and_uncompute_correct n W _ hnorm (andHolds_of_ancillaZero W hφ)
  rw [act_andOp_andOp] at h3 h4
  refine ⟨h1, h2, h3, h4, fun b => ?_⟩
  rw [(and_uncompute_cost n W).1 b, tCount_andCompute]

/-- The claim `ReverseAlternative`. -/
theorem reverse_alternative : ReverseAlternative := by
  intro n W
  refine ⟨fun ψ hψ => ⟨?_, ancillaZero_of_andHolds W hψ⟩, ?_, ?_, ?_⟩
  · have hz := ancillaZero_of_andHolds W hψ
    have hbody : act (gateOp (andBody W)) (tInput W.a (act (andOp W) ψ)) = ψ := by
      have h := (and_compute_correct n W _ hz).1
      rwa [act_andOp_andOp] at h
    have hinv : gateOp (Circuit.inverse (fun _ g => g.adjoint) (andBody W)) =
        (gateOp (andBody W))ᴴ :=
      Circuit.eval_inverse _ _ (fun k g => (gates_unitary k g).2) _
    have hU : (gateOp (andBody W))ᴴ * gateOp (andBody W) = 1 := by
      rw [← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff'.1 (gateOp_mem _)
    conv_lhs => rw [← hbody]
    rw [hinv, ← act_mul_apply, hU, act_one]
    rfl
  · rw [tCount_inverse, tCount_andBody]
  · rw [tCount_inverse, tCount_andBody, tCount_tPrep]
  · rw [tCount_inverse, tCount_andBody, tCount_tPrep, tCount_andCompute]

/-- **The statement of item `MBU`.** Gidney (arXiv:1709.06648v3) Figure 3. -/
theorem statement : Statement :=
  ⟨t_state_input, and_compute_correct, and_compute_cost, and_uncompute_correct,
    and_uncompute_cost, temporary_and, reverse_alternative⟩

end

end QCertBench.MBU
