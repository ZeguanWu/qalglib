import QCertBench.FIXEDPOINT.Basic
import QCertBench.FIXEDPOINT.Complete
import QCertBench.UNCOMPUTE.Bennett
import QCertBench.ADDERS.Main

/-!
# FIXEDPOINT: reversible evaluation and fixed-point addition

Proofs of `ClassicalEvaluation` (functional completeness, `Complete.lean`, with Bennett's
garbage-free circuit of item `UNCOMPUTE`, `C = 6`), `FunctionEvaluation`, `FunctionEvaluation2`
and `FixedPointAddition` (VBE's plain adder of item `ADDERS`, with ADDERS' constant).
-/

namespace QCertBench.FIXEDPOINT

open QCertBench.CIRCUIT QCertBench.ARITH

/-! ## Classical functions, reversibly -/

/-- **Claim `ClassicalEvaluation`**, with `C = 6` (Bennett's circuit of item `UNCOMPUTE`, on a
workspace of `g` qubits). -/
theorem classical_evaluation : ClassicalEvaluation :=
  ⟨6, fun _ _ F hd => exists_boolCircuit hd F, fun _ _ _ c =>
    ⟨UNCOMPUTE.bennett c, fun _ hi => UNCOMPUTE.inGateSet_of_mem_bennett c hi,
      UNCOMPUTE.length_bennett_le c, UNCOMPUTE.act_bennett c⟩⟩

/-- **Claim `FunctionEvaluation`**. -/
theorem function_evaluation : FunctionEvaluation := by
  intro f d d' hd
  obtain ⟨g, c, hc⟩ := exists_boolCircuit hd (evalBits f d d')
  refine ⟨g, UNCOMPUTE.bennett c, fun _ hi => UNCOMPUTE.inGateSet_of_mem_bennett c hi,
    fun x y => ⟨?_, fun h0 h1 => ⟨fracVal_trunc_le h0 h1, lt_fracVal_trunc_add h0 h1⟩⟩⟩
  rw [UNCOMPUTE.act_bennett, hc]

/-- **Claim `FunctionEvaluation2`**: the two numbers are the two halves of one input register. -/
theorem function_evaluation2 : FunctionEvaluation2 := by
  intro f d₁ d₂ d' hd
  obtain ⟨g, c, hc⟩ := exists_boolCircuit hd fun u : Qubits (d₁ + d₂) =>
    evalBits2 f d₁ d₂ d' (fun i => u (Fin.castAdd d₂ i)) (fun i => u (Fin.natAdd d₁ i))
  refine ⟨g, UNCOMPUTE.bennett c, fun _ hi => UNCOMPUTE.inGateSet_of_mem_bennett c hi,
    fun x₁ x₂ y => ⟨?_, fun h0 h1 => ⟨fracVal_trunc_le h0 h1, lt_fracVal_trunc_add h0 h1⟩⟩⟩
  rw [UNCOMPUTE.act_bennett, hc]
  simp only [Fin.append_left, Fin.append_right]

/-! ## Fixed-point addition -/

/-- A leading `0` does not change the integer a label encodes. -/
lemma toNat_cons_zero {d : ℕ} (b : Qubits d) :
    toNat (Fin.cons (0 : Fin 2) b : Qubits (d + 1)) = toNat b := by
  unfold CIRCUIT.toNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ]
  have h0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  rw [h0, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  omega

/-- **Claim `FixedPointAddition`**, with ADDERS' constant (`C = 46`). -/
theorem fixed_point_addition : FixedPointAddition := by
  obtain ⟨C, hC⟩ := ADDERS.linear_size
  refine ⟨C, fun d hd => ⟨(ADDERS.gate_set d 0).1, (hC d 0 hd).1, fun a b => ?_⟩⟩
  have hb : toNat (Fin.cons (0 : Fin 2) b : Qubits (d + 1)) < 2 ^ d := by
    rw [toNat_cons_zero]
    exact FIXEDPOINT.toNat_lt b
  obtain ⟨s, hs, e⟩ := ADDERS.plain_adder d a _ hb
  refine ⟨s, ?_, e⟩
  rw [fixVal, hs, toNat_cons_zero, fracVal_eq, fracVal_eq]
  push_cast
  ring

end QCertBench.FIXEDPOINT
