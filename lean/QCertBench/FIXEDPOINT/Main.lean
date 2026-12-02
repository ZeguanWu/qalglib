import QCertBench.FIXEDPOINT.Evaluation
import QCertBench.FIXEDPOINT.Angle

/-!
# FIXEDPOINT: main theorem

`statement` is the theorem of item `FIXEDPOINT`: the conjunction of the claims of
`QCertBench.FIXEDPOINT.Statement`, proved in `QCertBench.FIXEDPOINT.Basic` (`Representation`,
`Truncation`, `Precision`), `QCertBench.FIXEDPOINT.Evaluation` (`ClassicalEvaluation` with `C = 6`,
`FunctionEvaluation`, `FunctionEvaluation2`, `FixedPointAddition` with `C = 46`) and
`QCertBench.FIXEDPOINT.Angle` (`AngleRange`, `AngleError`).

`angle_map` is the instance of `FunctionEvaluation` that Lin Lin's Eq. (4.52) uses, written out
for later items (block `crot`).
-/

namespace QCertBench.FIXEDPOINT

open QCertBench.CIRCUIT QCertBench.ARITH

theorem statement : Statement :=
  ⟨representation, truncation, precision, classical_evaluation, function_evaluation,
    function_evaluation2, fixed_point_addition, angle_range, angle_error⟩

/-- **The angle register** (Lin Lin Eq. (4.52), written out of place as Eq. (1.83)): for every
`C`, `d ≥ 1` and `d'`, a garbage-free circuit of `X`, CNOT and Toffoli gates maps `|λ⟩|y⟩|0⟩` to
`|λ⟩|y ⊕ θ̃⟩|0⟩`, where `θ̃` is the `d'`-bit representation of `arcsin(C/λ)/π` at the value of
the `d`-bit register `λ`. For `C ≤ λ` its error is bounded by `AngleError`. -/
theorem angle_map (C : ℝ) (d d' : ℕ) (hd : 1 ≤ d) :
    ∃ (w : ℕ) (R : Circuit Gate (d + d' + w)), (∀ i ∈ R, InGateSet i) ∧
      ∀ (x : Qubits d) (y : Qubits d'),
        act (Circuit.eval (fun _ s => s.mat) R)
            (ket (Fin.append (Fin.append x y) (0 : Qubits w))) =
          ket (Fin.append (Fin.append x (y + trunc d' (hhlAngle C (fracVal x)))) (0 : Qubits w)) := by
  obtain ⟨w, R, hR, h⟩ := function_evaluation (hhlAngle C) d d' hd
  exact ⟨w, R, hR, fun x y => (h x y).1⟩

end QCertBench.FIXEDPOINT
