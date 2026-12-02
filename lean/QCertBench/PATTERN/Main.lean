import QCertBench.PATTERN.Signals
import QCertBench.PATTERN.Syntax
import QCertBench.PATTERN.Basis
import QCertBench.PATTERN.Statement2

/-!
# PATTERN: the main theorem

`statement2 : Statement2`, the item's target since Astra's first review (reading R16, `QCertBench.PATTERN.Statement2`), and `statement : Statement`, the first frozen statement, which stays proved: its extra parts (`Actions`, `DependentMeasurement`, `PauliMeasurements`, `LiveSets`, `Counts`) are properties DKP07 asserts without proof, excluded from the target (issue PATTERN-5) and kept as lemmas for later items.

For later items (PATTERNSEM, OPENGRAPH, the MCALC, MBFLOW and MBUNIV items):
* `Signals`: `Signal.eval_zero`, `eval_one`, `eval_out`, `eval_add`, `eval_congr`, `eval_update`,
  `mem_dom_iff`, `eval_injective`.
* `Syntax`: `mem_preparedIn`, `mem_measuredIn` (by position), `Pattern.mem_live`, `live_zero`,
  `live_succ`, `live_length`, `live_subset`, `liveStep`, `qubits_subset_live`, `runnable_definite`,
  `valid_implicit_iff`, `nodup_measured`, `measuredIn_eq`, `nodup_prepared`, `prepared_union`,
  `prepared_card`; `Cmd.mem_qubits_of_prepOf`, `Cmd.mem_qubits_of_measOf`.
* `Basis`: `ketPM_apply_zero`, `ketPM_apply_one`, `inner_ketPM`, `act_X_ketPM`, `act_Z_ketPM`,
  `ketPM_add_two_pi_mul`, `ketPM_congr_angle`, `ketbra_act`, `ketbra_smul_of_unit`, `inner_act`,
  `measPM_apply`, `orthonormal_ketPM`, `sum_inner_ketPM`, `isProjMeas_measPM`, `act_dep_ketPM`,
  `phase_mul_conj`.
-/

namespace QCertBench.PATTERN

universe u

/-- The first frozen statement of item `PATTERN`, proved; since R16 it is not the target (its extra
parts are PATTERN-5's excluded properties, kept as lemmas). -/
theorem statement : Statement.{u} :=
  ⟨signals, definiteness, liveSets, counts, measBasis, pauliMeasurements, anglesMod2Pi, actions,
    dependentMeasurement⟩

/-- **The claim `ActionsCommute`** (DKP07 p. 6, after Eq. (3)): `−(α + π)` and `−α + π` differ by
`2π`. -/
theorem actionsCommute : ActionsCommute := by
  intro α
  have h : ((-(α + Real.pi) : ℝ) : Real.Angle) = ((-α + Real.pi : ℝ) : Real.Angle) :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-1, by push_cast; ring⟩
  exact ⟨h, fun b => congrFun (ketPM_congr_angle h) b⟩

/-- **The theorem of item `PATTERN`** (second reading, R16). -/
theorem statement2 : Statement2.{u} :=
  ⟨signals, definiteness, measBasis, anglesMod2Pi, actionsCommute⟩

end QCertBench.PATTERN
