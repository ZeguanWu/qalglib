import QCertBench.CZCNOTPAT.Statement

/-!
# CZCNOTPAT: the five patterns are valid (proof)

Item PATTERN's `Valid` is decidable on the command sequence ("statically verifiable", DKP07
p. 7); for these concrete patterns it is decided by the kernel. This module imports only the
statement, so that the decision procedure is item PATTERN's instance.
-/

namespace QCertBench.CZCNOTPAT

theorem czPattern_valid : czPattern.Valid := of_decide_eq_true (by rfl)

theorem wirePattern_valid : wirePattern.Valid := of_decide_eq_true (by rfl)

theorem phasePattern_valid (α : ℝ) : (phasePattern α).Valid := of_decide_eq_true (by rfl)

theorem rotationPattern_valid (α β γ : ℝ) : (rotationPattern α β γ).Valid :=
  of_decide_eq_true (by rfl)

theorem cnotPattern_valid : cnotPattern.Valid := of_decide_eq_true (by rfl)

end QCertBench.CZCNOTPAT
