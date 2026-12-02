import QCertBench.FVDG.Basic
import QCertBench.DENSITY.Sanity

/-!
# SSOQLSP: discarding the ancillas (the partial trace over the first qubits)

SSO19's ancillas come first (`Z ⊗ 1`, `σ^± ⊗ ·`), so its output `ρ_x` is item `DENSITY`'s `trA` of the register's
state. Block `ssoqlsp` (issue SSO-2) records that discarding them does not increase the trace distance (TQI (1.183))
and that no item had proved it for `trA`: item `FVDG`'s `traceNorm_trB_le` is the `trB` form. This file proves it
by FVDG's route, a local derivation:
* `traceNorm_trA_le`: `‖Tr_A X‖₁ ≤ ‖X‖₁`. With a unitary `W` attaining `‖Tr_A X‖₁ = Tr(W Tr_A X)` (FVDG's
  `exists_unitary_trace_eq`), `Tr(W Tr_A X) = Tr((1 ⊗ W)X)` (DENSITY's `trace_one_kron_mul`), and `1 ⊗ W` is unitary, so
  FVDG's `norm_trace_mul_le` bounds it by `‖X‖₁`;
* `traceDist_trA_le`: `D(Tr_A X, Tr_A Y) ≤ D(X, Y)`;
* `trA_ketbra_tensor`: `Tr_A |u⟩⟨u| ⊗ |v⟩⟨v| = |v⟩⟨v|` for a unit `u` (DENSITY's `ketbra_tensor`, `trA_kron`).
-/

namespace QCertBench.SSOQLSP

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.TRACEDIST
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {m n : ℕ}

/-- `1 ⊗ W` is unitary when `W` is. -/
lemma one_kron_mem {W : Op n} (hW : W ∈ unitaryGroup (Qubits n) ℂ) :
    kron (1 : Op m) W ∈ unitaryGroup (Qubits (m + n)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, kron_conjTranspose, kron_mul_kron,
    conjTranspose_one, Matrix.one_mul, FIDELITY.mul_conjTranspose_self_of_mem hW, kron_one_one]

/-- **TQI (1.183) for the first registers**: `‖Tr_A X‖₁ ≤ ‖X‖₁` (FVDG's route, issue SSO-2). -/
theorem traceNorm_trA_le (X : Op (m + n)) : traceNorm (trA X) ≤ traceNorm X := by
  obtain ⟨W, hW, hWX⟩ := FVDG.exists_unitary_trace_eq (trA X)
  have h := FVDG.norm_trace_mul_le (FVDG.l2_opNorm_le_one_of_mem (one_kron_mem (m := m) hW)) X
  rw [trace_one_kron_mul, hWX, Complex.norm_real, Real.norm_of_nonneg (HELSTROM.traceNorm_nonneg _)] at h
  exact h

/-- `Tr_A` is additive: `Tr_A(X − X') = Tr_A X − Tr_A X'`. -/
lemma trA_sub (X X' : Op (m + n)) : trA (X - X') = trA X - trA X' := by
  rw [← trAₗ_apply, ← trAₗ_apply, ← trAₗ_apply, map_sub]

/-- **Discarding the first registers does not increase the trace distance.** -/
theorem traceDist_trA_le (X Y : Op (m + n)) : traceDist (trA X) (trA Y) ≤ traceDist X Y := by
  unfold traceDist
  rw [← trA_sub]
  exact div_le_div_of_nonneg_right (traceNorm_trA_le _) zero_le_two

/-- `Tr_A |u⟩⟨u| ⊗ |v⟩⟨v| = |v⟩⟨v|` for a unit vector `u`. -/
lemma trA_ketbra_tensor {u : State m} (hu : ‖u‖ = 1) (v : State n) :
    trA (ketbra (tensor u v)) = ketbra v := by
  rw [ketbra_tensor, trA_kron, (isDensity_ketbra hu).2, one_smul]

end

end QCertBench.SSOQLSP
