import QCertBench.SK.Basic

/-!
# SK: the basic approximation (DN05 §3, the base case)

DN05: "Since `ϵ₀` is a constant, in principle this preprocessing stage may be accomplished simply
by enumerating and storing a large number of instruction sequences from `𝒢`, say up to some
sufficiently large (but fixed) length `l₀`, and then providing a lookup routine which, given `U`,
returns the closest sequence." A local derivation (issue SK-8): `SU(d)` is compact (closed and
bounded in the finite-dimensional space of matrices), the open balls of radius `ϵ₀` around the
operators of sequences from `𝒢` cover it (Definition 1, item 3), so finitely many do; `l₀` is the
longest of those sequences, and the closest sequence of length at most `l₀` is at least as close.
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

theorem isClosed_SU (d : ℕ) : IsClosed (SU d : Set (Mat d)) := by
  have h : (SU d : Set (Mat d)) = {U | U * star U = 1} ∩ {U | U.det = 1} := by
    ext U
    simp [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  rw [h]
  exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
    (isClosed_eq (continuous_id.matrix_det) continuous_const)

theorem isCompact_SU (d : ℕ) : IsCompact (SU d : Set (Mat d)) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_SU d) ?_
  rw [isBounded_iff_forall_norm_le]
  exact ⟨1, fun U hU => norm_le_one_of_unitary (unitary_of_SU hU)⟩

/-- **DN05 §3, the basic approximation.** -/
theorem basicApproximation : BasicApproximation := by
  intro d 𝒢 h𝒢 ε₀ h0
  obtain ⟨-, -, hdense⟩ := h𝒢
  have hcover : (SU d : Set (Mat d)) ⊆
      ⋃ S : {S : List (Mat d) // IsSeq 𝒢 S}, Metric.ball (seqOp S.1) ε₀ := by
    intro U hU
    obtain ⟨S, hS, hd⟩ := hdense U hU ε₀ h0
    exact Set.mem_iUnion.2 ⟨⟨S, hS⟩, by rw [Metric.mem_ball, dist_eq_norm]; exact hd⟩
  obtain ⟨t, ht⟩ := (isCompact_SU d).elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hcover
  refine ⟨t.sup fun S => S.1.length, fun U hU => ?_⟩
  obtain ⟨S, hSt, hUS⟩ := Set.mem_iUnion₂.1 (ht hU)
  rw [Metric.mem_ball, dist_eq_norm] at hUS
  obtain ⟨-, -, hmin⟩ := lookup_spec 𝒢 (t.sup fun S => S.1.length) U
  exact (hmin S.1 S.2 (Finset.le_sup (f := fun S => S.1.length) hSt)).trans_lt hUS

end

end QCertBench.SK
