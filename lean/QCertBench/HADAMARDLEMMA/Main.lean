import QCertBench.HADAMARDLEMMA.Expansion
import QCertBench.HADAMARDLEMMA.Bounds

/-!
# HADAMARDLEMMA: the main theorem

`statement : Statement`: KLLR17 Lemma 19 with (89)–(93) (`lemma19`, in `Taylor.lean`), CSTWZ19
(39) (`eq39`, in `Expansion.lean`) and CSTWZ19 Theorem 10 (`theorem10`, below: (46)–(47) from
`expansion`, (48)–(49) from `norm_remainder_le`).
-/

namespace QCertBench.HADAMARDLEMMA

open Matrix
open scoped Matrix.Norms.L2Operator Nat

/-- **CSTWZ19 Theorem 10**, Eqs. (46)–(50). -/
theorem theorem10 : Theorem10 := by
  intro ι _ _ s A B p
  refine ⟨fun hp => ?_, fun τ => ?_, fun hA τ => ?_⟩
  · obtain ⟨C, hC⟩ := expansion s A B p hp
    exact ⟨fun j => C j, fun τ => by
      rw [hC τ, Fin.sum_univ_eq_sum_range (fun j => τ ^ j • C j) p]⟩
  · have hw : ∀ i (u : ℝ), |u| ≤ |τ| →
        ‖NormedSpace.exp (u • A i)‖ ≤ Real.exp (|τ| * ‖A i‖) ∧
          ‖NormedSpace.exp (-(u • A i))‖ ≤ Real.exp (|τ| * ‖A i‖) := by
      intro i u hu
      have hb : ‖u • A i‖ ≤ |τ| * ‖A i‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      exact ⟨(TROTTER.norm_exp_le _).trans (Real.exp_le_exp.2 hb),
        (TROTTER.norm_exp_le _).trans (Real.exp_le_exp.2 (by rw [norm_neg]; exact hb))⟩
    refine (norm_remainder_le A (fun i => |τ| * ‖A i‖) B p τ (fun i => by positivity) hw).trans
      (le_of_eq ?_)
    congr 2
    rw [← Finset.mul_sum]; ring
  · have hw : ∀ i (u : ℝ), |u| ≤ |τ| →
        ‖NormedSpace.exp (u • A i)‖ ≤ Real.exp 0 ∧ ‖NormedSpace.exp (-(u • A i))‖ ≤ Real.exp 0 := by
      intro i u _
      rw [Real.exp_zero]
      exact ⟨TROTTER.norm_expPath_le_one (hA i) u, by
        rw [← neg_smul]; exact TROTTER.norm_expPath_le_one (hA i) (-u)⟩
    simpa using norm_remainder_le A (fun _ => 0) B p τ (fun _ => le_rfl) hw

/-- **The statement of item `HADAMARDLEMMA`.** -/
theorem statement : Statement :=
  ⟨lemma19, eq39, theorem10⟩

end QCertBench.HADAMARDLEMMA
