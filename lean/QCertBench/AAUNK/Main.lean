import QCertBench.AAUNK.Process
import QCertBench.AAUNK.Sums

/-!
# AAUNK: the main theorem

`statement` is the theorem of item `AAUNK`: the frozen `Statement` (`Statement.lean`; SHA-256 in
`items/AAUNK/FROZEN.sha256`). The route is recorded in `items/AAUNK/ITEM.md`:
* `Basic.lean`: the law of one round;
* `Eq9.lean`: BHMT Eq. (9), corrected, and the failure bound of a round;
* `Process.lean`: the mean cost as a sum over rounds, by independence;
* `Sums.lean`: BHMT's `T₁ + T₂`;
* this file: almost sure halting, and the case `a = 0`, where `Q` fixes `𝒜|0⟩`.
-/

namespace QCertBench.AAUNK

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

universe u

noncomputable section

variable {n : ℕ}

/-- For `a = 0`, the state `𝒜|0⟩` is orthogonal to the good space, so `Q` fixes it (the case `a = 0`
of AA-6, derived here), and every attempt leaves it. -/
theorem attemptState_of_zero {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (χ : Qubits n → Fin 2) (ha : goodProb χ (act U (ket 0)) = 0) (j : ℕ) :
    attemptState U χ j = act U (ket 0) := by
  set ψ := act U (ket 0) with hψ
  have hnorm : ‖ψ‖ = 1 := norm_act_ket_zero hU
  have hgood : (goodSub χ).starProjection ψ = 0 := by
    have h := (goodProb_eq_succProb χ ψ).symm.trans ha
    rw [ROT2.succProb, sq_eq_zero_iff, norm_eq_zero] at h
    exact h
  have hmem : ψ ∈ (goodSub χ)ᗮ := (Submodule.starProjection_apply_eq_zero_iff _).1 hgood
  have hfix : ROT2.iter (goodSub χ) ψ ψ = ψ := by
    rw [ROT2.iter_apply, ROT2.reflSub_of_mem_orthogonal hmem, ROT2.reflState_apply,
      inner_self_eq_norm_sq_to_K, hnorm]
    simp [two_smul]
  rw [attemptState, run_aaProgram hU]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp]
    change (ROT2.iter (goodSub χ) ψ ^ j) (ROT2.iter (goodSub χ) ψ ψ) = ψ
    rw [hfix]
    exact ih

/-- **BHMT Theorem 3**, its upper half. -/
theorem theorem3_proof : Theorem3.{u} := by
  intro c hc1 hc2 n U χ hU Ω _ P _ rounds hrun
  refine ⟨output_good, fun ha => ?_, fun ha => ?_⟩
  · have hE : ∫⁻ ω, cost χ rounds ω ∂P ≤
        ENNReal.ofReal (qsearchConst c / Real.sqrt (goodProb χ (act U (ket 0)))) :=
      (lintegral_cost_le hrun hU hc1).trans (expected_sum_le hU χ hc1 hc2 ha)
    refine ⟨?_, hE⟩
    have hfin : ∫⁻ ω, cost χ rounds ω ∂P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
    filter_upwards [ae_lt_top (measurable_cost hrun) hfin] with ω hω
    refine output_isSome ω ?_
    by_contra hno
    rw [cost_top ω hno] at hω
    exact lt_irrefl _ hω
  · have hstep : ∀ M : ℕ, stepSevenProb U χ M = 0 := fun M =>
      Finset.sum_eq_zero fun j _ => by rw [attemptState_of_zero hU χ ha j, ha, mul_zero]
    have hfail : ∀ l, P (rounds l ⁻¹' failSet χ) = 1 := fun l => by
      rw [measure_fail hrun hU hc1, failProb, ha, hstep]
      simp
    have hall : ∀ᵐ ω ∂P, ∀ l, ω ∈ rounds l ⁻¹' failSet χ :=
      ae_all_iff.2 fun l => mem_ae_iff.2 ((prob_compl_eq_zero_iff
        (hrun.measurable l MeasurableSet.of_discrete)).2 (hfail l))
    filter_upwards [hall] with ω hω
    have hno : ¬ ∃ l, ω ∈ stopEvent χ rounds l := by
      rintro ⟨l, hl⟩
      have := hω l
      simp only [Set.mem_preimage, failSet, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ,
        true_and] at this
      rcases hl with h | h
      · exact this.1 h
      · exact this.2 h
    exact ⟨output_none ω hno, cost_top ω hno⟩

/-- **The statement of item `AAUNK`.** -/
theorem statement : Statement.{u} :=
  ⟨eq9_proof, theorem3_proof⟩

end

end QCertBench.AAUNK
