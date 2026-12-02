import QCertBench.AGGWTOMO.Thm23

/-!
# AGGWTOMO: main theorem

`statement` is the theorem of item `AGGWTOMO`: the conjunction of the claims of
`QCertBench.AGGWTOMO.Statement`. The proofs are in
* `Basic.lean`, `Lemmas.lean`: Lemma 6, Lemma 3 in the form used, the phase remark, footnote 3;
* `Lemma5.lean`: Lemma 5 from item `QUBSIM`;
* `Cor9a.lean` … `Cor9d.lean`: Corollary 9 and two of its proof steps;
* `Impl.lean` … `Impl4.lean`: Proposition 22's block-encoding as a program calling `U`, controlled
  through one ancilla, and inlined into Corollary 9's program;
* `Prop22a.lean` … `Prop22c.lean`: Proposition 22;
* `Thm23.lean` and below: Theorem 23, first term.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.KPTOMO Finset

noncomputable section

/-- `‖v‖_q ≤ d^{1/q} ‖v‖_∞` for a vector supported on `[d]` (Corollary 12's second term). -/
lemma lqNorm_le {m d : ℕ} {q : ℝ} (hq : 0 < q) {η : ℝ} (hη : 0 ≤ η) (v : Qubits m → ℂ)
    (hsupp : ∀ i, d ≤ toNat i → v i = 0) (hv : ∀ i, ‖v i‖ ≤ η) :
    lqNorm q v ≤ (d : ℝ) ^ (1 / q) * η := by
  unfold lqNorm
  have hsum : ∑ i, ‖v i‖ ^ q ≤ d * η ^ q := by
    calc ∑ i, ‖v i‖ ^ q = ∑ i ∈ dSet d, ‖v i‖ ^ q := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
          simp only [dSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          rw [hsupp i hi, norm_zero, Real.zero_rpow hq.ne']
      _ ≤ ∑ _i ∈ (dSet d : Finset (Qubits m)), η ^ q :=
          Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (hv i) hq.le
      _ = (dSet d : Finset (Qubits m)).card * η ^ q := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * η ^ q := by
          gcongr
          exact_mod_cast card_dSet_le d
  calc (∑ i, ‖v i‖ ^ q) ^ (1 / q) ≤ ((d : ℝ) * η ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) hsum (by positivity)
    _ = (d : ℝ) ^ (1 / q) * η := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), one_div,
          Real.rpow_rpow_inv hη hq.ne']

theorem theorem23 : Theorem23 := by
  obtain ⟨C, hC, core⟩ := thm23_core
  refine ⟨C, hC, fun m d ε δ hd hdm hε hδ hδ1 => ⟨core m d ε δ hd hdm hε hδ hδ1, fun q hq => ?_⟩⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : 0 < q := by linarith
  have hdq : 0 < (d : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos hd0 _
  set ε' := ε / (d : ℝ) ^ (1 / q) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨A, est, h1, h2, hf, hi, hsupp, hsucc⟩ := core m d ε' δ hd hdm hε'0 hδ hδ1
  have hconv : Real.sqrt d / ε' = (d : ℝ) ^ (1 / 2 + 1 / q) / ε := by
    rw [hε', div_div_eq_mul_div, Real.rpow_add hd0, Real.sqrt_eq_rpow]
  refine ⟨A, est, ?_, ?_, hf, hi, hsupp, fun U hU hInD => ?_⟩
  · rw [← hconv]
    exact h1
  · intro h
    rw [← hconv]
    exact h2 h
  · refine (sampleProb_mono (runDist_nonneg A U) ?_).trans (hsucc U hU hInD)
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    by_contra hall
    push Not at hall
    have hle := lqNorm_le hq0 hε'0.le (fun i => est ω i - amp U i)
      (fun i hi' => by rw [hsupp ω i hi', hInD i hi', sub_zero]) hall
    rw [hε', mul_div_cancel₀ _ hdq.ne'] at hle
    linarith

/-- The statement of item `AGGWTOMO`. -/
theorem statement : Statement :=
  ⟨lemma6, lemma3, phaseRemark, lemma5, footnote3, cor9GradBound, cor9Closeness, corollary9,
    proposition22, theorem23⟩

end

end QCertBench.AGGWTOMO
