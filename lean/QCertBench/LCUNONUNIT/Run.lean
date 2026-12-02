import QCertBench.LCUNONUNIT.Exact

/-!
# LCUNONUNIT: the run of QSearch (Lemma 7's success and expected cost)

* `totalUses_PB`, `totalUses_U`, `totalUses_V`: a run calls `P_B` and `U` as often as item `AAUNK`'s `cost` counts
  `𝒜` and `𝒜⁻¹`, and `V` twice as often (`roundUses_*`, from the programs' counts).
* `badSet_null`: almost surely no round shows a good flag outcome for an attempt whose good probability is `0`.
* `run_claims`: with item `AAUNK`'s Theorem 3 for `𝒜` and the initial success probability `(‖M|b⟩‖/α)² > 0`: almost
  surely the run stops, at an attempt that leaves `±|0^{m+t}⟩ ⊗ M|b⟩/‖M|b⟩‖` (`exact_attempt`), and the expected
  calls are at most `qsearchConst c · α/‖M|b⟩‖` (twice that for `V`).
-/

namespace QCertBench.LCUNONUNIT

open QCertBench.CIRCUIT QCertBench.Query QCertBench.LCUEXACT Matrix MeasureTheory
open scoped ENNReal

universe u

noncomputable section

variable {K m t s : ℕ}

/-! ## The calls of a run -/

lemma roundUses_PB (r : AAUNK.Round (m + (t + s))) :
    roundUses Box.PB r = AAUNK.roundCost (flagsZero m t s) r := by
  rw [roundUses, AAUNK.roundCost, uses_attemptProg_PB, uses_attemptProg_PB,
    AAUNK.applications_aaProgram, AAUNK.applications_aaProgram]

lemma roundUses_U (r : AAUNK.Round (m + (t + s))) :
    roundUses Box.U r = AAUNK.roundCost (flagsZero m t s) r := by
  rw [roundUses, AAUNK.roundCost, uses_attemptProg_U, uses_attemptProg_U,
    AAUNK.applications_aaProgram, AAUNK.applications_aaProgram]

lemma roundUses_V (r : AAUNK.Round (m + (t + s))) :
    roundUses Box.V r = 2 * AAUNK.roundCost (flagsZero m t s) r := by
  rw [roundUses, AAUNK.roundCost, uses_attemptProg_V, uses_attemptProg_V,
    AAUNK.applications_aaProgram, AAUNK.applications_aaProgram]
  split_ifs <;> ring

section Run

variable {Ω : Type u} (rounds : ℕ → Ω → AAUNK.Round (m + (t + s)))

lemma totalUses_PB (ω : Ω) :
    totalUses rounds Box.PB ω = AAUNK.cost (flagsZero m t s) rounds ω := by
  simp only [totalUses, AAUNK.cost, roundUses_PB]

lemma totalUses_U (ω : Ω) :
    totalUses rounds Box.U ω = AAUNK.cost (flagsZero m t s) rounds ω := by
  simp only [totalUses, AAUNK.cost, roundUses_U]

lemma totalUses_V (ω : Ω) :
    totalUses rounds Box.V ω = 2 * AAUNK.cost (flagsZero m t s) rounds ω := by
  rw [totalUses, AAUNK.cost, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [roundUses_V]
  split_ifs
  · push_cast
    rfl
  · rw [mul_zero]

/-- The attempt that stops the run is that of a round in which the run stops. -/
lemma stopAttempt_eq {ω : Ω} (h : ∃ l, ω ∈ AAUNK.stopEvent (flagsZero m t s) rounds l) :
    ∃ l, ω ∈ AAUNK.stopEvent (flagsZero m t s) rounds l ∧
      stopAttempt rounds ω =
        if flagsZero m t s (rounds l ω).1 = 1 then some 0 else some (rounds l ω).2.1 := by
  unfold stopAttempt
  rw [dite_eq_left_of_eq_true (eq_true h)]
  refine ⟨_, ?_, rfl⟩
  convert Nat.find_spec h

end Run

/-! ## Outcomes of probability zero -/

section Null

variable {n : ℕ}

/-- A state whose good probability is `0` gives a good outcome with probability `0`. -/
lemma bornLaw_good_null (χ : Qubits n → Fin 2) (φ : State n) :
    AAUNK.bornLaw φ {z | χ z = 1 ∧ AA.goodProb χ φ = 0} = 0 := by
  by_cases h : AA.goodProb χ φ = 0
  · have hs : {z | χ z = 1 ∧ AA.goodProb χ φ = 0} = {z | χ z = 1} := by
      ext z
      simp [h]
    rw [hs, AAUNK.bornLaw_good, h, ENNReal.ofReal_zero]
  · have hs : {z | χ z = 1 ∧ AA.goodProb χ φ = 0} = ∅ := by
      ext z
      simp [h]
    rw [hs, measure_empty]

/-- The rounds that show a good outcome of an attempt whose good probability is `0`. -/
def badSet (U : Op n) (χ : Qubits n → Fin 2) : Set (AAUNK.Round n) :=
  {r | (χ r.1 = 1 ∧ AA.goodProb χ (AAUNK.attemptState U χ 0) = 0) ∨
    (χ r.2.2 = 1 ∧ AA.goodProb χ (AAUNK.attemptState U χ r.2.1) = 0)}

lemma roundLaw_badSet (U : Op n) (χ : Qubits n → Fin 2) (c : ℝ) (l : ℕ) :
    AAUNK.roundLaw U χ c l (badSet U χ) = 0 := by
  have hsub : badSet U χ ⊆
      {z | χ z = 1 ∧ AA.goodProb χ (AAUNK.attemptState U χ 0) = 0} ×ˢ Set.univ ∪
        Set.univ ×ˢ {p : ℕ × Qubits n | χ p.2 = 1 ∧ AA.goodProb χ (AAUNK.attemptState U χ p.1) = 0} := by
    rintro r (h | h)
    · exact Or.inl ⟨h, trivial⟩
    · exact Or.inr ⟨trivial, h⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [AAUNK.roundLaw, Measure.prod_prod, bornLaw_good_null, zero_mul]
  · rw [AAUNK.roundLaw, Measure.prod_prod]
    refine mul_eq_zero_of_right _ ?_
    simp only [AAUNK.pickLaw, Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left MeasurableSet.of_discrete]
    exact mul_eq_zero_of_right _ (bornLaw_good_null χ _)

/-- **Almost surely no round shows a good outcome of an attempt whose good probability is `0`.** -/
theorem ae_not_badSet {c : ℝ} {U : Op n} {χ : Qubits n → Fin 2} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {rounds : ℕ → Ω → AAUNK.Round n} (hrun : AAUNK.IsRun c U χ P rounds) :
    ∀ᵐ ω ∂P, ∀ l, rounds l ω ∉ badSet U χ := by
  refine ae_all_iff.2 fun l => ?_
  rw [ae_iff]
  simp only [not_not]
  rw [show {a | rounds l a ∈ badSet U χ} = rounds l ⁻¹' badSet U χ from rfl,
    ← Measure.map_apply (hrun.measurable l) MeasurableSet.of_discrete, hrun.law l]
  exact roundLaw_badSet U χ c l

end Null

/-! ## The claims on a run -/

/-- **Lemma 7 on a run**: almost surely the run stops and leaves `±|0^{m+t}⟩ ⊗ M|b⟩/‖M|b⟩‖`, and
the expected calls of `P_B`, `U` and `V` are at most `qsearchConst c · α/‖M|b⟩‖`, the same, and twice
that (item `AAUNK`'s Theorem 3 for `𝒜`). -/
theorem run_claims {c : ℝ} (hc1 : 1 < c) (hc2 : c < 2) {α : Fin K → ℝ} {T : Fin K → Op s}
    {Us : Fin K → Op (t + s)} {PB : Op s} {U : Op (m + (t + s))} {V : Op m}
    (hn : 0 < m + (t + s)) (hK : K ≤ 2 ^ m) (hα : ∀ i, 0 < α i)
    (hB : ∀ i, IsBlockOf (Us i) (T i)) (hPB : PB ∈ unitaryGroup (Qubits s) ℂ)
    (hU : U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ) (hV : V ∈ unitaryGroup (Qubits m) ℂ)
    (hVk : act V (ket 0) = prepState m α) (hUs : IsSelectOn U Us)
    (hMb : act (lcu α T) (act PB (ket 0)) ≠ 0)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {rounds : ℕ → Ω → AAUNK.Round (m + (t + s))}
    (hrun : AAUNK.IsRun c ((progA m t s).eval (oracles PB U V)) (flagsZero m t s) P rounds) :
    (∀ᵐ ω ∂P, ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ outputState rounds PB U V ω = some (σ •
      tensor (ket 0) (tensor (ket 0) (((‖act (lcu α T) (act PB (ket 0))‖ : ℂ))⁻¹ •
        act (lcu α T) (act PB (ket 0)))))) ∧
    ∫⁻ ω, totalUses rounds Box.PB ω ∂P ≤
      ENNReal.ofReal (AAUNK.qsearchConst c * (normOne α / ‖act (lcu α T) (act PB (ket 0))‖)) ∧
    ∫⁻ ω, totalUses rounds Box.U ω ∂P ≤
      ENNReal.ofReal (AAUNK.qsearchConst c * (normOne α / ‖act (lcu α T) (act PB (ket 0))‖)) ∧
    ∫⁻ ω, totalUses rounds Box.V ω ∂P ≤
      ENNReal.ofReal (2 * AAUNK.qsearchConst c * (normOne α / ‖act (lcu α T) (act PB (ket 0))‖)) := by
  set A := (progA m t s).eval (oracles PB U V)
  set χ := flagsZero m t s
  set Mb := act (lcu α T) (act PB (ket 0))
  have hA : A ∈ unitaryGroup (Qubits (m + (t + s))) ℂ := progA_mem hPB hU hV
  have hg : AA.goodProb χ (act A (ket 0)) = (‖Mb‖ / normOne α) ^ 2 :=
    goodProb_A hK hα hB hVk hUs
  have ha : 0 < normOne α := normOne_pos_of hα hMb
  have hMbn : 0 < ‖Mb‖ := norm_pos_iff.2 hMb
  have hgpos : 0 < AA.goodProb χ (act A (ket 0)) := by
    rw [hg]
    positivity
  obtain ⟨_, hT, _⟩ := (AAUNK.statement.{u}).2 c hc1 hc2 _ A χ hA Ω P rounds hrun
  obtain ⟨hsome, hcost⟩ := hT hgpos
  have hbound : ENNReal.ofReal (AAUNK.qsearchConst c / Real.sqrt (AA.goodProb χ (act A (ket 0)))) =
      ENNReal.ofReal (AAUNK.qsearchConst c * (normOne α / ‖Mb‖)) := by
    rw [hg, Real.sqrt_sq (by positivity), div_div_eq_mul_div, mul_div_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hsome, ae_not_badSet hrun] with ω hs hp
    have hex : ∃ l, ω ∈ AAUNK.stopEvent χ rounds l := by
      by_contra hno
      rw [AAUNK.output, dite_eq_right_of_eq_false (eq_false hno)] at hs
      exact absurd hs (by simp)
    obtain ⟨l, hl, hst⟩ := stopAttempt_eq rounds hex
    rw [outputState, hst]
    have hpl := hp l
    by_cases h1 : χ (rounds l ω).1 = 1
    · rw [ite_eq_left h1]
      have hpos : 0 < AA.goodProb χ (AAUNK.attemptState A χ 0) :=
        lt_of_le_of_ne (AA.goodProb_nonneg _ _) fun h0 => hpl (Or.inl ⟨h1, h0.symm⟩)
      obtain ⟨σ, hσ, he⟩ := exact_attempt hK hα hB hPB hU hV hVk hUs hMb 0 hpos
      exact ⟨σ, hσ, by rw [Option.map_some, run_attemptProg hn, he]⟩
    · rw [ite_eq_right h1]
      have h2 : χ (rounds l ω).2.2 = 1 := hl.resolve_left h1
      have hpos : 0 < AA.goodProb χ (AAUNK.attemptState A χ (rounds l ω).2.1) :=
        lt_of_le_of_ne (AA.goodProb_nonneg _ _) fun h0 => hpl (Or.inr ⟨h2, h0.symm⟩)
      obtain ⟨σ, hσ, he⟩ := exact_attempt hK hα hB hPB hU hV hVk hUs hMb _ hpos
      exact ⟨σ, hσ, by rw [Option.map_some, run_attemptProg hn, he]⟩
  · simp only [totalUses_PB]
    exact hcost.trans_eq hbound
  · simp only [totalUses_U]
    exact hcost.trans_eq hbound
  · simp only [totalUses_V]
    rw [lintegral_const_mul' 2 _ (by simp), mul_assoc, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
    gcongr
    exact hcost.trans_eq hbound

end

end QCertBench.LCUNONUNIT
