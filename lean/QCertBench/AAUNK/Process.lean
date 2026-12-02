import QCertBench.AAUNK.Basic
import QCertBench.CIRCUIT.Runs

/-!
# AAUNK: the run as a process

* `mem_reach_iff`: round `l` is executed exactly when no earlier round stopped the run.
* `measure_reach`: this has probability `∏_{i<l} failProb`, by the independence of the rounds.
* `le_lintegral_cost`: each round's contribution is at most the mean cost.
* `lintegral_cost_le`: the mean cost is at most `∑_l (∏_{i<l} failProb) (M_l + 3)`, since round `l`
  is independent of the earlier rounds.
* `output_good`, `cost_top`, `output_none`: what `output` and `cost` do, from their definitions.
-/

namespace QCertBench.AAUNK

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

noncomputable section

variable {n : ℕ} {c : ℝ} {U : Op n} {χ : Qubits n → Fin 2} {Ω : Type u}
  {rounds : ℕ → Ω → Round n}

/-! ## What a run does, from the definitions -/

/-- The event "round `l` is executed": no earlier round stopped the run. -/
def reach (χ : Qubits n → Fin 2) (rounds : ℕ → Ω → Round n) (l : ℕ) : Set Ω :=
  ⋂ i ∈ Finset.range l, rounds i ⁻¹' failSet χ

lemma mem_reach_iff (ω : Ω) (l : ℕ) :
    ω ∈ reach χ rounds l ↔ (l : ℕ∞) < haltRound χ rounds ω := by
  rw [haltRound, lt_runsUntil_iff]
  simp [reach, stopEvent, failSet, not_or]

lemma cost_eq (ω : Ω) :
    cost χ rounds ω = ∑' l : ℕ, (reach χ rounds l).indicator (fun _ => (1 : ℝ≥0∞)) ω *
      (roundCost χ (rounds l ω) : ℝ≥0∞) := by
  rw [cost]
  refine tsum_congr fun l => ?_
  by_cases h : ω ∈ reach χ rounds l
  · rw [ite_eq_left ((mem_reach_iff ω l).1 h), Set.indicator_of_mem h, one_mul]
  · rw [ite_eq_right (fun h' => h ((mem_reach_iff ω l).2 h')), Set.indicator_of_notMem h, zero_mul]

/-- Every output is good. -/
theorem output_good (ω : Ω) (z : Qubits n) (h : output χ rounds ω = some z) : χ z = 1 := by
  classical
  unfold output at h
  split_ifs at h with h1
  dsimp only at h
  split_ifs at h with h2
  · exact Option.some.inj h ▸ h2
  · rcases Nat.find_spec h1 with h3 | h3
    · exact absurd h3 h2
    · exact Option.some.inj h ▸ h3

lemma output_isSome (ω : Ω) (h : ∃ l, ω ∈ stopEvent χ rounds l) :
    (output χ rounds ω).isSome := by
  unfold output
  rw [dite_eq_left h]
  dsimp only
  split_ifs <;> rfl

lemma output_none (ω : Ω) (h : ¬ ∃ l, ω ∈ stopEvent χ rounds l) : output χ rounds ω = none := by
  unfold output
  rw [dite_eq_right h]

/-- A run that never stops has infinite cost: every round costs at least one application. -/
theorem cost_top (ω : Ω) (h : ¬ ∃ l, ω ∈ stopEvent χ rounds l) : cost χ rounds ω = ⊤ := by
  refine top_unique ?_
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (one_ne_zero (α := ℝ≥0∞)) (α := ℕ), cost]
  refine ENNReal.tsum_le_tsum fun l => ?_
  have hlt : (l : ℕ∞) < haltRound χ rounds ω := by
    rw [haltRound, lt_runsUntil_iff]
    exact fun i _ hi => h ⟨i, hi⟩
  rw [ite_eq_left hlt]
  have h1 : 1 ≤ roundCost χ (rounds l ω) := by
    rw [roundCost, applications_aaProgram]
    omega
  exact_mod_cast h1

variable [MeasurableSpace Ω] {P : Measure Ω}

lemma measurableSet_reach (hrun : IsRun c U χ P rounds) (l : ℕ) :
    MeasurableSet (reach χ rounds l) :=
  Finset.measurableSet_biInter _ fun i _ => hrun.measurable i MeasurableSet.of_discrete

lemma measurable_roundCost (hrun : IsRun c U χ P rounds) (l : ℕ) :
    Measurable fun ω => (roundCost χ (rounds l ω) : ℝ≥0∞) :=
  (Measurable.of_discrete (f := fun r : Round n => (roundCost χ r : ℝ≥0∞))).comp (hrun.measurable l)

lemma measurable_term (hrun : IsRun c U χ P rounds) (l : ℕ) :
    Measurable fun ω => (reach χ rounds l).indicator (fun _ => (1 : ℝ≥0∞)) ω *
      (roundCost χ (rounds l ω) : ℝ≥0∞) :=
  (measurable_const.indicator (measurableSet_reach hrun l)).mul (measurable_roundCost hrun l)

/-- The cost of a run is a random variable. -/
theorem measurable_cost (hrun : IsRun c U χ P rounds) : Measurable (cost χ rounds) := by
  have : cost χ rounds = fun ω => ∑' l : ℕ, (reach χ rounds l).indicator (fun _ => (1 : ℝ≥0∞)) ω *
      (roundCost χ (rounds l ω) : ℝ≥0∞) := funext cost_eq
  rw [this]
  exact Measurable.tsum fun l => measurable_term hrun l

/-! ## Probabilities and means -/

/-- A round fails with probability `failProb`, whichever run it is in. -/
lemma measure_fail (hrun : IsRun c U χ P rounds) (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hc : 1 < c) (l : ℕ) :
    P (rounds l ⁻¹' failSet χ) = ENNReal.ofReal (failProb U χ (rangeSize c l)) := by
  rw [← Measure.map_apply (hrun.measurable l) MeasurableSet.of_discrete, hrun.law,
    roundLaw_fail hU χ hc]

/-- Round `l` is executed with probability `∏_{i<l} failProb`. -/
theorem measure_reach (hrun : IsRun c U χ P rounds) (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hc : 1 < c) (l : ℕ) :
    P (reach χ rounds l) =
      ∏ i ∈ Finset.range l, ENNReal.ofReal (failProb U χ (rangeSize c i)) := by
  rw [reach, hrun.indep.measure_inter_preimage_eq_mul (Finset.range l)
    (sets := fun _ => failSet χ) fun _ _ => MeasurableSet.of_discrete]
  exact Finset.prod_congr rfl fun i _ => measure_fail hrun hU hc i

/-- Round `l` is independent of the earlier rounds, so its contribution to the mean cost is the
probability of reaching it times its mean cost. -/
theorem lintegral_term_eq (hrun : IsRun c U χ P rounds) (l : ℕ) :
    ∫⁻ ω, (reach χ rounds l).indicator (fun _ => (1 : ℝ≥0∞)) ω *
        (roundCost χ (rounds l ω) : ℝ≥0∞) ∂P =
      P (reach χ rounds l) * ∫⁻ r, (roundCost χ r : ℝ≥0∞) ∂roundLaw U χ c l := by
  classical
  have hdisj : Disjoint (Finset.range l) ({l} : Finset ℕ) := by simp
  have hXY := hrun.indep.indepFun_finset (Finset.range l) {l} hdisj hrun.measurable
  let G : ((i : ↥(Finset.range l)) → Round n) → ℝ≥0∞ :=
    fun x => if ∀ i, x i ∈ failSet χ then 1 else 0
  let H : ((i : ↥({l} : Finset ℕ)) → Round n) → ℝ≥0∞ :=
    fun y => (roundCost χ (y ⟨l, Finset.mem_singleton_self l⟩) : ℝ≥0∞)
  have hG : Measurable G := Measurable.of_discrete
  have hH : Measurable H := Measurable.of_discrete
  have hX : Measurable fun ω (i : ↥(Finset.range l)) => rounds i ω :=
    measurable_pi_iff.2 fun i => hrun.measurable i
  have hY : Measurable fun ω (i : ↥({l} : Finset ℕ)) => rounds i ω :=
    measurable_pi_iff.2 fun i => hrun.measurable i
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hG.comp hX) (hH.comp hY)
    (hXY.comp hG hH)
  have e1 : ∀ ω, (G ∘ fun ω (i : ↥(Finset.range l)) => rounds i ω) ω =
      (reach χ rounds l).indicator (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
    by_cases h : ω ∈ reach χ rounds l
    · rw [Set.indicator_of_mem h]
      refine ite_eq_left fun i => ?_
      exact Set.mem_iInter₂.1 h i i.2
    · rw [Set.indicator_of_notMem h]
      refine ite_eq_right fun hi => h ?_
      exact Set.mem_iInter₂.2 fun i hi' => hi ⟨i, hi'⟩
  have e2 : ∀ ω, (H ∘ fun ω (i : ↥({l} : Finset ℕ)) => rounds i ω) ω =
      (roundCost χ (rounds l ω) : ℝ≥0∞) := fun _ => rfl
  have e3 : ∫⁻ ω, (reach χ rounds l).indicator (fun _ => (1 : ℝ≥0∞)) ω *
        (roundCost χ (rounds l ω) : ℝ≥0∞) ∂P =
      ∫⁻ ω, ((G ∘ fun ω (i : ↥(Finset.range l)) => rounds i ω) *
        (H ∘ fun ω (i : ↥({l} : Finset ℕ)) => rounds i ω)) ω ∂P :=
    lintegral_congr fun ω => by rw [Pi.mul_apply, e1, e2]
  rw [e3, hprod]
  simp_rw [e1, e2]
  have e4 : ∫⁻ ω, (reach χ rounds l).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P =
      P (reach χ rounds l) :=
    lintegral_indicator_one (measurableSet_reach hrun l)
  have e5 : ∫⁻ ω, (roundCost χ (rounds l ω) : ℝ≥0∞) ∂P =
      ∫⁻ r, (roundCost χ r : ℝ≥0∞) ∂roundLaw U χ c l := by
    have hm : Measurable fun r : Round n => (roundCost χ r : ℝ≥0∞) := Measurable.of_discrete
    rw [← hrun.law l, lintegral_map hm (hrun.measurable l)]
  rw [e4, e5]

/-- The contribution of round `l` to the mean cost is at most `(∏_{i<l} failProb)(M_l + 3)`. -/
theorem lintegral_term (hrun : IsRun c U χ P rounds) (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hc : 1 < c) (l : ℕ) :
    ∫⁻ ω, (reach χ rounds l).indicator (fun _ => (1 : ℝ≥0∞)) ω *
        (roundCost χ (rounds l ω) : ℝ≥0∞) ∂P ≤
      (∏ i ∈ Finset.range l, ENNReal.ofReal (failProb U χ (rangeSize c i))) *
        ((rangeSize c l : ℝ≥0∞) + 3) := by
  rw [lintegral_term_eq hrun, measure_reach hrun hU hc]
  exact mul_le_mul_right (lintegral_roundCost_le hU χ hc l) _

/-- The contribution of any one round is at most the mean cost. -/
theorem le_lintegral_cost (hrun : IsRun c U χ P rounds) (l : ℕ) :
    P (reach χ rounds l) * ∫⁻ r, (roundCost χ r : ℝ≥0∞) ∂roundLaw U χ c l ≤
      ∫⁻ ω, cost χ rounds ω ∂P := by
  simp_rw [cost_eq]
  rw [lintegral_tsum fun l => (measurable_term hrun l).aemeasurable, ← lintegral_term_eq hrun]
  exact ENNReal.le_tsum (f := fun i => ∫⁻ a, (reach χ rounds i).indicator (fun _ => (1 : ℝ≥0∞)) a *
    (roundCost χ (rounds i a) : ℝ≥0∞) ∂P) l

/-- The mean cost of a run, as a sum over rounds. -/
theorem lintegral_cost_le (hrun : IsRun c U χ P rounds) (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hc : 1 < c) :
    ∫⁻ ω, cost χ rounds ω ∂P ≤
      ∑' l : ℕ, (∏ i ∈ Finset.range l, ENNReal.ofReal (failProb U χ (rangeSize c i))) *
        ((rangeSize c l : ℝ≥0∞) + 3) := by
  simp_rw [cost_eq]
  rw [lintegral_tsum fun l => (measurable_term hrun l).aemeasurable]
  exact ENNReal.tsum_le_tsum fun l => lintegral_term hrun hU hc l

end

end QCertBench.AAUNK
