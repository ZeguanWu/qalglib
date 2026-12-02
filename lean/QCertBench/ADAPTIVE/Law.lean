import QCertBench.ADAPTIVE.Model
import QCertBench.MEDIAN.Main
import QCertBench.MEDIAN.Sanity
import QCertBench.CIRCUIT.Main
import QCertBench.AA.Iterate

/-!
# ADAPTIVE: the law of an adaptive algorithm (proof module)

* `sum_outcomeProb`: with unitary boxes the Born probabilities of a node sum to `1`.
* `Alg.outs`, `Alg.wt`: the possible results of a tree and their weights; `probOf_bind`,
  `probOf_eq_sum`, `sum_wt`: the law of `bind` and the total weight `1`.
* `probOf_repeat`: `t` runs in sequence have the product law.
* `lawMeasure`, `probOf_repeat_ret`: the product law as `Measure.pi` of the law of one run, so that
  item MEDIAN's results apply: `repeat_median_le` (the powering lemma) and `repeat_half_far_le`
  (the tail bound `exp(−2t(1/2 − γ)²)`).
* `probOf_le_of_bad`: a union bound for a continuation that behaves well off a bad set.
-/

namespace QCertBench.ADAPTIVE

open QCertBench.CIRCUIT QCertBench.Query MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

noncomputable section

variable {ι : Type} {size : ι → ℕ} {acc : ι → Access} {α β : Type}

/-! ## Unitary boxes -/

lemma interp_mem_unitaryGroup {U : ∀ i, Op (size i)}
    (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (k : ℕ) (g : QSym ι size acc k) :
    interp U k g ∈ unitaryGroup (Qubits k) ℂ := by
  rcases g with g | ⟨i, s⟩
  · exact (gates_unitary _ g).1
  · cases s with
    | fwd => exact hU i
    | inv _ =>
      show (U i)ᴴ ∈ unitaryGroup _ ℂ
      rw [← star_eq_conjTranspose]
      exact Unitary.star_mem (hU i)
    | ctrl _ => exact controlled_mem_unitaryGroup (hU i)
    | ctrlInv _ _ =>
      show controlled (U i)ᴴ ∈ unitaryGroup _ ℂ
      refine controlled_mem_unitaryGroup ?_
      rw [← star_eq_conjTranspose]
      exact Unitary.star_mem (hU i)

lemma norm_run {U : ∀ i, Op (size i)} (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ)
    {n : ℕ} (Pr : Program ι size acc n) : ‖Pr.run U (ket 0)‖ = 1 := by
  rw [AA.Program.run_eq]
  have hev : Pr.eval U ∈ unitaryGroup (Qubits n) ℂ :=
    Circuit.eval_mem_unitaryGroup _ (interp_mem_unitaryGroup hU) Pr
  rw [AA.norm_act_unitary hev, norm_ket]

lemma outcomeProb_nonneg (U : ∀ i, Op (size i)) {n k : ℕ} (Pr : Program ι size acc n)
    (w : Fin k ↪ Fin n) (x : Qubits k) : 0 ≤ outcomeProb U Pr w x :=
  sq_nonneg _

lemma sum_outcomeProb {U : ∀ i, Op (size i)} (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ)
    {n k : ℕ} (Pr : Program ι size acc n) (w : Fin k ↪ Fin n) :
    ∑ x, outcomeProb U Pr w x = 1 :=
  (born_rule (State n) (Qubits k) (measProj w) (Pr.run U (ket 0)) (isProjMeas_measProj w)
    (norm_run hU Pr)).2.1

/-! ## Results and weights -/

namespace Alg

open Classical in
/-- The possible results of a tree. -/
def outs : Alg ι size acc α → Finset α
  | ret a => {a}
  | run _ _ _ _ next => Finset.univ.biUnion fun x => outs (next x)

open Classical in
/-- The probability of the result `b`. -/
def wt (U : ∀ i, Op (size i)) : Alg ι size acc α → α → ℝ
  | ret a, b => if b = a then 1 else 0
  | run _ _ Pr w next, b => ∑ x, outcomeProb U Pr w x * wt U (next x) b

variable (U : ∀ i, Op (size i))

lemma wt_eq_zero (A : Alg ι size acc α) {b : α} (hb : b ∉ A.outs) : A.wt U b = 0 := by
  classical
  induction A with
  | ret a =>
    simp only [outs, Finset.mem_singleton] at hb
    simp [wt, hb]
  | run n k Pr w next ih =>
    simp only [wt]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ih x fun h => hb (Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, h⟩), mul_zero]

lemma wt_nonneg (A : Alg ι size acc α) (b : α) : 0 ≤ A.wt U b := by
  induction A with
  | ret a =>
    classical
    simp only [wt]
    split_ifs <;> norm_num
  | run n k Pr w next ih =>
    exact Finset.sum_nonneg fun x _ => mul_nonneg (outcomeProb_nonneg U Pr w x) (ih x)

/-- Sums over the results of a subtree extend to the results of the tree. -/
lemma sum_outs_run {n k : ℕ} (Pr : Program ι size acc n) (w : Fin k ↪ Fin n)
    (next : Qubits k → Alg ι size acc α) (x : Qubits k) (h : α → ℝ) :
    ∑ b ∈ (next x).outs, (next x).wt U b * h b =
      ∑ b ∈ (run n k Pr w next).outs, (next x).wt U b * h b := by
  classical
  refine Finset.sum_subset (fun b hb => Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, hb⟩)
    fun b _ hb => ?_
  rw [wt_eq_zero U _ hb, zero_mul]

/-- **The law of `bind`.** -/
lemma probOf_bind (E : β → Prop) (A : Alg ι size acc α) (f : α → Alg ι size acc β) :
    (A.bind f).probOf U E = ∑ b ∈ A.outs, A.wt U b * (f b).probOf U E := by
  classical
  induction A with
  | ret a =>
    simp [bind, outs, wt]
  | run n k Pr w next ih =>
    simp only [bind, probOf, ih]
    rw [Finset.sum_congr rfl fun x _ => by
      rw [sum_outs_run U Pr w next x (fun b => (f b).probOf U E)]]
    simp only [wt, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
    ring

lemma bind_ret (A : Alg ι size acc α) : A.bind ret = A := by
  induction A with
  | ret a => rfl
  | run n k Pr w next ih =>
    simp only [bind]
    congr 1
    funext x
    exact ih x

open Classical in
lemma probOf_eq_sum (E : α → Prop) (A : Alg ι size acc α) :
    A.probOf U E = ∑ b ∈ A.outs, A.wt U b * (if E b then 1 else 0) := by
  conv_lhs => rw [← bind_ret A]
  rw [probOf_bind]
  rfl

variable {U}

lemma sum_wt (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (A : Alg ι size acc α) :
    ∑ b ∈ A.outs, A.wt U b = 1 := by
  classical
  induction A with
  | ret a => simp [outs, wt]
  | run n k Pr w next ih =>
    have h := fun x => sum_outs_run U Pr w next x (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    simp only [wt]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, ← h x, ih x, mul_one]]
    exact sum_outcomeProb hU Pr w

lemma probOf_nonneg (E : α → Prop) (A : Alg ι size acc α) : 0 ≤ A.probOf U E := by
  classical
  rw [probOf_eq_sum]
  exact Finset.sum_nonneg fun b _ => mul_nonneg (wt_nonneg U A b) (by split_ifs <;> norm_num)

lemma probOf_le_one (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (E : α → Prop)
    (A : Alg ι size acc α) : A.probOf U E ≤ 1 := by
  classical
  rw [probOf_eq_sum]
  calc ∑ b ∈ A.outs, A.wt U b * (if E b then 1 else 0) ≤ ∑ b ∈ A.outs, A.wt U b :=
        Finset.sum_le_sum fun b _ => by
          have := wt_nonneg U A b
          split_ifs <;> simp [this]
    _ = 1 := sum_wt hU A

/-- `P(E) + P(not E) = 1`. -/
lemma probOf_add_not (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (E : α → Prop)
    (A : Alg ι size acc α) : A.probOf U E + A.probOf U (fun b => ¬ E b) = 1 := by
  classical
  rw [probOf_eq_sum, probOf_eq_sum, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (sum_wt hU A)
  by_cases h : E b <;> simp [h]

lemma probOf_mono (E F : α → Prop) (hEF : ∀ b, E b → F b) (A : Alg ι size acc α) :
    A.probOf U E ≤ A.probOf U F := by
  classical
  rw [probOf_eq_sum, probOf_eq_sum]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg U A b)
  by_cases h : E b
  · simp [h, hEF b h]
  · simp only [h, ite_false]
    split_ifs <;> norm_num

/-! ## Repetition: the product law -/

variable (U)

lemma probOf_repeat (E : β → Prop) (A : Alg ι size acc α) :
    ∀ (t : ℕ) (f : (Fin t → α) → Alg ι size acc β),
      (A.repeat t f).probOf U E =
        ∑ ω : Fin t → A.outs, (∏ i, A.wt U (ω i)) * (f fun i => (ω i : α)).probOf U E
  | 0, f => by
    rw [Fintype.sum_unique]
    simp only [«repeat», Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    congr 2
    funext i
    exact Fin.elim0 i
  | t + 1, f => by
    rw [«repeat», probOf_bind, ← Finset.sum_coe_sort A.outs]
    rw [← (Fin.consEquiv fun _ : Fin (t + 1) => A.outs).sum_comp, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun b => ?_
    rw [probOf_repeat E A t, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun ω => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hf : (fun i : Fin (t + 1) => ((Fin.cons b ω : Fin (t + 1) → A.outs) i : α)) =
        Fin.cons (b : α) fun i => (ω i : α) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp only [Fin.cons_succ]
    rw [hf]
    ring

/-! ## The product law as a measure -/

/-- The law of the result of `A` on its possible results. -/
def lawMeasure (A : Alg ι size acc ℝ) : Measure A.outs :=
  ∑ s : A.outs, ENNReal.ofReal (A.wt U s) • Measure.dirac s

lemma lawMeasure_singleton (A : Alg ι size acc ℝ) (s : A.outs) :
    lawMeasure U A {s} = ENNReal.ofReal (A.wt U s) := by
  classical
  rw [lawMeasure, Measure.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single s]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton s), smul_eq_mul, mul_one]
  · intro s' _ hs'
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton s),
      Set.indicator_of_notMem (by simpa using hs'), smul_eq_mul, mul_zero]
  · simp

variable {U}

lemma lawMeasure_univ (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ)
    (A : Alg ι size acc ℝ) : lawMeasure U A Set.univ = 1 := by
  classical
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp only [lawMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun s : A.outs => A.wt U s)
    (fun s _ => wt_nonneg U A s), Finset.sum_coe_sort A.outs (fun b => A.wt U b), sum_wt hU A,
    ENNReal.ofReal_one]

lemma lawMeasure_isProb (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ)
    (A : Alg ι size acc ℝ) : IsProbabilityMeasure (lawMeasure U A) :=
  ⟨lawMeasure_univ hU A⟩

/-- The measure of any set of tuples under `t` independent copies of the law. -/
lemma pi_real_eq (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (A : Alg ι size acc ℝ)
    (t : ℕ) (T : Set (Fin t → A.outs)) :
    (Measure.pi fun _ : Fin t => lawMeasure U A).real T =
      ∑ ω : Fin t → A.outs, (∏ i, A.wt U (ω i)) * (open Classical in if ω ∈ T then 1 else 0) := by
  classical
  have := lawMeasure_isProb hU A
  have hT : (↑(Finset.univ.filter (· ∈ T)) : Set (Fin t → A.outs)) = T := by
    ext ω
    simp
  have h1 : ∀ ω : Fin t → A.outs,
      ∏ i, ENNReal.ofReal (A.wt U (ω i)) = ENNReal.ofReal (∏ i, A.wt U (ω i)) :=
    fun ω => (ENNReal.ofReal_prod_of_nonneg fun i _ => wt_nonneg U A _).symm
  rw [measureReal_def, ← hT, ← sum_measure_singleton]
  simp only [Measure.pi_singleton, lawMeasure_singleton, h1]
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun ω : Fin t → A.outs => ∏ i, A.wt U (ω i))
      (fun ω _ => Finset.prod_nonneg fun i _ => wt_nonneg U A _),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun ω _ => Finset.prod_nonneg fun i _ =>
      wt_nonneg U A _), Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun ω => ?_
  split_ifs with h h' <;> simp_all

variable (U)

/-- **Repetition with a final value has the product law.** -/
lemma probOf_repeat_ret (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (E : β → Prop)
    (A : Alg ι size acc ℝ) (t : ℕ) (g : (Fin t → ℝ) → β) :
    (A.repeat t fun xs => ret (g xs)).probOf U E =
      (Measure.pi fun _ : Fin t => lawMeasure U A).real {ω | E (g fun i => (ω i : ℝ))} := by
  classical
  rw [probOf_repeat, pi_real_eq hU]
  rfl

variable {U}

/-- One coordinate of the product law is the law of one run. -/
lemma pi_coord_real (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (A : Alg ι size acc ℝ)
    {t : ℕ} (i : Fin t) (S : Set ℝ) :
    (Measure.pi fun _ : Fin t => lawMeasure U A).real {ω | (ω i : ℝ) ∈ S} =
      A.probOf U (· ∈ S) := by
  classical
  have := lawMeasure_isProb hU A
  have hmp := measurePreserving_eval (fun _ : Fin t => lawMeasure U A) i
  have hS : MeasurableSet {s : A.outs | (s : ℝ) ∈ S} := (Set.toFinite _).measurableSet
  have h1 : {ω : Fin t → A.outs | (ω i : ℝ) ∈ S} =
      Function.eval i ⁻¹' {s : A.outs | (s : ℝ) ∈ S} := rfl
  have hS' : (↑(Finset.univ.filter fun s : A.outs => (s : ℝ) ∈ S) : Set A.outs) =
      {s : A.outs | (s : ℝ) ∈ S} := by
    ext s
    simp
  rw [h1, measureReal_def, hmp.measure_preimage hS.nullMeasurableSet, ← hS',
    ← sum_measure_singleton]
  simp only [lawMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun s : A.outs => A.wt U s)
      (fun s _ => wt_nonneg U A s),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun (s : A.outs) _ => wt_nonneg U A s), probOf_eq_sum,
    ← Finset.sum_coe_sort A.outs, Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun s => ?_
  split_ifs <;> simp

/-- `t` independent copies of the result, for item MEDIAN. -/
lemma pi_indep (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (A : Alg ι size acc ℝ)
    (t : ℕ) :
    iIndepFun (fun (i : Fin t) (ω : Fin t → A.outs) => (ω i : ℝ))
      (Measure.pi fun _ : Fin t => lawMeasure U A) := by
  have := lawMeasure_isProb hU A
  exact iIndepFun_pi (X := fun _ (s : A.outs) => (s : ℝ)) fun _ =>
    measurable_subtype_coe.aemeasurable

/-! ## The median and the majority -/

lemma exists_isMedian' {t : ℕ} (xs : Fin t → ℝ) : ∃ m, MEDIAN.IsMedian xs m := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h
    exact ⟨0, by simp [MEDIAN.IsMedian]⟩
  · exact MEDIAN.exists_isMedian h xs

/-- **Item MEDIAN's tail bound for `t` runs of `A`**: if one run fails (`ε < |x − μ|`) with
probability at most `γ ≤ 1/2`, at least half of `t > 0` runs fail with probability at most
`exp(−2t(1/2 − γ)²)`. -/
lemma repeat_half_far_le (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ)
    (A : Alg ι size acc ℝ) {t : ℕ} (ht : 0 < t) {μ ε γ : ℝ} (hγ : γ ≤ 1 / 2)
    (hA : A.probOf U (fun x => ε < |x - μ|) ≤ γ) :
    (Measure.pi fun _ : Fin t => lawMeasure U A).real
        {ω | t ≤ 2 * (Finset.univ.filter fun i => ε < |(ω i : ℝ) - μ|).card} ≤
      Real.exp (-2 * t * (1 / 2 - γ) ^ 2) := by
  have := lawMeasure_isProb hU A
  refine MEDIAN.prob_half_far_le _ ht (fun (i : Fin t) (ω : Fin t → A.outs) => (ω i : ℝ)) μ ε γ
    hγ (fun i => measurable_subtype_coe.comp (measurable_pi_apply i)) (pi_indep hU A t)
    fun i => ?_
  have h := pi_coord_real hU A i {x | ε < |x - μ|}
  simp only [Set.mem_ofPred_eq] at h
  rw [h]
  exact hA

/-! ## Costs -/

lemma maxQueries_bind_le (A : Alg ι size acc α) (f : α → Alg ι size acc β) (B : ℕ)
    (hB : ∀ a, (f a).maxQueries ≤ B) : (A.bind f).maxQueries ≤ A.maxQueries + B := by
  induction A with
  | ret a => simpa [bind, maxQueries] using hB a
  | run n k Pr w next ih =>
    simp only [bind, maxQueries]
    have h1 : (Finset.univ.sup fun x => ((next x).bind f).maxQueries) ≤
        (Finset.univ.sup fun x => (next x).maxQueries) + B :=
      Finset.sup_le fun x _ => le_trans (ih x)
        (Nat.add_le_add_right (Finset.le_sup (f := fun x => (next x).maxQueries)
          (Finset.mem_univ x)) B)
    omega

lemma maxQueries_repeat_le (A : Alg ι size acc α) :
    ∀ (t : ℕ) (f : (Fin t → α) → Alg ι size acc β) (B : ℕ),
      (∀ xs, (f xs).maxQueries ≤ B) → (A.repeat t f).maxQueries ≤ t * A.maxQueries + B
  | 0, f, B, hB => by simpa [«repeat»] using hB Fin.elim0
  | t + 1, f, B, hB => by
    rw [«repeat»]
    refine le_trans (maxQueries_bind_le A _ (t * A.maxQueries + B) fun a =>
      maxQueries_repeat_le A t _ B fun as => hB _) ?_
    rw [Nat.succ_mul]
    omega

/-! ## Repetition: union bound and the powering lemma -/

lemma pi_real_univ (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (A : Alg ι size acc ℝ)
    (t : ℕ) : ∑ ω : Fin t → A.outs, ∏ i, A.wt U (ω i) = 1 := by
  have := lawMeasure_isProb hU A
  have h := pi_real_eq hU A t Set.univ
  simp only [Set.mem_univ, ite_true, mul_one] at h
  rw [← h, measureReal_def, measure_univ, ENNReal.toReal_one]

/-- **A union bound for repeated runs**: off a bad set of results the continuation fails with
probability at most `M`. -/
lemma repeat_le_of_bad (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ)
    (A : Alg ι size acc ℝ) (t : ℕ) (f : (Fin t → ℝ) → Alg ι size acc β) (E : β → Prop)
    (bad : (Fin t → ℝ) → Prop) (M : ℝ) (hM : 0 ≤ M)
    (hgood : ∀ xs, ¬ bad xs → (f xs).probOf U E ≤ M) :
    (A.repeat t f).probOf U E ≤
      (Measure.pi fun _ : Fin t => lawMeasure U A).real {ω | bad fun i => (ω i : ℝ)} + M := by
  classical
  rw [probOf_repeat, pi_real_eq hU]
  have hw : ∀ ω : Fin t → A.outs, 0 ≤ ∏ i, A.wt U (ω i) :=
    fun ω => Finset.prod_nonneg fun i _ => wt_nonneg U A _
  calc ∑ ω : Fin t → A.outs, (∏ i, A.wt U (ω i)) * (f fun i => (ω i : ℝ)).probOf U E
      ≤ ∑ ω : Fin t → A.outs, (∏ i, A.wt U (ω i)) *
          ((if ω ∈ {ω : Fin t → A.outs | bad fun i => (ω i : ℝ)} then 1 else 0) + M) := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
        split_ifs with h
        · linarith [probOf_le_one hU E (f fun i => (ω i : ℝ))]
        · simpa using hgood _ h
    _ = ∑ ω : Fin t → A.outs, (∏ i, A.wt U (ω i)) *
          (if ω ∈ {ω : Fin t → A.outs | bad fun i => (ω i : ℝ)} then 1 else 0) +
        M * ∑ ω : Fin t → A.outs, ∏ i, A.wt U (ω i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        ring
    _ = _ := by rw [pi_real_univ hU A t, mul_one]

/-- **Item MEDIAN's powering lemma on repeated runs**: if one run fails with probability at most
`γ < 1/2`, the median of `t ≥ C log(1/δ)` runs fails with probability at most `δ`. -/
lemma repeat_median_le {γ : ℝ} (hγ : γ < 1 / 2) :
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ t : ℕ, C * Real.log (1 / δ) ≤ t →
      ∀ (A : Alg ι size acc ℝ) (μ ε : ℝ), (∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) →
        A.probOf U (fun x => ε < |x - μ|) ≤ γ →
        (Measure.pi fun _ : Fin t => lawMeasure U A).real
          {ω | ∃ m, MEDIAN.IsMedian (fun i => (ω i : ℝ)) m ∧ ε < |m - μ|} ≤ δ := by
  obtain ⟨C, hC⟩ := MEDIAN.statement.{0} γ hγ
  refine ⟨C, fun δ hδ t ht A μ ε hU hA => ?_⟩
  have := lawMeasure_isProb hU A
  refine hC δ hδ t ht (Fin t → A.outs) (Measure.pi fun _ : Fin t => lawMeasure U A)
    (fun i ω => (ω i : ℝ)) μ ε (fun i => measurable_subtype_coe.comp (measurable_pi_apply i))
    (pi_indep hU A t) fun i => ?_
  have h := pi_coord_real hU A i {x | ε < |x - μ|}
  simp only [Set.mem_ofPred_eq] at h
  rw [h]
  exact hA

end Alg

end

end QCertBench.ADAPTIVE
