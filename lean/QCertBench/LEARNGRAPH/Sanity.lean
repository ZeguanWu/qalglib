import QCertBench.LEARNGRAPH.Statement

/-!
# LEARNGRAPH: sanity checks

The hypotheses of the claims in `QCertBench.LEARNGRAPH.Statement` can hold together, and the
definitions give the source's own example.

* `orGraph n`: `Bel12` §3.2's learning graph for OR on `n` bits ("It has vertices `∅` and
  `{1}, …, {n}`. Vertex `∅` is connected by an arc of weight 1 to each of `{i}`'s"). It is correct
  and has a flow for every 1-input (`orGraph_correct`, `orGraph_hasFlows`), for every `n`; its
  negative complexity is `n` (`orGraph_negComplexity`).
* **OR on 2 bits**: positive complexity `1` and complexity `√2` (`or2_posComplexity`,
  `or2_complexity`), as in §3.2 ("Hence, the complexity of the learning graph is `√n`"). The input
  `10` forces the flow (`or2_flow_10`); the input `11` has the cheaper flow `(1/2, 1/2)`
  (`or2_flow_11`), which shows that the minimum over flows matters.
* `boolean_hyps`: the hypotheses of `Theorem3Boolean` hold, with both a 0-input and a 1-input in `D`.
* `expand_hyps`: for every `m ≥ 2` the hypotheses of `Theorem3Expand` and `Theorem3Encoded` hold, with
  a 0-input and a 1-input in `D`.
* `correct_without_flow` (`ITEM.md`, R3): a correct learning graph (one vertex, so connected) whose
  1-input has no flow, so its complexity, a minimum over an empty set, is not defined. This is why
  the claims assume `HasFlows`.
-/

namespace QCertBench.LEARNGRAPH.Sanity

open Finset QCertBench.LEARNGRAPH QCertBench.LEARNGRAPH.LearningGraph

/-! ## OR on `n` bits (`Bel12` §3.2) -/

/-- The OR function on `n` bits. -/
def orFun (n : ℕ) (x : Fin n → Fin 2) : Fin 2 :=
  if ∃ i, x i = 1 then 1 else 0

/-- `Bel12` §3.2: arcs `∅ → {i}` of weight 1. -/
def orGraph (n : ℕ) : LearningGraph n where
  arcs := univ.image fun i => ((∅ : Finset (Fin n)), i)
  weight := fun _ => 1
  loads_new := by
    intro e he
    simp only [mem_image, mem_univ, true_and] at he
    obtain ⟨i, rfl⟩ := he
    simp
  weight_pos := fun _ _ => one_pos

lemma orGraph_sum (n : ℕ) (g : Finset (Fin n) × Fin n → ℝ) :
    ∑ e ∈ (orGraph n).arcs, g e = ∑ i, g (∅, i) := by
  show ∑ e ∈ univ.image _, g e = _
  rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]

lemma orGraph_inflow (n : ℕ) (p : Finset (Fin n) × Fin n → ℝ) (S : Finset (Fin n)) :
    (orGraph n).inflow p S = ∑ i, if ({i} : Finset (Fin n)) = S then p (∅, i) else 0 := by
  unfold inflow
  rw [Finset.sum_filter, orGraph_sum]
  simp [head]

lemma orGraph_outflow (n : ℕ) (p : Finset (Fin n) × Fin n → ℝ) (S : Finset (Fin n)) :
    (orGraph n).outflow p S = if (∅ : Finset (Fin n)) = S then ∑ i, p (∅, i) else 0 := by
  unfold outflow
  rw [Finset.sum_filter, orGraph_sum]
  by_cases h : (∅ : Finset (Fin n)) = S <;> simp [h]

lemma orGraph_flowCost (n : ℕ) (p : Finset (Fin n) × Fin n → ℝ) :
    (orGraph n).flowCost p = ∑ i, p (∅, i) ^ 2 := by
  unfold flowCost
  rw [orGraph_sum]
  simp [orGraph]

/-- The negative complexity of `orGraph n` is `n`. -/
theorem orGraph_negComplexity (n : ℕ) : (orGraph n).negComplexity = n := by
  unfold negComplexity
  rw [orGraph_sum]
  simp [orGraph]

/-- A vertex is accepting for OR exactly when it loads a 1. -/
lemma accepting_or {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Fin 2) :
    Accepting (orFun n) univ S x ↔ ∃ i ∈ S, x i = 1 := by
  constructor
  · rintro ⟨T, hTS, σ, hag, hcert⟩
    by_contra hno
    let y : Fin n → Fin 2 := fun i => if i ∈ T then σ i else 0
    have hy : Agrees T σ y := fun i hi => by simp [y, hi]
    have h1 := hcert y (mem_univ _) hy
    by_cases h : ∃ i, y i = 1
    · obtain ⟨i, hi⟩ := h
      by_cases hiT : i ∈ T
      · have hxi : x i = 1 := by
          rw [← hag i hiT]
          simpa [y, hiT] using hi
        exact hno ⟨i, hTS hiT, hxi⟩
      · simp [y, hiT] at hi
    · simp [orFun, h] at h1
  · rintro ⟨i, hiS, hxi⟩
    refine ⟨{i}, by simpa using hiS, x, fun j _ => rfl, ?_⟩
    intro y _ hy
    have hyi : y i = 1 := by
      rw [← hy i (mem_singleton_self i)]
      exact hxi
    simp only [orFun]
    simp [show ∃ i, y i = 1 from ⟨i, hyi⟩]

/-- `Bel12` §3.2's flow: 1 on the arc to `{i}` with `x_i = 1`, 0 elsewhere. -/
def orFlow {n : ℕ} (i : Fin n) : Finset (Fin n) × Fin n → ℝ :=
  fun e => if e = (∅, i) then 1 else 0

lemma orFlow_isFlow {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) (hi : x i = 1) :
    (orGraph n).IsFlow (orFun n) univ x (orFlow i) := by
  refine ⟨?_, ?_⟩
  · rw [orGraph_outflow]
    simp [orFlow]
  · intro S hS hacc
    rw [orGraph_inflow, orGraph_outflow]
    simp only [show ¬ (∅ : Finset (Fin n)) = S from fun h => hS h.symm, ite_false]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : ({j} : Finset (Fin n)) = S
    · have hji : j ≠ i := by
        rintro rfl
        exact hacc ((accepting_or _ _).2 ⟨j, hj ▸ mem_singleton_self j, hi⟩)
      simp [hj, orFlow, hji]
    · simp [hj]

lemma orFlow_cost {n : ℕ} (i : Fin n) : (orGraph n).flowCost (orFlow i) = 1 := by
  rw [orGraph_flowCost]
  simp [orFlow]

lemma exists_one_of_orFun {n : ℕ} {x : Fin n → Fin 2} (hx : orFun n x = 1) : ∃ i, x i = 1 := by
  by_contra h
  simp [orFun, h] at hx

/-- `orGraph n` is correct for OR on all inputs. -/
theorem orGraph_correct (n : ℕ) : (orGraph n).IsCorrect (orFun n) univ := by
  intro x _ hx
  obtain ⟨i, hi⟩ := exists_one_of_orFun hx
  refine ⟨{i}, ?_, (accepting_or _ _).2 ⟨i, mem_singleton_self i, hi⟩⟩
  simp only [vertices, mem_insert, mem_union, mem_image]
  right; right
  exact ⟨(∅, i), by simp [orGraph], by simp [head]⟩

/-- Every 1-input of OR has a flow in `orGraph n`. -/
theorem orGraph_hasFlows (n : ℕ) : (orGraph n).HasFlows (orFun n) univ := by
  intro x _ hx
  obtain ⟨i, hi⟩ := exists_one_of_orFun hx
  exact ⟨orFlow i, orFlow_isFlow x i hi⟩

/-! ## OR on 2 bits: complexity `√2` -/

lemma or2_posAt_le_one (x : Fin 2 → Fin 2) (hx : orFun 2 x = 1) :
    (orGraph 2).posComplexityAt (orFun 2) univ x ≤ 1 := by
  obtain ⟨i, hi⟩ := exists_one_of_orFun hx
  refine csInf_le ⟨0, ?_⟩ ⟨orFlow i, orFlow_isFlow x i hi, (orFlow_cost i).symm⟩
  rintro c ⟨p, _, rfl⟩
  rw [orGraph_flowCost]
  positivity

/-- On the input `10` every flow is `1` on the arc to `{0}` and `0` on the arc to `{1}`. -/
theorem or2_flow_10 (p : Finset (Fin 2) × Fin 2 → ℝ)
    (hp : (orGraph 2).IsFlow (orFun 2) univ ![1, 0] p) :
    p (∅, 0) = 1 ∧ p (∅, 1) = 0 ∧ (orGraph 2).flowCost p = 1 := by
  obtain ⟨h0, hcons⟩ := hp
  have hna : ¬ Accepting (orFun 2) univ {1} ![1, 0] := by
    rw [accepting_or]
    simp
  have h1 := hcons {1} (by simp) hna
  rw [orGraph_inflow, orGraph_outflow] at h1
  rw [orGraph_outflow] at h0
  simp [Fin.sum_univ_two] at h0 h1
  have hp0 : p (∅, 0) = 1 := by linarith
  refine ⟨hp0, h1, ?_⟩
  rw [orGraph_flowCost, Fin.sum_univ_two, hp0, h1]
  norm_num

lemma or2_posAt_10 : (orGraph 2).posComplexityAt (orFun 2) univ ![1, 0] = 1 := by
  apply le_antisymm (or2_posAt_le_one _ (by simp [orFun]))
  apply le_csInf
  · exact ⟨1, orFlow 0, orFlow_isFlow _ 0 (by simp), (orFlow_cost 0).symm⟩
  · rintro c ⟨p, hp, rfl⟩
    exact (or2_flow_10 p hp).2.2.ge

/-- On the input `11` the flow `(1/2, 1/2)` has complexity `1/2`, less than the flows of `10`. -/
theorem or2_flow_11 :
    (orGraph 2).IsFlow (orFun 2) univ ![1, 1] (fun _ => 1 / 2) ∧
      (orGraph 2).flowCost (fun _ => 1 / 2) = 1 / 2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [orGraph_outflow]
    norm_num [Fin.sum_univ_two]
  · intro S hS hacc
    exfalso
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
    exact hacc ((accepting_or _ _).2 ⟨i, hi, by fin_cases i <;> rfl⟩)
  · rw [orGraph_flowCost]
    norm_num [Fin.sum_univ_two]

/-- **OR on 2 bits**: the positive complexity is `1`. -/
theorem or2_posComplexity : (orGraph 2).posComplexity (orFun 2) univ = 1 := by
  unfold posComplexity
  have h10 : (![1, 0] : Fin 2 → Fin 2) ∈ (univ : Finset (Fin 2 → Fin 2)) ∧ orFun 2 ![1, 0] = 1 :=
    ⟨mem_univ _, by simp [orFun]⟩
  have : Nonempty {x // x ∈ (univ : Finset (Fin 2 → Fin 2)) ∧ orFun 2 x = 1} := ⟨⟨![1, 0], h10⟩⟩
  apply le_antisymm
  · apply ciSup_le
    rintro ⟨x, _, hx⟩
    exact or2_posAt_le_one x hx
  · rw [← or2_posAt_10]
    exact le_ciSup (f := fun x : {x // x ∈ (univ : Finset (Fin 2 → Fin 2)) ∧ orFun 2 x = 1} =>
      (orGraph 2).posComplexityAt (orFun 2) univ x.1) (Set.finite_range _).bddAbove ⟨![1, 0], h10⟩

/-- **OR on 2 bits**: the complexity is `√2` (`Bel12` §3.2: `√n`). -/
theorem or2_complexity : (orGraph 2).complexity (orFun 2) univ = Real.sqrt 2 := by
  unfold complexity
  rw [orGraph_negComplexity, or2_posComplexity]
  norm_num

/-! ## The hypotheses of the claims can hold together -/

/-- The hypotheses of `Theorem3Boolean`, with a 0-input and a 1-input in `D`. -/
theorem boolean_hyps :
    ∃ (n : ℕ) (D : Finset (Fin n → Fin 2)) (f : (Fin n → Fin 2) → Fin 2) (G : LearningGraph n),
      G.IsCorrect f D ∧ G.HasFlows f D ∧ (∃ x ∈ D, f x = 0) ∧ ∃ x ∈ D, f x = 1 :=
  ⟨2, univ, orFun 2, orGraph 2, orGraph_correct 2, orGraph_hasFlows 2,
    ⟨![0, 0], mem_univ _, by simp [orFun]⟩, ⟨![1, 0], mem_univ _, by simp [orFun]⟩⟩

/-- One `m`-ary variable, "is it nonzero?". -/
def neFun (m : ℕ) (x : Fin 1 → Fin m) : Fin 2 :=
  if (x 0).val ≠ 0 then 1 else 0

/-- One arc `∅ → {0}` of weight 1. -/
def oneArc : LearningGraph 1 where
  arcs := {(∅, 0)}
  weight := fun _ => 1
  loads_new := by simp
  weight_pos := fun _ _ => one_pos

/-- The one-hot representation of `[m]` by `m` bits. -/
def oneHot (m : ℕ) (a : Fin m) (i : Fin m) : Fin 2 :=
  if a = i then 1 else 0

lemma oneHot_injective (m : ℕ) : Function.Injective (oneHot m) := by
  intro a b h
  have := congrFun h a
  simp only [oneHot, ite_true] at this
  by_contra hab
  simp at this
  exact hab this.symm

/-- For every `m ≥ 2`, the hypotheses of `Theorem3Expand` and `Theorem3Encoded`, with a 0-input and a
1-input in `D`. -/
theorem expand_hyps (m : ℕ) (hm : 2 ≤ m) :
    ∃ (n : ℕ) (D : Finset (Fin n → Fin m)) (f : (Fin n → Fin m) → Fin 2) (G : LearningGraph n)
      (k : ℕ) (enc : Fin m → Fin k → Fin 2) (f' : (Fin (n * k) → Fin 2) → Fin 2),
      G.IsCorrect f D ∧ G.HasFlows f D ∧ Function.Injective enc ∧
      (∀ x ∈ D, f' (encodeInput enc x) = f x) ∧ (∃ x ∈ D, f x = 0) ∧ ∃ x ∈ D, f x = 1 := by
  let a0 : Fin m := ⟨0, by omega⟩
  let a1 : Fin m := ⟨1, by omega⟩
  let f' : (Fin (1 * m) → Fin 2) → Fin 2 := fun x' =>
    if (fun i => x' (finProdFinEquiv ((0 : Fin 1), i))) = oneHot m a0 then 0 else 1
  have hacc : ∀ x : Fin 1 → Fin m, neFun m x = 1 → Accepting (neFun m) univ {0} x := by
    intro x hx
    refine ⟨{0}, subset_refl _, x, fun _ _ => rfl, ?_⟩
    intro y _ hy
    have : y 0 = x 0 := (hy 0 (mem_singleton_self 0)).symm
    simp only [neFun] at hx ⊢
    rw [this]
    exact hx
  refine ⟨1, univ, neFun m, oneArc, m, oneHot m, f', ?_, ?_, oneHot_injective m, ?_,
    ⟨fun _ => a0, mem_univ _, by simp [neFun, a0]⟩, ⟨fun _ => a1, mem_univ _, by simp [neFun, a1]⟩⟩
  · intro x _ hx
    refine ⟨{0}, ?_, hacc x hx⟩
    simp [vertices, oneArc, head]
  · intro x _ hx
    refine ⟨fun _ => 1, ?_, ?_⟩
    · simp [outflow, oneArc, Finset.filter_singleton]
    · intro S hS hna
      exfalso
      have hS' : S = {0} := by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
        ext j
        simp only [mem_singleton, Fin.fin_one_eq_zero j]
        exact ⟨fun _ => trivial, fun _ => Fin.fin_one_eq_zero i ▸ hi⟩
      exact hna (hS' ▸ hacc x hx)
  · intro x _
    have hx : (fun i => encodeInput (oneHot m) x (finProdFinEquiv ((0 : Fin 1), i))) =
        oneHot m (x 0) := by
      funext i
      simp [encodeInput]
    simp only [f', hx, neFun]
    by_cases h0 : x 0 = a0
    · have : (x 0).val = 0 := by rw [h0]
      simp [h0, a0]
    · have h1 : (x 0).val ≠ 0 := fun h => h0 (Fin.ext h)
      simp [(oneHot_injective m).ne h0, h1]

/-! ## A correct learning graph without flows (`ITEM.md`, R3) -/

/-- The learning graph with the single vertex `∅` and no arcs. -/
def noArcs : LearningGraph 0 where
  arcs := ∅
  weight := fun _ => 1
  loads_new := by simp
  weight_pos := by simp

/-- `noArcs` is correct for the constant `1` on `{0, 1}⁰` (the vertex `∅` is accepting), but its
1-input has no flow: the minimum over flows that defines its complexity is over an empty set. -/
theorem correct_without_flow :
    noArcs.IsCorrect (fun _ : Fin 0 → Fin 2 => 1) univ ∧ ¬ noArcs.HasFlows (fun _ : Fin 0 → Fin 2 => 1) univ := by
  refine ⟨?_, ?_⟩
  · intro x _ _
    refine ⟨∅, by simp [vertices], ∅, subset_refl _, x, fun i hi => by simp at hi, ?_⟩
    intro y _ _
    rfl
  · intro h
    obtain ⟨p, hp, _⟩ := h (fun i => i.elim0) (mem_univ _) rfl
    simp [outflow, noArcs] at hp

end QCertBench.LEARNGRAPH.Sanity
