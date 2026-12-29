import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Independence.Basic

/-!
# LIUQDRIFT: a count of independent uniform choices is binomial (Liu et al., App. B2)

`Liu26` (arXiv:2610.18589v1) p. 16 applies the scalar Chernoff bound to the number of block pairs
of one block row that are assigned to the piece `k`, a Binomial(`D`, `1/s`) variable: the `D` block
pairs `{I, J}` of row `I` are assigned independently, each to `k` with probability `1/s`. The source
states the law without proof. `hasLaw_card_filter` proves it from the independence and uniformity of
the assignments: the event that the set of chosen indices is `S` has probability
`(1/s)^{|S|}(1 − 1/s)^{D − |S|}` by independence, and there are `C(D, n)` sets with `|S| = n`.
-/

namespace QAlgLib.LIUQDRIFT

open MeasureTheory ProbabilityTheory Finset

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {s : ℕ}

omit [MeasurableSpace Ω] in
/-- The event that the set of `i` with `f i ω = k` is `S`, as an intersection of events of the
single `f i`. -/
lemma setOf_filter_eq (f : ι → Ω → Fin s) (k : Fin s) (S : Finset ι) :
    {ω | (univ.filter fun i => f i ω = k) = S} =
      ⋂ i ∈ (univ : Finset ι), f i ⁻¹' (if i ∈ S then {k} else {k}ᶜ) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.ext_iff,
    Finset.mem_filter, Finset.mem_univ, true_and, forall_const]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ S <;> simp [hi]

lemma measurableSet_filter_eq (f : ι → Ω → Fin s) (hm : ∀ i, Measurable (f i)) (k : Fin s)
    (S : Finset ι) : MeasurableSet {ω | (univ.filter fun i => f i ω = k) = S} := by
  rw [setOf_filter_eq]
  exact Finset.measurableSet_biInter _ fun i _ => (hm i) MeasurableSet.of_discrete

omit [MeasurableSpace Ω] [DecidableEq ι] in
/-- The event that `n` indices are chosen is the disjoint union, over the sets `S` of size `n`, of
the events that exactly `S` is chosen. -/
lemma setOf_card_eq (f : ι → Ω → Fin s) (k : Fin s) (n : ℕ) :
    {ω | (univ.filter fun i => f i ω = k).card = n} =
      ⋃ S ∈ (univ : Finset ι).powersetCard n, {ω | (univ.filter fun i => f i ω = k) = S} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, exists_prop]
  constructor
  · intro h
    exact ⟨_, ⟨Finset.subset_univ _, h⟩, rfl⟩
  · rintro ⟨S, ⟨-, hS⟩, h⟩
    rw [h]
    exact hS

/-- `∏_i (x if i ∈ S else y) = x^{|S|} y^{D − |S|}`. -/
lemma prod_ite_mem_pow (S : Finset ι) (x y : ℝ) :
    ∏ i, (if i ∈ S then x else y) = x ^ S.card * y ^ (Fintype.card ι - S.card) := by
  have h1 : (univ.filter fun i => i ∈ S) = S := by
    ext
    simp
  have h2 : (univ.filter fun i => i ∉ S) = Sᶜ := by
    ext
    simp
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, h1, h2, Finset.card_compl]

variable [IsProbabilityMeasure P]

/-- By independence, exactly `S` is chosen with probability `(1/s)^{|S|}(1 − 1/s)^{D − |S|}`. -/
lemma measureReal_filter_eq (f : ι → Ω → Fin s) (hm : ∀ i, Measurable (f i))
    (hind : iIndepFun f P) (hu : ∀ i k, P.real {ω | f i ω = k} = 1 / s) (k : Fin s)
    (S : Finset ι) :
    P.real {ω | (univ.filter fun i => f i ω = k) = S} =
      (1 / s : ℝ) ^ S.card * (1 - 1 / s) ^ (Fintype.card ι - S.card) := by
  rw [setOf_filter_eq, measureReal_def,
    hind.measure_inter_preimage_eq_mul univ (fun i _ => MeasurableSet.of_discrete),
    ENNReal.toReal_prod, ← prod_ite_mem_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← measureReal_def]
  split_ifs
  · exact hu i k
  · rw [Set.preimage_compl, probReal_compl_eq_one_sub ((hm i) (measurableSet_singleton k))]
    congr 1
    exact hu i k

/-- `Pr(n indices are chosen) = C(D, n) (1/s)^n (1 − 1/s)^{D − n}`. -/
lemma measureReal_card_eq (f : ι → Ω → Fin s) (hm : ∀ i, Measurable (f i))
    (hind : iIndepFun f P) (hu : ∀ i k, P.real {ω | f i ω = k} = 1 / s) (k : Fin s) (n : ℕ) :
    P.real {ω | (univ.filter fun i => f i ω = k).card = n} =
      (Fintype.card ι).choose n * (1 / s : ℝ) ^ n * (1 - 1 / s) ^ (Fintype.card ι - n) := by
  rw [setOf_card_eq, measureReal_biUnion_finset _ fun S _ => measurableSet_filter_eq f hm k S]
  · have hterm : ∀ S ∈ (univ : Finset ι).powersetCard n,
        P.real {ω | (univ.filter fun i => f i ω = k) = S} =
          (1 / s : ℝ) ^ n * (1 - 1 / s) ^ (Fintype.card ι - n) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [measureReal_filter_eq f hm hind hu k S, hS.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      nsmul_eq_mul, mul_assoc]
  · intro S _ T _ hST
    refine Set.disjoint_left.2 fun ω h1 h2 => hST ?_
    have h1' : (univ.filter fun i => f i ω = k) = S := h1
    have h2' : (univ.filter fun i => f i ω = k) = T := h2
    exact h1'.symm.trans h2'

/-- **The number of `i` with `f i = k` is Binomial(`D`, `1/s`)** for independent `f i` that are
uniform on `s` values (`Liu26` p. 16, the law used for the Chernoff step). -/
theorem hasLaw_card_filter (f : ι → Ω → Fin s) (hm : ∀ i, Measurable (f i))
    (hind : iIndepFun f P) (hu : ∀ i k, P.real {ω | f i ω = k} = 1 / s) (k : Fin s)
    (q : unitInterval) (hq : (q : ℝ) = 1 / s) :
    HasLaw (fun ω => (univ.filter fun i => f i ω = k).card) (binomial (Fintype.card ι) q) P := by
  have hX : Measurable fun ω => (univ.filter fun i => f i ω = k).card := by
    refine measurable_to_countable' fun n => ?_
    have e : (fun ω => (univ.filter fun i => f i ω = k).card) ⁻¹' {n} =
        {ω | (univ.filter fun i => f i ω = k).card = n} := rfl
    rw [e, setOf_card_eq]
    exact Finset.measurableSet_biUnion _ fun S _ => measurableSet_filter_eq f hm k S
  refine ⟨hX.aemeasurable, Measure.ext_of_singleton fun n => ?_⟩
  rw [Measure.map_apply hX (measurableSet_singleton n), binomial_singleton,
    ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def, hq]
  congr 1
  exact measureReal_card_eq f hm hind hu k n

end

end QAlgLib.LIUQDRIFT
