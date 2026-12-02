import QCertBench.KITAEVPE.Circle
import QCertBench.KITAEVPE.Run
import QCertBench.KITAEVPE.Count

/-!
# KITAEVPE: the result bits, Hoeffding's bound and the localizations

* The outcome law of the result register is the product measure `Measure.pi` of the rounds' bit laws
  (Kit Lemma 8, (19)); sums of `outcomeProb` over events are its probabilities.
* Mathlib's Hoeffding bound (block `hoeffding`: `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`
  with `hasSubgaussianMGF_of_mem_Icc`, independence by `iIndepFun_pi`), applied on both sides to the
  `s` repetitions of one measurement: the count `y` misses `s p` by `ηs` or more with probability at
  most `2 exp(−2η²s)` (Kit: `Prob[|y/s − P| > δ] ≤ 2 exp(−c(δ) s)`).
* `loc_fail`: the grid localization of `2^jφ` fails with probability at most `4 exp(−2η²s)`.
* `success_bound`: by the union bound (block `unionbound`) and `reconcile_spec`, the output misses
  `φ` by more than `2^{−l−2}` with probability at most `4l exp(−2η²s)`.
-/

namespace QCertBench.KITAEVPE

open MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.QPE
open scoped ENNReal NNReal

noncomputable section

/-! ## The law of the result bits -/

/-- The law of one bit: `0` with probability `p 0` and `1` with probability `p 1`. -/
def bitLaw (p : Fin 2 → ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal (p 0) • Measure.dirac 0 + ENNReal.ofReal (p 1) • Measure.dirac 1

lemma bitLaw_singleton (p : Fin 2 → ℝ) (b : Fin 2) : bitLaw p {b} = ENNReal.ofReal (p b) := by
  fin_cases b <;> simp [bitLaw]

lemma bitLaw_univ (p : Fin 2 → ℝ) (h0 : 0 ≤ p 0) (h1 : 0 ≤ p 1) (hs : p 0 + p 1 = 1) :
    bitLaw p Set.univ = 1 := by
  rw [bitLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add h0 h1, hs, ENNReal.ofReal_one]

variable {N : ℕ}

/-- `μ.real {z | S z} = ∑_{z : S z} ∏_k w_k(z_k)` for the product of the bit laws. -/
lemma law_real_eq_sum (w : Fin N → Fin 2 → ℝ) (hw0 : ∀ k b, 0 ≤ w k b)
    [∀ k, IsProbabilityMeasure (bitLaw (w k))] (S : Qubits N → Prop) [DecidablePred S] :
    (Measure.pi fun k => bitLaw (w k)).real {z | S z} =
      ∑ z ∈ Finset.univ.filter S, ∏ k, w k (z k) := by
  have hset : {z | S z} = ((Finset.univ.filter S : Finset (Qubits N)) : Set (Qubits N)) := by
    ext z
    simp
  rw [hset, ← sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [bitLaw_singleton, ENNReal.toReal_ofReal (hw0 k (z k))]

/-- The mean of the bit `z_k` is `w_k(1)`. -/
lemma integral_bit (w : Fin N → Fin 2 → ℝ) (hw0 : ∀ k b, 0 ≤ w k b)
    [∀ k, IsProbabilityMeasure (bitLaw (w k))] (k : Fin N) :
    ∫ z, ((z k : ℕ) : ℝ) ∂(Measure.pi fun k => bitLaw (w k)) = w k 1 := by
  have hmp := measurePreserving_eval (fun k => bitLaw (w k)) k
  have h := integral_map (μ := Measure.pi fun k => bitLaw (w k)) hmp.measurable.aemeasurable
    (f := fun b : Fin 2 => ((b : ℕ) : ℝ)) (measurable_of_countable _).aestronglyMeasurable
  rw [hmp.map_eq] at h
  calc ∫ z, ((z k : ℕ) : ℝ) ∂(Measure.pi fun k => bitLaw (w k))
      = ∫ b, ((b : ℕ) : ℝ) ∂(bitLaw (w k)) := h.symm
    _ = w k 1 := by
      rw [integral_fintype Integrable.of_finite]
      simp [Fin.sum_univ_two, measureReal_def, bitLaw_singleton, ENNReal.toReal_ofReal (hw0 k 1)]

/-- **Hoeffding for a group of bits with the same mean `p`** (both sides). -/
lemma hoeffding_group (w : Fin N → Fin 2 → ℝ) (hw0 : ∀ k b, 0 ≤ w k b)
    [∀ k, IsProbabilityMeasure (bitLaw (w k))] (G : Finset (Fin N)) (p η : ℝ)
    (hp : ∀ k ∈ G, w k 1 = p) (hη : 0 ≤ η) :
    (Measure.pi fun k => bitLaw (w k)).real
        {z | η * G.card ≤ |∑ k ∈ G, ((z k : ℕ) : ℝ) - G.card * p|} ≤
      2 * Real.exp (-2 * η ^ 2 * G.card) := by
  set μ := Measure.pi fun k => bitLaw (w k)
  rcases Nat.eq_zero_or_pos G.card with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  -- the centered bits are independent and sub-Gaussian with parameter `1/4`
  let Y : Fin N → Qubits N → ℝ := fun k z => ((z k : ℕ) : ℝ)
  let X : Fin N → Qubits N → ℝ := fun k z => Y k z - w k 1
  have hXind : iIndepFun X μ :=
    iIndepFun_pi (X := fun k (b : Fin 2) => ((b : ℕ) : ℝ) - w k 1)
      fun k => (measurable_of_countable _).aemeasurable
  have hYm : ∀ k, AEMeasurable (Y k) μ := fun k =>
    ((measurable_of_countable fun b : Fin 2 => ((b : ℕ) : ℝ)).comp (measurable_pi_apply k)).aemeasurable
  have hsub : ∀ k ∈ G, HasSubgaussianMGF (X k) (1 / 4) μ := by
    intro k _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := 0) (b := 1) (hYm k)
      (ae_of_all _ fun z => by
        show ((z k : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1
        have := (z k).isLt
        constructor
        · positivity
        · exact_mod_cast Nat.lt_succ_iff.1 this)
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) = 1 / 4 := by
      rw [sub_zero, nnnorm_one]
      norm_num
    have hm : ∫ z, Y k z ∂μ = w k 1 := integral_bit w hw0 k
    rw [hc, hm] at h
    exact h
  have hsubn : ∀ k ∈ G, HasSubgaussianMGF (fun z => -X k z) (1 / 4) μ := fun k hk => (hsub k hk).neg
  have hXindn : iIndepFun (fun k z => -X k z) μ :=
    hXind.comp (fun _ x => -x) fun _ => measurable_neg
  have hε : 0 ≤ η * G.card := mul_nonneg hη (Nat.cast_nonneg _)
  have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hXind hsub hε
  have hlo := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hXindn hsubn hε
  have hsum : ((∑ _k ∈ G, (1 / 4 : NNReal) : NNReal) : ℝ) = G.card / 4 := by
    simp [Finset.sum_const]
    ring
  have hcard : (0 : ℝ) < G.card := by exact_mod_cast hpos
  have hexp : -(η * G.card) ^ 2 / (2 * (G.card / 4)) = -2 * η ^ 2 * G.card := by
    field_simp
    ring
  rw [hsum, hexp] at hup hlo
  have hX : ∀ z, ∑ k ∈ G, X k z = ∑ k ∈ G, ((z k : ℕ) : ℝ) - G.card * p := by
    intro z
    simp only [X, Y, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hp, Finset.sum_const, nsmul_eq_mul]
  calc μ.real {z | η * G.card ≤ |∑ k ∈ G, ((z k : ℕ) : ℝ) - G.card * p|}
      ≤ μ.real ({z | η * G.card ≤ ∑ k ∈ G, X k z} ∪ {z | η * G.card ≤ ∑ k ∈ G, -X k z}) := by
        refine measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq] at hz
        rw [← hX] at hz
        rcases le_abs'.1 hz with h | h
        · right
          simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib]
          linarith
        · left
          exact h
    _ ≤ μ.real {z | η * G.card ≤ ∑ k ∈ G, X k z} + μ.real {z | η * G.card ≤ ∑ k ∈ G, -X k z} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * η ^ 2 * G.card) + Real.exp (-2 * η ^ 2 * G.card) := add_le_add hup hlo
    _ = 2 * Real.exp (-2 * η ^ 2 * G.card) := by ring

/-! ## The rounds' law -/

/-- The bit laws of the rounds are probability laws. -/
lemma isProb_roundLaw (s : ℕ) (φ : ℝ) (k : Fin N) :
    IsProbabilityMeasure (bitLaw fun b => ‖roundAmp s φ k b‖ ^ 2) :=
  ⟨bitLaw_univ _ (sq_nonneg _) (sq_nonneg _) (norm_sq_roundAmp_add s φ k)⟩

/-- The count of 1's of power `j` and variant `v` is the sum of the bits of its group. -/
lemma ones_eq_sum (l s : ℕ) (z : Qubits (2 * l * s)) (j v : ℕ) :
    (ones s z j v : ℝ) = ∑ k ∈ group l s j v, ((z k : ℕ) : ℝ) := by
  have hz : ∀ k, ((z k : ℕ) : ℝ) = if z k = 1 then 1 else 0 := by
    intro k
    generalize z k = b
    fin_cases b <;> simp
  simp_rw [hz]
  rw [Finset.sum_boole, group, Finset.filter_filter]
  unfold ones
  norm_cast
  congr 2
  ext k
  simp [and_assoc]

variable {l q s : ℕ}

/-- **The localization of `2^jφ` fails with probability at most `4 exp(−2η²s)`.** -/
theorem loc_fail (U : Op q) (W : Unit → Op (l + q)) (ξ : State q) (φ : ℝ)
    (h : Setup l q U W ξ φ) (hξ1 : ‖ξ‖ = 1) (G : ℕ) (hG : 0 < G) (δ η : ℝ) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2) (hGδ : 1 / (G : ℝ) ≤ δ) (hη0 : 0 ≤ η)
    (hη : 8 * η ≤ Real.cos (Real.pi * δ) - Real.cos (2 * Real.pi * δ)) (j : ℕ) (hj : j < l) :
    ∑ z ∈ Finset.univ.filter (fun z : Qubits (2 * l * s) =>
        δ < circDist (gridEst G s z j - 2 ^ j * φ)), outcomeProb l q s W ξ z ≤
      4 * Real.exp (-2 * η ^ 2 * s) := by
  have := fun k : Fin (2 * l * s) => isProb_roundLaw s φ k
  set w : Fin (2 * l * s) → Fin 2 → ℝ := fun k b => ‖roundAmp s φ k b‖ ^ 2
  have hw0 : ∀ k b, 0 ≤ w k b := fun _ _ => sq_nonneg _
  set μ := Measure.pi fun k => bitLaw (w k)
  rw [Finset.sum_congr rfl fun z _ => outcomeProb_eq U W ξ φ h hξ1 z, ← law_real_eq_sum w hw0]
  set β := 2 ^ j * φ
  -- the means of the two groups
  set p0 := (1 - Real.cos (2 * Real.pi * β)) / 2
  set p1 := (1 + Real.sin (2 * Real.pi * β)) / 2
  have hp0 : ∀ k ∈ group l s j 0, w k 1 = p0 := by
    intro k hk
    simp only [group, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [w]
    rw [norm_sq_roundAmp_one_eq, ite_eq_left hk.2, hk.1]
  have hp1 : ∀ k ∈ group l s j 1, w k 1 = p1 := by
    intro k hk
    simp only [group, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [w]
    rw [norm_sq_roundAmp_one_eq, ite_eq_right (by omega), hk.1]
  have hc0 := card_group l s j 0 hj (by norm_num)
  have hc1 := card_group l s j 1 hj (by norm_num)
  have h0 := hoeffding_group w hw0 (group l s j 0) p0 η hp0 hη0
  have h1 := hoeffding_group w hw0 (group l s j 1) p1 η hp1 hη0
  rw [hc0] at h0
  rw [hc1] at h1
  calc μ.real {z | δ < circDist (gridEst G s z j - β)}
      ≤ μ.real ({z | η * s ≤ |∑ k ∈ group l s j 0, ((z k : ℕ) : ℝ) - s * p0|} ∪
          {z | η * s ≤ |∑ k ∈ group l s j 1, ((z k : ℕ) : ℝ) - s * p1|}) := by
        refine measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq] at hz
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
        obtain ⟨hn0, hn1⟩ := hn
        rw [← ones_eq_sum] at hn0 hn1
        have hs : (0 : ℝ) < s := by
          by_contra hs
          have : (s : ℝ) = 0 := le_antisymm (not_lt.1 hs) (Nat.cast_nonneg _)
          rw [this, mul_zero] at hn0
          exact absurd hn0 (not_lt.2 (abs_nonneg _))
        have hf0 : |freq s z j 0 - p0| < η := by
          unfold freq
          rw [show (ones s z j 0 : ℝ) / s - p0 = ((ones s z j 0 : ℝ) - s * p0) / s by field_simp,
            abs_div, abs_of_pos hs, div_lt_iff₀ hs]
          linarith
        have hf1 : |freq s z j 1 - p1| < η := by
          unfold freq
          rw [show (ones s z j 1 : ℝ) / s - p1 = ((ones s z j 1 : ℝ) - s * p1) / s by field_simp,
            abs_div, abs_of_pos hs, div_lt_iff₀ hs]
          linarith
        have hcos : |cosEst s z j - Real.cos (2 * Real.pi * β)| < 2 * η := by
          unfold cosEst
          rw [show 1 - 2 * freq s z j 0 - Real.cos (2 * Real.pi * β) = -2 * (freq s z j 0 - p0) by
            simp only [p0]; ring, abs_mul]
          norm_num
          linarith
        have hsin : |sinEst s z j - Real.sin (2 * Real.pi * β)| < 2 * η := by
          unfold sinEst
          rw [show 2 * freq s z j 1 - 1 - Real.sin (2 * Real.pi * β) = 2 * (freq s z j 1 - p1) by
            simp only [p1]; ring, abs_mul]
          norm_num
          linarith
        have := locate_spec G hG δ η β _ _ hδ0 hδ hGδ hη hcos hsin
        exact absurd this (not_le.2 hz)
    _ ≤ μ.real {z | η * s ≤ |∑ k ∈ group l s j 0, ((z k : ℕ) : ℝ) - s * p0|} +
          μ.real {z | η * s ≤ |∑ k ∈ group l s j 1, ((z k : ℕ) : ℝ) - s * p1|} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * η ^ 2 * s) + 2 * Real.exp (-2 * η ^ 2 * s) := add_le_add h0 h1
    _ = 4 * Real.exp (-2 * η ^ 2 * s) := by ring

/-- The outcome probabilities sum to `1`. -/
theorem sum_outcomeProb (U : Op q) (W : Unit → Op (l + q)) (ξ : State q) (φ : ℝ)
    (h : Setup l q U W ξ φ) (hξ1 : ‖ξ‖ = 1) :
    ∑ z : Qubits (2 * l * s), outcomeProb l q s W ξ z = 1 := by
  have := fun k : Fin (2 * l * s) => isProb_roundLaw s φ k
  have h1 := law_real_eq_sum (fun (k : Fin (2 * l * s)) b => ‖roundAmp s φ k b‖ ^ 2) (fun _ _ => sq_nonneg _)
    (fun _ => True)
  rw [Set.ofPred_true, measureReal_def, measure_univ, ENNReal.toReal_one,
    Finset.filter_true_of_mem fun _ _ => trivial] at h1
  rw [Finset.sum_congr rfl fun z _ => outcomeProb_eq U W ξ φ h hξ1 z]
  exact h1.symm

lemma outcomeProb_nonneg (W : Unit → Op (l + q)) (ξ : State q) (z : Qubits (2 * l * s)) :
    0 ≤ outcomeProb l q s W ξ z :=
  sq_nonneg _

/-- **The output is within `2^{−l−2}` except with probability `4l exp(−2η²s)`.** -/
theorem success_bound (U : Op q) (W : Unit → Op (l + q)) (ξ : State q) (φ : ℝ)
    (h : Setup l q U W ξ φ) (hξ1 : ‖ξ‖ = 1) (hl : 1 ≤ l) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : 8 * η ≤ Real.cos (Real.pi * (1 / 8)) - Real.cos (2 * Real.pi * (1 / 8))) :
    1 - l * (4 * Real.exp (-2 * η ^ 2 * s)) ≤
      ∑ z ∈ Finset.univ.filter (fun z : Qubits (2 * l * s) =>
          circDist (kitaevEstimate l s z - φ) ≤ 1 / 2 ^ (l + 2)), outcomeProb l q s W ξ z := by
  have := fun k : Fin (2 * l * s) => isProb_roundLaw s φ k
  set w : Fin (2 * l * s) → Fin 2 → ℝ := fun k b => ‖roundAmp s φ k b‖ ^ 2
  have hw0 : ∀ k b, 0 ≤ w k b := fun _ _ => sq_nonneg _
  set μ := Measure.pi fun k => bitLaw (w k)
  set good : Qubits (2 * l * s) → Prop := fun z => circDist (kitaevEstimate l s z - φ) ≤ 1 / 2 ^ (l + 2)
  have htot := Finset.sum_filter_add_sum_filter_not Finset.univ good (outcomeProb l q s W ξ)
  rw [sum_outcomeProb U W ξ φ h hξ1] at htot
  -- the failures
  have hbad : ∑ z ∈ Finset.univ.filter (fun z => ¬ good z), outcomeProb l q s W ξ z ≤
      l * (4 * Real.exp (-2 * η ^ 2 * s)) := by
    rw [Finset.sum_congr rfl fun z _ => outcomeProb_eq U W ξ φ h hξ1 z, ← law_real_eq_sum w hw0]
    have hloc : ∀ j ∈ Finset.range l,
        μ.real {z | 1 / 8 < circDist (gridEst 8 s z j - 2 ^ j * φ)} ≤ 4 * Real.exp (-2 * η ^ 2 * s) := by
      intro j hj
      have := loc_fail (s := s) U W ξ φ h hξ1 8 (by norm_num) (1 / 8) η (by norm_num) (by norm_num)
        (by norm_num) hη0 hη j (Finset.mem_range.1 hj)
      rw [Finset.sum_congr rfl fun z _ => outcomeProb_eq U W ξ φ h hξ1 z, ← law_real_eq_sum w hw0] at this
      exact this
    calc μ.real {z | ¬ good z}
        ≤ μ.real (⋃ j ∈ Finset.range l, {z | 1 / 8 < circDist (gridEst 8 s z j - 2 ^ j * φ)}) := by
          refine measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)
          simp only [Set.mem_ofPred_eq] at hz
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range]
          by_contra hn
          push Not at hn
          exact hz (reconcile_spec l (gridEst 8 s z) φ hl hn)
      _ ≤ ∑ j ∈ Finset.range l, μ.real {z | 1 / 8 < circDist (gridEst 8 s z j - 2 ^ j * φ)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range l, 4 * Real.exp (-2 * η ^ 2 * s) := Finset.sum_le_sum hloc
      _ = l * (4 * Real.exp (-2 * η ^ 2 * s)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

end

end QCertBench.KITAEVPE
