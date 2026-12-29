import QAlgLib.MATCONC3.Bonami
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# MATCONC3: de la Peña–Montgomery-Smith's decoupling at degree two, on the product space

`dPMS94`: de la Peña and Montgomery-Smith, arXiv:math/9309210, proof of Theorem 1 for `k = 2`:
Lemma 1 (three independent copies), the random swap of the pairs `(X_i, X'_i)`, and Lemma 2
(`dPMS95`, arXiv:math/9309211, Proposition 1: a Banach-valued chaos of degree at most 2 exceeds the
norm of its mean with probability at least a constant), proved with a norming functional and the
real case (`card_le_card_nonneg`).

Here `x, y : ι → S` are two independent copies of the independent family, with joint law
`μ ⊗ μ`, and
* `dsum f x y = ∑_{i ≠ j} f_{ij}(x_i, y_j)` (`D(x, y)`);
* `swapAt e (x, y)` keeps the pair `(x_i, y_i)` where `e_i` holds and swaps it otherwise;
* `ssum f x y = D(x,y) + D(x,x) + D(y,y) + D(y,x)`, the average over the swaps of
  `4 D(swapAt e (x, y))`.

The steps:
* `card_le_card_swap`: if `‖ssum‖ > r`, at least `2^n/324` swaps `e` give `‖4 D(swapAt e (x,y))‖ > r`
  (`dPMS95` Proposition 1 with the constant of reading choice R10, the strict form of R9).
* `prob_ssum_le`: `P(‖ssum‖ > r) ≤ 324 P(‖4 D(x,y)‖ > r)`, since each swap preserves `μ ⊗ μ`.
* `prob_le_three` (`dPMS94` Lemma 1): `P(‖Z‖ > t) ≤ 3 P(‖Z + Z'‖ > 2t/3)` for i.i.d. `Z, Z'`, from
  `2Z = (Z + Z') + (Z + Z'') − (Z' + Z'')` with a third copy.
* `decouple_core`: `P(‖D(x,x)‖ > t) ≤ 978 P(978 ‖D(x,y)‖ > t)`, with `D(x,x) + D(y,y) =
  ssum − D(x,y) − D(y,x)` and the symmetry of `μ ⊗ μ`; `978 = 3(324 + 2)`.
-/

namespace QAlgLib.MATCONC3

open MeasureTheory ProbabilityTheory QAlgLib.MATCONC

noncomputable section

section Chaos

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `D(x, y) = ∑_{i ≠ j} f_{ij}(x_i, y_j)`. -/
def dsum (f : ι → ι → S × S → E) (x y : ι → S) : E :=
  ∑ q ∈ Finset.univ.offDiag, f q.1 q.2 (x q.1, y q.2)

omit [Fintype ι] [DecidableEq ι] in
/-- The random swap of `dPMS94`: the pair `(x_i, y_i)` is kept where `e_i` holds and swapped
otherwise. -/
def swapAt (e : ι → Bool) (p : (ι → S) × (ι → S)) : (ι → S) × (ι → S) :=
  (fun i => if e i then p.1 i else p.2 i, fun i => if e i then p.2 i else p.1 i)

/-- `D(x,y) + D(x,x) + D(y,y) + D(y,x)`. -/
def ssum (f : ι → ι → S × S → E) (x y : ι → S) : E :=
  dsum f x y + dsum f x x + dsum f y y + dsum f y x

lemma sum_pm (i : ι) : ∑ e : ι → Bool, pm (e i) = 0 := by
  have h2 : 2 * ∑ e : ι → Bool, pm (e i) = ∑ e : ι → Bool, (pm (e i) + pm (flipAt i e i)) :=
    two_mul_sum_eq i fun e => pm (e i)
  simp only [pm_flipAt_self, add_neg_cancel, Finset.sum_const_zero] at h2
  linarith

lemma sum_pm_mul_pm {i j : ι} (h : i ≠ j) : ∑ e : ι → Bool, pm (e i) * pm (e j) = 0 := by
  have h2 : 2 * ∑ e : ι → Bool, pm (e i) * pm (e j) =
      ∑ e : ι → Bool, (pm (e i) * pm (e j) + pm (flipAt i e i) * pm (flipAt i e j)) :=
    two_mul_sum_eq i fun e => pm (e i) * pm (e j)
  simp only [pm_flipAt_self, flipAt_ne (Ne.symm h), neg_mul, add_neg_cancel,
    Finset.sum_const_zero] at h2
  linarith

/-- The four cases of the swap: `4 f(z_i, z'_j) − (a + b + c + d)` as a polynomial of degree 2 in
the signs. -/
lemma four_mul_swap_eq (b c : Bool) (A B C D : ℝ) :
    4 * (if b then (if c then A else B) else (if c then C else D)) - (A + B + C + D) =
      (A + B - C - D) * pm b + (A - B + C - D) * pm c + (A - B - C + D) * (pm b * pm c) := by
  cases b <;> cases c <;> simp [pm] <;> ring

omit [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma swapAt_apply (f : ι → ι → S × S → E) (e : ι → Bool) (p : (ι → S) × (ι → S)) (i j : ι) :
    f i j ((swapAt e p).1 i, (swapAt e p).2 j) =
      if e i then (if e j then f i j (p.1 i, p.2 j) else f i j (p.1 i, p.1 j))
      else (if e j then f i j (p.2 i, p.2 j) else f i j (p.2 i, p.1 j)) := by
  by_cases hi : e i = true <;> by_cases hj : e j = true <;> simp [swapAt, hi, hj]

/-- **`dPMS95` Proposition 1 at degree 2 for the swap chaos**: if `‖D(x,y) + D(x,x) + D(y,y) +
D(y,x)‖ > r`, then at least a fraction `1/324` of the swaps `e` give `‖4 D(swapAt e (x,y))‖ > r`.
The norming functional `φ` of `ssum` turns `e ↦ φ(4 D(swapAt e (x, y))) − ‖ssum‖` into a real
chaos of degree 2 with mean zero. -/
theorem card_le_card_swap (f : ι → ι → S × S → E) (p : (ι → S) × (ι → S)) (r : ℝ)
    (hr : r < ‖ssum f p.1 p.2‖) :
    (Fintype.card (ι → Bool) : ℝ) ≤
      324 * ((Finset.univ.filter fun e =>
        r < ‖(4 : ℝ) • dsum f (swapAt e p).1 (swapAt e p).2‖).card : ℝ) := by
  obtain ⟨φ, hφ1, hφS⟩ := exists_dual_vector'' ℝ (ssum f p.1 p.2)
  have hφS' : φ (ssum f p.1 p.2) = ‖ssum f p.1 p.2‖ := by simpa using hφS
  have hφle : ∀ v : E, φ v ≤ ‖v‖ := fun v =>
    calc φ v ≤ ‖φ v‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
      _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) hφ1
  let A : ι × ι → ℝ := fun q => φ (f q.1 q.2 (p.1 q.1, p.2 q.2))
  let B : ι × ι → ℝ := fun q => φ (f q.1 q.2 (p.1 q.1, p.1 q.2))
  let C : ι × ι → ℝ := fun q => φ (f q.1 q.2 (p.2 q.1, p.2 q.2))
  let D : ι × ι → ℝ := fun q => φ (f q.1 q.2 (p.2 q.1, p.1 q.2))
  let ξ : (ι → Bool) → ℝ := fun e =>
    φ ((4 : ℝ) • dsum f (swapAt e p).1 (swapAt e p).2) - φ (ssum f p.1 p.2)
  have hξ : ∀ e, ξ e = ∑ q ∈ Finset.univ.offDiag,
      ((A q + B q - C q - D q) * pm (e q.1) + (A q - B q + C q - D q) * pm (e q.2) +
        (A q - B q - C q + D q) * (pm (e q.1) * pm (e q.2))) := by
    intro e
    have h1 : φ ((4 : ℝ) • dsum f (swapAt e p).1 (swapAt e p).2) =
        ∑ q ∈ Finset.univ.offDiag, 4 * φ (f q.1 q.2 ((swapAt e p).1 q.1, (swapAt e p).2 q.2)) := by
      simp only [dsum, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
    have h2 : φ (ssum f p.1 p.2) = ∑ q ∈ Finset.univ.offDiag, (A q + B q + C q + D q) := by
      simp only [ssum, dsum, map_add, map_sum, Finset.sum_add_distrib, A, B, C, D]
    show φ ((4 : ℝ) • dsum f (swapAt e p).1 (swapAt e p).2) - φ (ssum f p.1 p.2) = _
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [swapAt_apply f e p q.1 q.2]
    have hφ : φ (if e q.1 then (if e q.2 then f q.1 q.2 (p.1 q.1, p.2 q.2)
          else f q.1 q.2 (p.1 q.1, p.1 q.2))
        else (if e q.2 then f q.1 q.2 (p.2 q.1, p.2 q.2) else f q.1 q.2 (p.2 q.1, p.1 q.2))) =
        if e q.1 then (if e q.2 then A q else B q) else (if e q.2 then C q else D q) := by
      split_ifs <;> rfl
    rw [hφ]
    exact four_mul_swap_eq (e q.1) (e q.2) (A q) (B q) (C q) (D q)
  have hdeg : DegLe 2 ξ := by
    rw [show ξ = fun e => ∑ q ∈ Finset.univ.offDiag,
      ((A q + B q - C q - D q) * pm (e q.1) + (A q - B q + C q - D q) * pm (e q.2) +
        (A q - B q - C q + D q) * (pm (e q.1) * pm (e q.2))) from funext hξ]
    refine DegLe.sum _ _ fun q hq => ?_
    have hne : q.1 ≠ q.2 := (Finset.mem_offDiag.1 hq).2.2
    exact (((degLe_pm q.1).mono.const_mul _).add ((degLe_pm q.2).mono.const_mul _)).add
      ((degLe_pm_mul_pm hne).const_mul _)
  have hsum : ∑ e, ξ e = 0 := by
    simp only [hξ]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hne : q.1 ≠ q.2 := (Finset.mem_offDiag.1 hq).2.2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_pm, sum_pm, sum_pm_mul_pm hne]
    ring
  refine (card_le_card_nonneg ξ hdeg hsum).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card fun e he => ?_)) (by norm_num))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  have he' : φ (ssum f p.1 p.2) ≤ φ ((4 : ℝ) • dsum f (swapAt e p).1 (swapAt e p).2) := by
    have h0 : 0 ≤ φ ((4 : ℝ) • dsum f (swapAt e p).1 (swapAt e p).2) - φ (ssum f p.1 p.2) := he
    linarith
  linarith [hφle ((4 : ℝ) • dsum f (swapAt e p).1 (swapAt e p).2)]

end Chaos

section Measure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*} [MeasurableSpace S] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

omit [DecidableEq ι] [NormedSpace ℝ E] in
lemma measurable_dsum (f : ι → ι → S × S → E) (hf : ∀ y z, Measurable (f y z)) {β : Type*}
    [MeasurableSpace β] {u v : β → ι → S} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun b => dsum f (u b) (v b) := by
  unfold dsum
  refine Finset.measurable_sum _ fun q _ => ?_
  exact (hf q.1 q.2).comp (((measurable_pi_apply q.1).comp hu).prodMk
    ((measurable_pi_apply q.2).comp hv))

omit [DecidableEq ι] [NormedSpace ℝ E] in
lemma measurable_ssum (f : ι → ι → S × S → E) (hf : ∀ y z, Measurable (f y z)) :
    Measurable fun p : (ι → S) × (ι → S) => ssum f p.1 p.2 := by
  unfold ssum
  exact (((measurable_dsum f hf measurable_fst measurable_snd).add
    (measurable_dsum f hf measurable_fst measurable_fst)).add
    (measurable_dsum f hf measurable_snd measurable_snd)).add
    (measurable_dsum f hf measurable_snd measurable_fst)

omit [Fintype ι] [DecidableEq ι] in
lemma swapAt_eq (e : ι → Bool) :
    swapAt (S := S) e = ⇑(MeasurableEquiv.arrowProdEquivProdArrow S S ι) ∘
      (fun (w : ι → S × S) (i : ι) => if e i = true then w i else (w i).swap) ∘
      ⇑(MeasurableEquiv.arrowProdEquivProdArrow S S ι).symm := by
  funext p
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · show (if e i = true then p.1 i else p.2 i) =
      (if e i = true then ((p.1 i, p.2 i) : S × S) else (p.1 i, p.2 i).swap).1
    split_ifs <;> rfl
  · show (if e i = true then p.2 i else p.1 i) =
      (if e i = true then ((p.1 i, p.2 i) : S × S) else (p.1 i, p.2 i).swap).2
    split_ifs <;> rfl

omit [DecidableEq ι] in
/-- Each swap preserves the law `μ ⊗ μ` of two independent copies of an independent family
(`dPMS94`, proof of Theorem 1: `(Z, Z̃)` has the law of `(X, X')`). -/
theorem measurePreserving_swapAt (ν : ι → Measure S) [∀ i, IsProbabilityMeasure (ν i)]
    (e : ι → Bool) :
    MeasurePreserving (swapAt e) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  have hΦ := measurePreserving_arrowProdEquivProdArrow S S ι ν ν
  have hg : MeasurePreserving (fun (w : ι → S × S) (i : ι) => if e i = true then w i else (w i).swap)
      (Measure.pi fun i => (ν i).prod (ν i)) (Measure.pi fun i => (ν i).prod (ν i)) :=
    measurePreserving_pi (fun i => (ν i).prod (ν i)) (fun i => (ν i).prod (ν i))
      (f := fun i (z : S × S) => if e i = true then z else z.swap) fun i => by
        show MeasurePreserving (fun z : S × S => if e i = true then z else z.swap) _ _
        by_cases h : e i = true
        · have hid : (fun z : S × S => if e i = true then z else z.swap) = id :=
            funext fun z => ite_eq_left h
          rw [hid]
          exact MeasurePreserving.id _
        · have hsw : (fun z : S × S => if e i = true then z else z.swap) = Prod.swap :=
            funext fun z => ite_eq_right h
          rw [hsw]
          exact Measure.measurePreserving_swap
  rw [swapAt_eq]
  exact hΦ.comp (hg.comp (MeasurePreserving.symm _ hΦ))

/-- **The random swap step** (`dPMS94`, proof of Theorem 1, with `dPMS95` Proposition 1):
`P(‖ssum‖ > r) ≤ 324 P(‖4 D(x, y)‖ > r)`, when every swap preserves `μ ⊗ μ`. -/
theorem prob_ssum_le (μ : Measure (ι → S)) [IsProbabilityMeasure μ]
    (hsw : ∀ e, MeasurePreserving (swapAt e) (μ.prod μ) (μ.prod μ))
    (f : ι → ι → S × S → E) (hf : ∀ y z, Measurable (f y z)) (r : ℝ) :
    (μ.prod μ).real {p | r < ‖ssum f p.1 p.2‖} ≤
      324 * (μ.prod μ).real {p | r < ‖(4 : ℝ) • dsum f p.1 p.2‖} := by
  have hAs : MeasurableSet {p : (ι → S) × (ι → S) | r < ‖(4 : ℝ) • dsum f p.1 p.2‖} :=
    ((measurable_dsum f hf measurable_fst measurable_snd).const_smul (4 : ℝ)).norm
      measurableSet_Ioi
  have hBs : MeasurableSet {p : (ι → S) × (ι → S) | r < ‖ssum f p.1 p.2‖} :=
    (measurable_ssum f hf).norm measurableSet_Ioi
  have hAe : ∀ e : ι → Bool, MeasurableSet
      (swapAt e ⁻¹' {p : (ι → S) × (ι → S) | r < ‖(4 : ℝ) • dsum f p.1 p.2‖}) :=
    fun e => (hsw e).measurable hAs
  have hNpos : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.2 Fintype.card_pos
  have hpt : ∀ p : (ι → S) × (ι → S),
      (Fintype.card (ι → Bool) : ℝ) * {p : (ι → S) × (ι → S) | r < ‖ssum f p.1 p.2‖}.indicator (1 : (ι → S) × (ι → S) → ℝ) p ≤
        324 * ∑ e : ι → Bool, (swapAt e ⁻¹'
          {p : (ι → S) × (ι → S) | r < ‖(4 : ℝ) • dsum f p.1 p.2‖}).indicator (1 : (ι → S) × (ι → S) → ℝ) p := by
    intro p
    have hcount : ∑ e : ι → Bool, (swapAt e ⁻¹'
        {p : (ι → S) × (ι → S) | r < ‖(4 : ℝ) • dsum f p.1 p.2‖}).indicator (1 : (ι → S) × (ι → S) → ℝ) p =
        ((Finset.univ.filter fun e =>
          r < ‖(4 : ℝ) • dsum f (swapAt e p).1 (swapAt e p).2‖).card : ℝ) := by
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : r < ‖(4 : ℝ) • dsum f (swapAt e p).1 (swapAt e p).2‖
      · rw [Set.indicator_of_mem (show p ∈ swapAt e ⁻¹'
          {p : (ι → S) × (ι → S) | r < ‖(4 : ℝ) • dsum f p.1 p.2‖} from h), ite_eq_left h,
          Pi.one_apply]
      · rw [Set.indicator_of_notMem (show p ∉ swapAt e ⁻¹'
          {p : (ι → S) × (ι → S) | r < ‖(4 : ℝ) • dsum f p.1 p.2‖} from h), ite_eq_right h]
    rw [hcount]
    by_cases hp : r < ‖ssum f p.1 p.2‖
    · rw [Set.indicator_of_mem (show p ∈ {p : (ι → S) × (ι → S) | r < ‖ssum f p.1 p.2‖} from hp),
        Pi.one_apply, mul_one]
      exact card_le_card_swap f p r hp
    · rw [Set.indicator_of_notMem
        (show p ∉ {p : (ι → S) × (ι → S) | r < ‖ssum f p.1 p.2‖} from hp), mul_zero]
      positivity
  have hBint : Integrable ({p : (ι → S) × (ι → S) | r < ‖ssum f p.1 p.2‖}.indicator
      (1 : (ι → S) × (ι → S) → ℝ)) (μ.prod μ) := (integrable_const (1 : ℝ)).indicator hBs
  have hAint : ∀ e : ι → Bool, Integrable ((swapAt e ⁻¹'
      {p : (ι → S) × (ι → S) | r < ‖(4 : ℝ) • dsum f p.1 p.2‖}).indicator
        (1 : (ι → S) × (ι → S) → ℝ)) (μ.prod μ) :=
    fun e => (integrable_const (1 : ℝ)).indicator (hAe e)
  have hint := integral_mono (μ := μ.prod μ) (hBint.const_mul (Fintype.card (ι → Bool) : ℝ))
    ((integrable_finsetSum Finset.univ fun e _ => hAint e).const_mul 324) hpt
  rw [integral_const_mul, integral_indicator_one hBs, integral_const_mul,
    integral_finsetSum Finset.univ fun e _ => hAint e] at hint
  have hpres : ∀ e : ι → Bool, ∫ p, (swapAt e ⁻¹'
      {p : (ι → S) × (ι → S) | r < ‖(4 : ℝ) • dsum f p.1 p.2‖}).indicator (1 : (ι → S) × (ι → S) → ℝ) p ∂(μ.prod μ) =
      (μ.prod μ).real {p : (ι → S) × (ι → S) | r < ‖(4 : ℝ) • dsum f p.1 p.2‖} := fun e => by
    rw [integral_indicator_one (hAe e)]
    exact (hsw e).measureReal_preimage hAs.nullMeasurableSet
  simp only [hpres, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hint
  have h2 : (Fintype.card (ι → Bool) : ℝ) * (μ.prod μ).real {p | r < ‖ssum f p.1 p.2‖} ≤
      (Fintype.card (ι → Bool) : ℝ) *
        (324 * (μ.prod μ).real {p | r < ‖(4 : ℝ) • dsum f p.1 p.2‖}) := by
    linarith
  exact le_of_mul_le_mul_left h2 hNpos

/-- **`dPMS94` Lemma 1**: for independent identically distributed `Z, Z'`,
`P(‖Z‖ > t) ≤ 3 P(‖Z + Z'‖ > 2t/3)`, from `2Z = (Z + Z') + (Z + Z'') − (Z' + Z'')` with a third
copy `Z''`. -/
theorem prob_le_three {α : Type*} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
    (g : α → E) (hg : Measurable g) (t : ℝ) :
    m.real {a | t < ‖g a‖} ≤ 3 * (m.prod m).real {p | 2 * t / 3 < ‖g p.1 + g p.2‖} := by
  have hA : MeasurableSet {p : α × α | 2 * t / 3 < ‖g p.1 + g p.2‖} :=
    ((hg.comp measurable_fst).add (hg.comp measurable_snd)).norm measurableSet_Ioi
  have h12 : MeasurePreserving (Prod.fst : (α × α) × α → α × α) ((m.prod m).prod m) (m.prod m) :=
    measurePreserving_fst
  have h13 : MeasurePreserving (Prod.map Prod.fst id : (α × α) × α → α × α) ((m.prod m).prod m)
      (m.prod m) :=
    (measurePreserving_fst (μ := m) (ν := m)).prod (MeasurePreserving.id m)
  have h23 : MeasurePreserving (Prod.map Prod.snd id : (α × α) × α → α × α) ((m.prod m).prod m)
      (m.prod m) :=
    (measurePreserving_snd (μ := m) (ν := m)).prod (MeasurePreserving.id m)
  have h1 : MeasurePreserving (fun p : (α × α) × α => p.1.1) ((m.prod m).prod m) m :=
    (measurePreserving_fst (μ := m) (ν := m)).comp h12
  have hsub : (fun p : (α × α) × α => p.1.1) ⁻¹' {a | t < ‖g a‖} ⊆
      (Prod.fst ⁻¹' {p : α × α | 2 * t / 3 < ‖g p.1 + g p.2‖} ∪
        Prod.map Prod.fst id ⁻¹' {p : α × α | 2 * t / 3 < ‖g p.1 + g p.2‖}) ∪
        Prod.map Prod.snd id ⁻¹' {p : α × α | 2 * t / 3 < ‖g p.1 + g p.2‖} := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Prod.map_fst, Prod.map_snd,
      id_eq] at hp ⊢
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have key : (g p.1.1 + g p.1.2) + (g p.1.1 + g p.2) - (g p.1.2 + g p.2) = (2 : ℝ) • g p.1.1 := by
      rw [two_smul]
      abel
    have hn : ‖(2 : ℝ) • g p.1.1‖ = 2 * ‖g p.1.1‖ := by
      rw [norm_smul, Real.norm_two]
    have htri : ‖(g p.1.1 + g p.1.2) + (g p.1.1 + g p.2) - (g p.1.2 + g p.2)‖ ≤
        ‖g p.1.1 + g p.1.2‖ + ‖g p.1.1 + g p.2‖ + ‖g p.1.2 + g p.2‖ :=
      (norm_sub_le _ _).trans (by linarith [norm_add_le (g p.1.1 + g p.1.2) (g p.1.1 + g p.2)])
    rw [key, hn] at htri
    linarith
  calc m.real {a | t < ‖g a‖}
      = ((m.prod m).prod m).real ((fun p : (α × α) × α => p.1.1) ⁻¹' {a | t < ‖g a‖}) :=
        (h1.measureReal_preimage (hg.norm measurableSet_Ioi).nullMeasurableSet).symm
    _ ≤ ((m.prod m).prod m).real ((Prod.fst ⁻¹' {p : α × α | 2 * t / 3 < ‖g p.1 + g p.2‖} ∪
        Prod.map Prod.fst id ⁻¹' {p : α × α | 2 * t / 3 < ‖g p.1 + g p.2‖}) ∪
        Prod.map Prod.snd id ⁻¹' {p : α × α | 2 * t / 3 < ‖g p.1 + g p.2‖}) :=
        measureReal_mono hsub
    _ ≤ ((m.prod m).prod m).real (Prod.fst ⁻¹' {p : α × α | 2 * t / 3 < ‖g p.1 + g p.2‖}) +
        ((m.prod m).prod m).real
          (Prod.map Prod.fst id ⁻¹' {p : α × α | 2 * t / 3 < ‖g p.1 + g p.2‖}) +
        ((m.prod m).prod m).real
          (Prod.map Prod.snd id ⁻¹' {p : α × α | 2 * t / 3 < ‖g p.1 + g p.2‖}) :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ = 3 * (m.prod m).real {p | 2 * t / 3 < ‖g p.1 + g p.2‖} := by
        rw [h12.measureReal_preimage hA.nullMeasurableSet,
          h13.measureReal_preimage hA.nullMeasurableSet,
          h23.measureReal_preimage hA.nullMeasurableSet]
        ring

/-- **Decoupling at degree two on the product space** (`dPMS94`, Theorem 1 for `k = 2`):
`P(‖D(x,x)‖ > t) ≤ 978 P(978 ‖D(x,y)‖ > t)` for two independent copies `x, y` with law `μ`, when
every swap preserves `μ ⊗ μ`. -/
theorem decouple_core (μ : Measure (ι → S)) [IsProbabilityMeasure μ]
    (hsw : ∀ e, MeasurePreserving (swapAt e) (μ.prod μ) (μ.prod μ))
    (f : ι → ι → S × S → E) (hf : ∀ y z, Measurable (f y z)) (t : ℝ) :
    μ.real {x | t < ‖dsum f x x‖} ≤
      978 * (μ.prod μ).real {p | t < 978 * ‖dsum f p.1 p.2‖} := by
  have hD : Measurable fun p : (ι → S) × (ι → S) => dsum f p.1 p.2 :=
    measurable_dsum f hf measurable_fst measurable_snd
  have h1 : μ.real {x | t < ‖dsum f x x‖} ≤
      3 * (μ.prod μ).real {p | 2 * t / 3 < ‖dsum f p.1 p.1 + dsum f p.2 p.2‖} :=
    prob_le_three μ (fun x => dsum f x x) (measurable_dsum f hf measurable_id' measurable_id') t
  have hsub : {p : (ι → S) × (ι → S) | 2 * t / 3 < ‖dsum f p.1 p.1 + dsum f p.2 p.2‖} ⊆
      ({p | t / 3 < ‖ssum f p.1 p.2‖} ∪ {p | t / 6 < ‖dsum f p.1 p.2‖}) ∪
        {p | t / 6 < ‖dsum f p.2 p.1‖} := by
    intro p hp
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have key : dsum f p.1 p.1 + dsum f p.2 p.2 =
        ssum f p.1 p.2 - dsum f p.1 p.2 - dsum f p.2 p.1 := by
      simp only [ssum]
      abel
    have htri : ‖ssum f p.1 p.2 - dsum f p.1 p.2 - dsum f p.2 p.1‖ ≤
        ‖ssum f p.1 p.2‖ + ‖dsum f p.1 p.2‖ + ‖dsum f p.2 p.1‖ :=
      (norm_sub_le _ _).trans (by linarith [norm_sub_le (ssum f p.1 p.2) (dsum f p.1 p.2)])
    rw [key] at hp
    linarith
  have hA : (μ.prod μ).real {p | 2 * t / 3 < ‖dsum f p.1 p.1 + dsum f p.2 p.2‖} ≤
      (μ.prod μ).real {p | t / 3 < ‖ssum f p.1 p.2‖} +
        (μ.prod μ).real {p | t / 6 < ‖dsum f p.1 p.2‖} +
        (μ.prod μ).real {p | t / 6 < ‖dsum f p.2 p.1‖} :=
    (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  have h3 : (μ.prod μ).real {p | t / 3 < ‖ssum f p.1 p.2‖} ≤
      324 * (μ.prod μ).real {p | t / 3 < ‖(4 : ℝ) • dsum f p.1 p.2‖} :=
    prob_ssum_le μ hsw f hf (t / 3)
  have h4 : (μ.prod μ).real {p | t / 6 < ‖dsum f p.2 p.1‖} =
      (μ.prod μ).real {p | t / 6 < ‖dsum f p.1 p.2‖} :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).measureReal_preimage
      (s := {p : (ι → S) × (ι → S) | t / 6 < ‖dsum f p.1 p.2‖})
      (hD.norm measurableSet_Ioi).nullMeasurableSet
  have hm1 : (μ.prod μ).real {p | t / 3 < ‖(4 : ℝ) • dsum f p.1 p.2‖} ≤
      (μ.prod μ).real {p | t < 978 * ‖dsum f p.1 p.2‖} := by
    refine measureReal_mono fun p hp => ?_
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_ofNat] at hp ⊢
    linarith [norm_nonneg (dsum f p.1 p.2)]
  have hm2 : (μ.prod μ).real {p | t / 6 < ‖dsum f p.1 p.2‖} ≤
      (μ.prod μ).real {p | t < 978 * ‖dsum f p.1 p.2‖} := by
    refine measureReal_mono fun p hp => ?_
    simp only [Set.mem_ofPred_eq] at hp ⊢
    linarith [norm_nonneg (dsum f p.1 p.2)]
  linarith

end Measure

end

end QAlgLib.MATCONC3
