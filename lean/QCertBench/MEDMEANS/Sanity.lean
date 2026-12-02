import QCertBench.MEDMEANS.Statement

/-!
# MEDMEANS: sanity checks

Not part of the proof. These show that the hypotheses of the claims can hold together, and that the
definitions mean what HKP say:

* `iIndepFun_const`, `variance_const_zero`, `hyps`: on a one-point space every family of constant
  variables is independent. So a constant `X` with `NK` constant samples satisfies every hypothesis
  of `MedianOfMeans` and `MedianOfMeansIID` together, for all `K`, all `N ≥ 1`, `σ = 0` and every
  `ε > 0`.
* `isMedian_one`, `momFar_one`: for `K = 1` the median is the single group mean, so the estimator is the
  plain sample mean and `momFar` is the event of `GroupChebyshev`.
* `groupMean_const`, `momFar_const`: for a constant variable `c` and `K ≥ 1`, every group mean is `c`, its
  only median is `c`, and the failure event is empty for every `ε > 0`.
-/

namespace QCertBench.MEDMEANS.Sanity

open MeasureTheory ProbabilityTheory QCertBench.MEDIAN QCertBench.MEDMEANS

universe u

/-- On a one-point space, constant variables are independent. -/
theorem iIndepFun_const {ι : Type*} (c : ι → ℝ) :
    iIndepFun (fun i (_ : PUnit.{u + 1}) => c i) (Measure.dirac PUnit.unit) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i => measurable_const]
  show Measure.map (fun _ => c) _ = _
  simp only [Measure.map_const, measure_univ, one_smul]
  exact (Measure.infinitePi_dirac c).symm

/-- A constant has variance `0`. -/
theorem variance_const_zero (c : ℝ) :
    variance (fun _ : PUnit.{u + 1} => c) (Measure.dirac PUnit.unit) = 0 := by
  have h := variance_const_add (μ := Measure.dirac PUnit.unit) (X := fun _ : PUnit.{u + 1} => (0 : ℝ))
    aestronglyMeasurable_const c
  simpa using h

/-- **The hypotheses hold together**: a constant variable `X = c` on a one-point space, with all `NK`
samples equal to `c`, satisfies every hypothesis of `MedianOfMeans` and `MedianOfMeansIID` with
`σ = 0`, for all `K`, all `N ≥ 1` and every `ε > 0`. -/
theorem hyps (c ε : ℝ) (hε : 0 < ε) (N K : ℕ) (hN : 0 < N) :
    let P := Measure.dirac PUnit.unit
    let X : PUnit.{u + 1} → ℝ := fun _ => c
    let Y : Fin K → Fin N → PUnit.{u + 1} → ℝ := fun _ _ _ => c
    0 < ε ∧ 0 < N ∧ 34 * (0 : ℝ) ^ 2 / ε ^ 2 ≤ N ∧ MemLp X 2 P ∧ variance X P ≤ (0 : ℝ) ^ 2 ∧
      (∀ k j, Measurable (Y k j)) ∧ (∀ k, iIndepFun (Y k) P) ∧ (∀ k j, IdentDistrib (Y k j) X P P) ∧
      iIndepFun (fun k => groupMean (Y k)) P ∧
      iIndepFun (fun p : Fin K × Fin N => Y p.1 p.2) P := by
  intro P X Y
  refine ⟨hε, hN, by simp, memLp_const c, by rw [variance_const_zero]; simp,
    fun _ _ => measurable_const, fun k => iIndepFun_const (fun _ => c), fun _ _ => ?_, ?_,
    iIndepFun_const (fun _ => c)⟩
  · exact IdentDistrib.refl aemeasurable_const
  · exact iIndepFun_const (fun k => groupMean (Y k) PUnit.unit)

/-- With one group, a median is the group mean itself. -/
theorem isMedian_one (x : Fin 1 → ℝ) (m : ℝ) : IsMedian x m ↔ m = x 0 := by
  have hc : ∀ p : Fin 1 → Prop, [DecidablePred p] →
      (Finset.univ.filter p).card = if p 0 then 1 else 0 := by
    intro p _
    rw [Finset.card_filter, Fin.sum_univ_one]
  unfold IsMedian
  rw [hc, hc]
  constructor
  · rintro ⟨h1, h2⟩
    split_ifs at h1 h2 with ha hb <;> first | omega | linarith
  · rintro rfl
    simp

/-- **`K = 1`**: the failure event is that of the plain sample mean, the event `GroupChebyshev`
bounds. -/
theorem momFar_one {Ω : Type*} {N : ℕ} (Y : Fin 1 → Fin N → Ω → ℝ) (μ ε : ℝ) :
    momFar Y μ ε = {ω | ε ≤ |groupMean (Y 0) ω - μ|} := by
  ext ω
  simp only [momFar, Set.mem_setOf_eq, isMedian_one]
  constructor
  · rintro ⟨m, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, rfl, h⟩

/-- The mean of `N ≥ 1` copies of a constant is that constant. -/
theorem groupMean_const {Ω : Type*} {N : ℕ} (hN : 0 < N) (c : ℝ) (ω : Ω) :
    groupMean (fun (_ : Fin N) (_ : Ω) => c) ω = c := by
  simp only [groupMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **A constant variable**: with `K ≥ 1` groups of `N ≥ 1` samples all equal to `c`, the failure event
is empty for every `ε > 0`. -/
theorem momFar_const {Ω : Type*} {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (c ε : ℝ) (hε : 0 < ε) :
    momFar (fun (_ : Fin K) (_ : Fin N) (_ : Ω) => c) c ε = ∅ := by
  ext ω
  simp only [momFar, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro m hm
  simp only [groupMean_const hN] at hm
  obtain ⟨h1, h2⟩ := hm
  have hle : c ≤ m := by
    by_contra h
    have : (Finset.univ.filter fun _ : Fin K => c ≤ m) = ∅ := by
      simp [h]
    rw [this] at h1
    simp at h1
    omega
  have hge : m ≤ c := by
    by_contra h
    have : (Finset.univ.filter fun _ : Fin K => m ≤ c) = ∅ := by
      simp [h]
    rw [this] at h2
    simp at h2
    omega
  rw [le_antisymm hge hle, sub_self, abs_zero]
  exact not_le.mpr hε

end QCertBench.MEDMEANS.Sanity
