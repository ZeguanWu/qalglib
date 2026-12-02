import QCertBench.QREJSAMP.Rot

/-!
# QREJSAMP: the Haar measure on `S` and averages over `F₂ⁿ × S`

ORR13 (arXiv:1103.2774v4), proof of Lemma 2 (pp. 6–7): "Let `μ` be the Haar measure on the set `S`
defined in Eq. (5)", `S = {u ∈ U(dn) : u|0̄⟩ = |0̄⟩}`, and `γ̄ = (1/2ⁿ) ∑_{y ∈ F₂ⁿ} ∫_S γ(y, v) dμ(v)`.

* `stab e`: the unitaries fixing `e`, a closed subgroup of the compact unitary group.
* `haarS e`: its Haar measure, a left-invariant probability measure.
* `avg μ f = (1/|Y|) ∑_y ∫ f(y, v) dμ(v)` and the facts used about it: linearity, monotonicity,
  constants, and invariance under `(y, v) ↦ (τ y, g v)`.

A finite averaging set cannot replace `μ` here (`items/QREJSAMP/ITEM.md`, "Proof route").
-/

namespace QCertBench.QREJSAMP

open MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-! ## The compact group `S` -/

theorem norm_unitary_le (U : unitary (E →L[ℂ] E)) : ‖(U : E →L[ℂ] E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [Unitary.norm_map, one_mul]

theorem isCompact_unitary : IsCompact (unitary (E →L[ℂ] E) : Set (E →L[ℂ] E)) := by
  apply Metric.isCompact_of_isClosed_isBounded isClosed_unitary
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun U hU => ?_⟩
  simpa using norm_unitary_le ⟨U, hU⟩

instance : CompactSpace (unitary (E →L[ℂ] E)) := isCompact_iff_compactSpace.1 isCompact_unitary

theorem unitary_mul_apply (U V : unitary (E →L[ℂ] E)) (x : E) :
    ((U * V : unitary (E →L[ℂ] E)) : E →L[ℂ] E) x = (U : E →L[ℂ] E) ((V : E →L[ℂ] E) x) := rfl

theorem unitary_inv_apply_apply (U : unitary (E →L[ℂ] E)) (x : E) :
    ((U⁻¹ : unitary (E →L[ℂ] E)) : E →L[ℂ] E) ((U : E →L[ℂ] E) x) = x := by
  rw [← unitary_mul_apply, inv_mul_cancel]
  rfl

/-- `S = {v ∈ U(E) : v e = e}`. -/
def stab (e : E) : Subgroup (unitary (E →L[ℂ] E)) where
  carrier := {v | (v : E →L[ℂ] E) e = e}
  mul_mem' := by
    intro a b ha hb
    change ((a * b : unitary (E →L[ℂ] E)) : E →L[ℂ] E) e = e
    rw [unitary_mul_apply, show (b : E →L[ℂ] E) e = e from hb, show (a : E →L[ℂ] E) e = e from ha]
  one_mem' := rfl
  inv_mem' := by
    intro a ha
    change ((a⁻¹ : unitary (E →L[ℂ] E)) : E →L[ℂ] E) e = e
    conv_lhs => rw [← show (a : E →L[ℂ] E) e = e from ha]
    exact unitary_inv_apply_apply a e

theorem mem_stab {e : E} {v : unitary (E →L[ℂ] E)} : v ∈ stab e ↔ (v : E →L[ℂ] E) e = e :=
  Iff.rfl

theorem isClosed_stab (e : E) : IsClosed ((stab e : Subgroup _) : Set (unitary (E →L[ℂ] E))) := by
  have : Continuous fun v : unitary (E →L[ℂ] E) => (v : E →L[ℂ] E) e :=
    (ContinuousLinearMap.apply ℂ E e).continuous.comp continuous_subtype_val
  exact isClosed_eq this continuous_const

instance (e : E) : CompactSpace (stab e) :=
  isCompact_iff_compactSpace.1 (isClosed_stab e).isCompact

instance (e : E) : MeasurableSpace (stab e) := borel _

instance (e : E) : BorelSpace (stab e) := ⟨rfl⟩

/-- The Haar measure on `S`, normalized. -/
def haarS (e : E) : Measure (stab e) := Measure.haarMeasure ⊤

instance (e : E) : IsProbabilityMeasure (haarS e) := ⟨by
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (stab e)))
  simpa [haarS] using this⟩

instance (e : E) : (haarS e).IsMulLeftInvariant := by
  unfold haarS
  infer_instance

theorem integrable_haarS {e : E} {f : stab e → ℝ} (hf : Continuous f) : Integrable f (haarS e) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-! ## Averages over `Y × S` -/

section Avg

variable {Y : Type*} [Fintype Y] [Nonempty Y] {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [IsProbabilityMeasure μ]

/-- `(1/|Y|) ∑_y ∫ f(y, x) dμ(x)`. -/
def avg (f : Y → X → ℝ) : ℝ := (Fintype.card Y : ℝ)⁻¹ * ∑ y, ∫ x, f y x ∂μ

variable {μ}

theorem avg_const (c : ℝ) : avg μ (fun (_ : Y) (_ : X) => c) = c := by
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [avg, integral_const, probReal_univ, one_smul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem avg_mono {f g : Y → X → ℝ} (hf : ∀ y, Integrable (f y) μ) (hg : ∀ y, Integrable (g y) μ)
    (h : ∀ y x, f y x ≤ g y x) : avg μ f ≤ avg μ g := by
  unfold avg
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
  exact integral_mono (hf y) (hg y) (h y)

theorem avg_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → Y → X → ℝ)
    (hf : ∀ i y, Integrable (f i y) μ) :
    avg μ (fun y x => ∑ i ∈ s, c i * f i y x) = ∑ i ∈ s, c i * avg μ (f i) := by
  unfold avg
  have h1 : ∀ y, ∫ x, ∑ i ∈ s, c i * f i y x ∂μ = ∑ i ∈ s, c i * ∫ x, f i y x ∂μ := by
    intro y
    rw [integral_finset_sum s fun i _ => (hf i y).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  ring

theorem avg_add {f g : Y → X → ℝ} (hf : ∀ y, Integrable (f y) μ) (hg : ∀ y, Integrable (g y) μ) :
    avg μ (fun y x => f y x + g y x) = avg μ f + avg μ g := by
  unfold avg
  simp_rw [integral_add (hf _) (hg _)]
  rw [Finset.sum_add_distrib, mul_add]

theorem avg_neg (f : Y → X → ℝ) : avg μ (fun y x => -f y x) = -avg μ f := by
  unfold avg
  simp_rw [integral_neg]
  rw [Finset.sum_neg_distrib, mul_neg]

/-- `|avg f| ≤ c` when `|f| ≤ c` everywhere. -/
theorem abs_avg_le {f : Y → X → ℝ} (hf : ∀ y, Integrable (f y) μ) {c : ℝ}
    (h : ∀ y x, |f y x| ≤ c) : |avg μ f| ≤ c := by
  have hc : ∀ _ : Y, Integrable (fun (_ : X) => c) μ := fun _ => integrable_const c
  rw [abs_le]
  constructor
  · have this : avg μ (fun (y : Y) (x : X) => -f y x) ≤ avg μ (fun (_ : Y) (_ : X) => c) :=
      avg_mono (fun (y : Y) => (hf y).neg) hc fun (y : Y) (x : X) => neg_le.2 (abs_le.1 (h y x)).1
    rw [avg_neg, avg_const] at this
    linarith
  · have := avg_mono (g := fun (_ : Y) (_ : X) => c) hf hc fun y x => le_of_abs_le (h y x)
    rwa [avg_const] at this

end Avg

/-- Invariance of the average under a permutation of `Y` and left multiplication on `S`. -/
theorem avg_shift {Y : Type*} [Fintype Y] {e : E} (f : Y → stab e → ℝ) (τ : Y ≃ Y)
    (g : stab e) : avg (haarS e) (fun y v => f (τ y) (g * v)) = avg (haarS e) f := by
  unfold avg
  congr 1
  simp_rw [integral_mul_left_eq_self (μ := haarS e) (f _) g]
  exact Equiv.sum_comp τ fun y => ∫ v, f y v ∂(haarS e)

end

end QCertBench.QREJSAMP
