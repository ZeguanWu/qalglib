import QAlgLib.MATCONC.Statement
import QAlgLib.APPROXMONO.Coins

/-!
# MATCONC: sanity checks

* `isRademacherFamily_coins`: for every finite `ι`, the coordinates of `|ι|` independent fair coins are
  a family of independent Rademacher variables. So the hypotheses of both claims hold together, for
  every `B`, every real `u`, `s ≥ ∑ u_ℓ²` and every `t ≥ 0` (`hyps_lemmaII4`, `hyps_hoeffding`).
* `varianceParam_one_one`: for `1 × 1` matrices `B_ℓ = (u_ℓ)`, Eq. (10) gives `σ² = ∑_ℓ u_ℓ²`, the
  sum of squares of Hoeffding's inequality; then `d₁ + d₂ = 2`, so (11) is the block's form (b).
* `hoeffding_rhs`: at `s = 1/d` the right side of part (b) is `2 exp(−dt²/2)`, as in (20)–(21).
* `not_bound_of_isEmpty`: for `d₁ = d₂ = 0` and `t = 0` the inequality (11) is false, so `LemmaII4`
  needs nonempty matrices (reading choice R3).
-/

namespace QAlgLib.MATCONC

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- Independent fair coins, one for each `ℓ : ι` (the coin is item APPROXMONO's). -/
def coins (ι : Type*) [Fintype ι] : Measure (ι → Bool) := Measure.pi fun _ => APPROXMONO.coin

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (coins ι) := by
  unfold coins; infer_instance

/-- The value of a coin: `true ↦ 1`, `false ↦ −1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The coordinates of independent fair coins, read as `±1`, are independent Rademacher variables. -/
theorem isRademacherFamily_coins (ι : Type*) [Fintype ι] :
    IsRademacherFamily (coins ι) (fun (ℓ : ι) (ω : ι → Bool) => sgn (ω ℓ)) := by
  have heval : ∀ (ℓ : ι) (A : Set Bool), coins ι {ω | ω ℓ ∈ A} = APPROXMONO.coin A := by
    intro ℓ A
    exact (measurePreserving_eval (fun _ : ι => APPROXMONO.coin) ℓ).measure_preimage
      (MeasurableSet.of_discrete (s := A)).nullMeasurableSet
  refine ⟨fun ℓ => ?_, ?_, fun ℓ => ?_, fun ℓ => ?_⟩
  · exact (measurable_of_countable sgn).comp (measurable_pi_apply ℓ)
  · exact iIndepFun_pi (X := fun _ b => sgn b) fun _ => (measurable_of_countable _).aemeasurable
  · have : {ω : ι → Bool | sgn (ω ℓ) = 1} = {ω | ω ℓ ∈ ({true} : Set Bool)} := by
      ext ω; cases h : ω ℓ <;> norm_num [sgn, h]
    rw [Measure.real, this, heval]
    simp [APPROXMONO.coin, ENNReal.toReal_inv]
  · have : {ω : ι → Bool | sgn (ω ℓ) = -1} = {ω | ω ℓ ∈ ({false} : Set Bool)} := by
      ext ω; cases h : ω ℓ <;> norm_num [sgn, h]
    rw [Measure.real, this, heval]
    simp [APPROXMONO.coin, ENNReal.toReal_inv]

/-- The hypotheses of `LemmaII4` hold together, for every finite sequence of `d₁ × d₂` matrices. -/
theorem hyps_lemmaII4 (L d₁ d₂ : ℕ) (_ : 1 ≤ d₁) (_ : 1 ≤ d₂)
    (_B : Fin L → Matrix (Fin d₁) (Fin d₂) ℂ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (γ : Fin L → Ω → ℝ), IsRademacherFamily P γ ∧ Nonempty (Fin d₁) ∧ Nonempty (Fin d₂) :=
  ⟨Fin L → Bool, inferInstance, coins (Fin L), inferInstance, _, isRademacherFamily_coins (Fin L),
    ⟨⟨0, by omega⟩⟩, ⟨⟨0, by omega⟩⟩⟩

/-- The hypotheses of `RademacherHoeffding` hold together, for all real coefficients `u`. -/
theorem hyps_hoeffding (L : ℕ) (u : Fin L → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Fin L → Ω → ℝ), IsRademacherFamily P ξ ∧ ∃ s, ∑ ℓ, u ℓ ^ 2 ≤ s :=
  ⟨Fin L → Bool, inferInstance, coins (Fin L), inferInstance, _, isRademacherFamily_coins (Fin L),
    _, le_rfl⟩

/-- For `1 × 1` matrices `B_ℓ = (u_ℓ)`, Eq. (10) gives `σ² = ∑_ℓ u_ℓ²`. -/
theorem varianceParam_one_one {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    varianceParam (fun ℓ => ((u ℓ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) = ∑ ℓ, u ℓ ^ 2 := by
  have h0 : 0 ≤ ∑ ℓ, u ℓ ^ 2 := Finset.sum_nonneg fun ℓ _ => sq_nonneg _
  have h1 : ∑ ℓ, ((u ℓ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
      ((u ℓ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ =
        ((∑ ℓ, u ℓ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    push_cast
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, one_mul, Complex.star_def,
      Complex.conj_ofReal, sq]
  have h2 : ∑ ℓ, ((u ℓ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ *
      ((u ℓ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        ((∑ ℓ, u ℓ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    push_cast
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, one_mul, Complex.star_def,
      Complex.conj_ofReal, sq]
  rw [varianceParam, h1, h2, max_self, norm_smul, norm_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h0]

/-- At `s = 1/d` the right side of part (b) is the right side of YZZ26 Eqs. (20)–(21). -/
theorem hoeffding_rhs (d t : ℝ) :
    2 * Real.exp (-(t ^ 2 / (2 * (1 / d)))) = 2 * Real.exp (-(d * t ^ 2 / 2)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · congr 3
    field_simp

/-- For `d₁ = d₂ = 0` and `t = 0` the inequality (11) fails: the norm of the empty matrix is `0`, so
the probability is `1`, and the right side is `0`. -/
theorem not_bound_of_isEmpty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin 1 → Matrix (Fin 0) (Fin 0) ℂ) (γ : Fin 1 → Ω → ℝ) :
    ¬ P.real {ω | (0 : ℝ) ≤ ‖∑ ℓ, γ ℓ ω • B ℓ‖} ≤
      ((Fintype.card (Fin 0) : ℝ) + Fintype.card (Fin 0)) *
        Real.exp (-((0 : ℝ) ^ 2 / (2 * varianceParam B))) := by
  have : {ω | (0 : ℝ) ≤ ‖∑ ℓ, γ ℓ ω • B ℓ‖} = Set.univ := by
    ext ω; simp
  rw [this]
  simp

end

end QAlgLib.MATCONC
