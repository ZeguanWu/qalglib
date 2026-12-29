import QAlgLib.MATCONC.Dilation

/-!
# MATCONC: the rectangular matrix Rademacher series, and Hoeffding for Rademacher sums (main theorem)

`statement : Statement` proves parts (a) and (b) of library block `matconc`. Part (b) is in
`QAlgLib.MATCONC.Rademacher`. Part (a) follows `Tro12` (arXiv:1004.4389v7), §4.2: Corollary 4.2 is
Theorem 4.1 for the dilated series `∑_ℓ γ_ℓ 𝒮(B_ℓ) = 𝒮(∑_ℓ γ_ℓ B_ℓ)`, and Theorem 4.1 is Corollary 3.7
with `g(θ) = θ²/2` at `θ = t/σ²`.

`prob_norm_ge_le` is part (a) with any `v > 0`, `v ≥ σ²`, in place of `σ²`. It is outside the frozen
statement, for users that know only an upper bound on `σ²` (YZZ26 Eqs. (34)–(38)).
-/

namespace QAlgLib.MATCONC

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

universe u₁ u₂ u₃ u₄

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
  [Fintype ι] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **`Tro12` Corollary 3.7** for the dilated Rademacher series: for `v ≥ σ²` and every `θ ≥ 0`,
`Pr{‖∑_ℓ γ_ℓ B_ℓ‖ ≥ t} ≤ (d₁ + d₂) e^{θ²v/2 − θt}`. -/
theorem prob_norm_ge_le_exp [Nonempty m] (B : ι → Matrix m n ℂ) {γ : ι → Ω → ℝ}
    (h : IsRademacherFamily P γ) {v : ℝ} (hv : varianceParam B ≤ v) (t : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    P.real {ω | t ≤ ‖∑ ℓ, γ ℓ ω • B ℓ‖} ≤
      ((Fintype.card m : ℝ) + Fintype.card n) * Real.exp (θ ^ 2 * v / 2 - θ * t) := by
  classical
  have h1 := h.prob_le_laplace (fun x => ‖∑ ℓ, x ℓ • B ℓ‖) t hθ
  have h2 : ∀ σ : ι → Bool, Real.exp (θ * ‖∑ ℓ, pm (σ ℓ) • B ℓ‖) ≤
      trExp ((θ : ℂ) • ∑ ℓ, ((pm (σ ℓ) : ℝ) : ℂ) • dil (B ℓ)) := by
    intro σ
    have h3 := exp_norm_le_trExp (∑ ℓ, pm (σ ℓ) • B ℓ) hθ
    rwa [dil_sum, Finset.sum_congr rfl fun ℓ _ => dil_real_smul (pm (σ ℓ)) (B ℓ)] at h3
  have h4 : ∑ σ : ι → Bool, Real.exp (θ * ‖∑ ℓ, pm (σ ℓ) • B ℓ‖) ≤
      (Fintype.card (ι → Bool) : ℝ) * (Fintype.card (m ⊕ n) * Real.exp (θ ^ 2 * v / 2)) :=
    (Finset.sum_le_sum fun σ _ => h2 σ).trans
      (sum_trExp_series_le (fun ℓ => isHermitian_dil (B ℓ)) (psd_sum_dil_sq B hv) θ)
  have hc : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.2 Fintype.card_pos
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  calc (Fintype.card (ι → Bool) : ℝ)⁻¹ *
        (Real.exp (-(θ * t)) * ∑ σ : ι → Bool, Real.exp (θ * ‖∑ ℓ, pm (σ ℓ) • B ℓ‖))
      ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ * (Real.exp (-(θ * t)) *
          ((Fintype.card (ι → Bool) : ℝ) * (Fintype.card (m ⊕ n) * Real.exp (θ ^ 2 * v / 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)
          (inv_nonneg.2 hc.le)
    _ = ((Fintype.card m : ℝ) + Fintype.card n) * Real.exp (θ ^ 2 * v / 2 - θ * t) := by
        rw [Fintype.card_sum, sub_eq_add_neg, Real.exp_add, Nat.cast_add]
        field_simp

/-- **YZZ26 Lemma II.4 with an upper bound `v > 0` on `σ²`**: for every `t ≥ 0`,
`Pr{‖∑_ℓ γ_ℓ B_ℓ‖ ≥ t} ≤ (d₁ + d₂) exp(−t²/(2v))`. The choice is `θ = t/v` (`Tro12`, proof of
Theorem 4.1). -/
theorem prob_norm_ge_le [Nonempty m] (B : ι → Matrix m n ℂ) {γ : ι → Ω → ℝ}
    (h : IsRademacherFamily P γ) {v : ℝ} (hv : varianceParam B ≤ v) (hv0 : 0 < v) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ ℓ, γ ℓ ω • B ℓ‖} ≤
      ((Fintype.card m : ℝ) + Fintype.card n) * Real.exp (-(t ^ 2 / (2 * v))) := by
  have h1 := prob_norm_ge_le_exp B h hv t (div_nonneg ht hv0.le)
  have e : (t / v) ^ 2 * v / 2 - t / v * t = -(t ^ 2 / (2 * v)) := by
    field_simp
    ring
  rwa [e] at h1

end

/-- **Part (a)**: YZZ26 Lemma II.4 (`Tro12` Corollary 4.2, Rademacher case). -/
theorem lemmaII4 : LemmaII4.{u₁, u₂, u₃, u₄} := by
  intro Ω _ P _ ι _ m _ _ _ n _ _ _ B γ h t ht
  have h0 : 0 ≤ varianceParam B := (norm_nonneg _).trans (le_max_left _ _)
  rcases h0.eq_or_lt with hz | hpos
  · have h1 : P.real {ω | t ≤ ‖∑ ℓ, γ ℓ ω • B ℓ‖} ≤ 1 := measureReal_le_one
    have h2 : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos (α := m)
    have h3 : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
    rw [← hz, mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one]
    linarith
  · exact prob_norm_ge_le B h le_rfl hpos ht

/-- **The target**: parts (a) and (b) of block `matconc`. -/
theorem statement : Statement.{u₁, u₂, u₃, u₄} := ⟨lemmaII4, rademacherHoeffding⟩

end

end QAlgLib.MATCONC
