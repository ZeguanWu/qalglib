import QCertBench.ADVGEN.Step
import QCertBench.ADVGEN.Final

/-!
# ADVGEN: the main theorem

* `denominatorPos`: an adversary matrix `Γ ≠ 0` has `max_i ‖Γ ∘ D_i‖ > 0`, and the entries of `Γ` are at
  most that maximum (`norm_entry_le_maskedMax`).
* `advIsMax`: `ADV^±` is a maximum when `f` is not constant. Scaling `Γ` so that `max_i ‖Γ ∘ D_i‖ ≤ 1`
  keeps the ratio, and the set of such adversary matrices is compact (its entries are at most `1`).
* `pointwise_core`: the source's "The theorem clearly follows from these three claims" (p. 7), with the
  source's step from `Γ` to `-Γ`.
* `statement : Statement`.
-/

namespace QCertBench.ADVGEN

open Matrix Finset QCertBench.HELSTROM QCertBench.ADVPOS
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

/-! ## Entries and the denominator -/

section Entries

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An entry of a matrix is at most its spectral norm. -/
lemma norm_entry_le (M : Matrix I I ℂ) (x y : I) : ‖M x y‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single y (1 : ℂ))
  have h2 := PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ WithLp.ofLp (EuclideanSpace.single y (1 : ℂ)))) x
  have hs : WithLp.ofLp (EuclideanSpace.single y (1 : ℂ)) = Pi.single y 1 := by
    ext v
    simp [Pi.single_apply]
  have h3 : (M *ᵥ WithLp.ofLp (EuclideanSpace.single y (1 : ℂ))) x = M x y := by
    rw [hs, Matrix.mulVec_single_one]
    rfl
  have h4 : ‖(EuclideanSpace.single y (1 : ℂ) : EuclideanSpace ℂ I)‖ = 1 := by simp
  rw [h4, mul_one] at h
  have h5 : ‖M x y‖ ≤ ‖WithLp.toLp 2 (M *ᵥ WithLp.ofLp (EuclideanSpace.single y (1 : ℂ)))‖ := by
    rw [← h3]
    exact h2
  exact h5.trans h

end Entries

section Adversary

variable {P L α : Type*} [Fintype P] [DecidableEq L] {S : Finset (P → L)}

omit [Fintype P] [DecidableEq L] in
lemma exists_ne_of_ne {x y : S} (h : x ≠ y) : ∃ i, x.1 i ≠ y.1 i := by
  by_contra hne
  push Not at hne
  exact h (Subtype.ext (funext hne))

lemma maskedMax_nonneg (Γ : Matrix S S ℂ) : 0 ≤ maskedMax Γ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

lemma norm_masked_le (Γ : Matrix S S ℂ) (i : P) : ‖Γ ⊙ diffMask S i‖ ≤ maskedMax Γ :=
  le_ciSup (f := fun i => ‖Γ ⊙ diffMask S i‖) (Set.finite_range _).bddAbove i

/-- An entry that survives in `Γ ∘ D_i` for some `i`. -/
lemma norm_entry_le_of_ne (Γ : Matrix S S ℂ) {x y : S} (h : x ≠ y) {c : ℝ}
    (hc : ∀ i, ‖Γ ⊙ diffMask S i‖ ≤ c) : ‖Γ x y‖ ≤ c := by
  obtain ⟨i, hi⟩ := exists_ne_of_ne h
  have h1 : (Γ ⊙ diffMask S i) x y = Γ x y := by
    simp [Matrix.hadamard_apply, diffMask, hi]
  rw [← h1]
  exact (norm_entry_le _ x y).trans (hc i)

/-- The entries of an adversary matrix are at most `c` if all `‖Γ ∘ D_i‖` are. -/
lemma norm_entry_le_of_adversary {f : S → α} {Γ : Matrix S S ℂ} (hΓ : IsAdversaryMatrix f Γ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ i, ‖Γ ⊙ diffMask S i‖ ≤ c) (x y : S) : ‖Γ x y‖ ≤ c := by
  by_cases hf : f x = f y
  · rw [hΓ.2 x y hf, norm_zero]
    exact hc0
  · exact norm_entry_le_of_ne Γ (fun h => hf (by rw [h])) hc

omit [Fintype P] [DecidableEq L] in
lemma exists_entry_ne_zero {Γ : Matrix S S ℂ} (h : Γ ≠ 0) : ∃ x y, Γ x y ≠ 0 := by
  by_contra hne
  push Not at hne
  exact h (Matrix.ext hne)

/-- `HLS07` Definitions 1–2: the denominator vanishes only at `Γ = 0`. -/
theorem denominatorPos {f : S → α} {Γ : Matrix S S ℂ} (hΓ : IsAdversaryMatrix f Γ) (h : Γ ≠ 0) :
    0 < maskedMax Γ := by
  obtain ⟨x, y, hxy⟩ := exists_entry_ne_zero h
  have h1 := norm_entry_le_of_adversary hΓ (maskedMax_nonneg Γ) (norm_masked_le Γ) x y
  exact (norm_pos_iff.2 hxy).trans_le h1

omit [Fintype P] [DecidableEq L] in
lemma exists_ne_of_adversary {f : S → α} {Γ : Matrix S S ℂ} (hΓ : IsAdversaryMatrix f Γ) (h : Γ ≠ 0) :
    ∃ x y, f x ≠ f y := by
  obtain ⟨x, y, hxy⟩ := exists_entry_ne_zero h
  exact ⟨x, y, fun hf => hxy (hΓ.2 x y hf)⟩

omit [Fintype P] in
lemma hadamard_neg (Γ : Matrix S S ℂ) (i : P) :
    (-Γ) ⊙ diffMask S i = -(Γ ⊙ diffMask S i) := by
  ext x y
  simp [Matrix.hadamard_apply]

lemma maskedMax_neg (Γ : Matrix S S ℂ) : maskedMax (-Γ) = maskedMax Γ := by
  simp only [maskedMax, hadamard_neg, norm_neg]

omit [Fintype P] [DecidableEq L] in
lemma isAdversary_neg {f : S → α} {Γ : Matrix S S ℂ} (hΓ : IsAdversaryMatrix f Γ) :
    IsAdversaryMatrix f (-Γ) :=
  ⟨hΓ.1.neg, fun x y h => by rw [Matrix.neg_apply, hΓ.2 x y h, neg_zero]⟩

/-! ## `ADV^±` is a maximum -/

/-- The adversary matrices with all `‖Γ ∘ D_i‖ ≤ 1`. -/
def unitBall (f : S → α) : Set (Matrix S S ℂ) :=
  {Γ | IsAdversaryMatrix f Γ ∧ ∀ i, ‖Γ ⊙ diffMask S i‖ ≤ 1}

lemma isCompact_unitBall (f : S → α) : IsCompact (unitBall f) := by
  have hbox : IsCompact (Set.univ.pi fun _ : S => Set.univ.pi fun _ : S =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset hbox ?_ ?_
  · have hc1 : IsClosed {Γ : Matrix S S ℂ | Γᴴ = Γ} :=
      isClosed_eq continuous_id.matrix_conjTranspose continuous_id
    have hc2 : ∀ x y : S, IsClosed {Γ : Matrix S S ℂ | f x = f y → Γ x y = 0} := by
      intro x y
      by_cases h : f x = f y
      · simp only [h, true_imp_iff]
        exact isClosed_eq (continuous_id.matrix_elem x y) continuous_const
      · simp [h]
    have hc3 : ∀ i : P, IsClosed {Γ : Matrix S S ℂ | ‖Γ ⊙ diffMask S i‖ ≤ 1} := by
      intro i
      refine isClosed_le (continuous_norm.comp ?_) continuous_const
      exact continuous_matrix fun x y => (continuous_id.matrix_elem x y).mul continuous_const
    have hset : unitBall f = {Γ : Matrix S S ℂ | Γᴴ = Γ} ∩
        ((⋂ x : S, ⋂ y : S, {Γ : Matrix S S ℂ | f x = f y → Γ x y = 0}) ∩
          ⋂ i : P, {Γ : Matrix S S ℂ | ‖Γ ⊙ diffMask S i‖ ≤ 1}) := by
      ext Γ
      simp only [unitBall, IsAdversaryMatrix, Matrix.IsHermitian, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_iInter]
      tauto
    rw [hset]
    exact hc1.inter ((isClosed_iInter fun x => isClosed_iInter fun y => hc2 x y).inter
      (isClosed_iInter hc3))
  · intro Γ hΓ x _ y _
    exact mem_closedBall_zero_iff.2 (norm_entry_le_of_adversary hΓ.1 zero_le_one hΓ.2 x y)

/-- Scaling `Γ` by `1 / max_i ‖Γ ∘ D_i‖` puts it in `unitBall` and makes its norm the ratio. -/
lemma scale_mem {f : S → α} {Γ : Matrix S S ℂ} (hΓ : IsAdversaryMatrix f Γ) (h : Γ ≠ 0) :
    (((maskedMax Γ)⁻¹ : ℝ) : ℂ) • Γ ∈ unitBall f ∧
      ‖(((maskedMax Γ)⁻¹ : ℝ) : ℂ) • Γ‖ = advRatio Γ := by
  have hm := denominatorPos hΓ h
  have hinv : 0 ≤ (maskedMax Γ)⁻¹ := (inv_pos.2 hm).le
  refine ⟨⟨⟨?_, fun x y hf => ?_⟩, fun i => ?_⟩, ?_⟩
  · ext x y
    have := congrFun (congrFun hΓ.1 x) y
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal] at this ⊢
    rw [this]
  · rw [Matrix.smul_apply, hΓ.2 x y hf, smul_zero]
  · rw [Matrix.smul_hadamard, norm_smul, Complex.norm_real, Real.norm_of_nonneg hinv]
    calc (maskedMax Γ)⁻¹ * ‖Γ ⊙ diffMask S i‖ ≤ (maskedMax Γ)⁻¹ * maskedMax Γ :=
          mul_le_mul_of_nonneg_left (norm_masked_le Γ i) hinv
      _ = 1 := inv_mul_cancel₀ hm.ne'
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hinv, advRatio, div_eq_inv_mul]

/-- **`HLS07` Definition 2 is a maximum.** -/
theorem advIsMax (f : S → α) (hne : ∃ x y, f x ≠ f y) :
    IsGreatest (advPMRatios f) (advPM f) ∧ 0 < advPM f := by
  classical
  obtain ⟨x₀, y₀, hxy⟩ := hne
  -- A non-zero adversary matrix.
  set Γ₀ : Matrix S S ℂ := Matrix.of fun x y => if f x = f y then 0 else 1 with hΓ₀
  have hΓ₀adv : IsAdversaryMatrix f Γ₀ := by
    refine ⟨?_, fun x y h => by simp [hΓ₀, h]⟩
    ext x y
    simp only [Matrix.conjTranspose_apply, hΓ₀, Matrix.of_apply, eq_comm (a := f y)]
    split_ifs <;> simp
  have hΓ₀ne : Γ₀ ≠ 0 := by
    intro h
    have := congrFun (congrFun h x₀) y₀
    simp [hΓ₀, hxy] at this
  -- The maximum of the norm on the unit ball.
  have hmem0 : (0 : Matrix S S ℂ) ∈ unitBall f := by
    refine ⟨⟨Matrix.isHermitian_zero, fun _ _ _ => rfl⟩, fun i => ?_⟩
    have h0 : (0 : Matrix S S ℂ) ⊙ diffMask S i = 0 := by
      ext x y
      simp [Matrix.hadamard_apply]
    rw [h0, norm_zero]
    exact zero_le_one
  obtain ⟨Γs, hs, hmax⟩ := (isCompact_unitBall f).exists_isMaxOn ⟨0, hmem0⟩
    continuous_norm.continuousOn
  have hle : ∀ Γ, IsAdversaryMatrix f Γ → Γ ≠ 0 → advRatio Γ ≤ ‖Γs‖ := by
    intro Γ hΓ h
    obtain ⟨h1, h2⟩ := scale_mem hΓ h
    rw [← h2]
    exact hmax h1
  have hratio0 : 0 < advRatio Γ₀ :=
    div_pos (norm_pos_iff.2 hΓ₀ne) (denominatorPos hΓ₀adv hΓ₀ne)
  have hsnorm : 0 < ‖Γs‖ := hratio0.trans_le (hle Γ₀ hΓ₀adv hΓ₀ne)
  have hsne : Γs ≠ 0 := norm_pos_iff.1 hsnorm
  have hm := denominatorPos hs.1 hsne
  have hm1 : maskedMax Γs ≤ 1 := Real.iSup_le hs.2 zero_le_one
  have hsratio : ‖Γs‖ ≤ advRatio Γs := by
    rw [advRatio, le_div_iff₀ hm]
    calc ‖Γs‖ * maskedMax Γs ≤ ‖Γs‖ * 1 := mul_le_mul_of_nonneg_left hm1 (norm_nonneg _)
      _ = ‖Γs‖ := mul_one _
  have hgreat : IsGreatest (advPMRatios f) (advRatio Γs) := by
    refine ⟨⟨Γs, hs.1, hsne, rfl⟩, ?_⟩
    rintro r ⟨Γ, hΓ, h, rfl⟩
    exact (hle Γ hΓ h).trans hsratio
  rw [advPM, hgreat.csSup_eq]
  exact ⟨hgreat, hsnorm.trans_le hsratio⟩

/-- A constant `f` has no admissible `Γ ≠ 0`, so its value is `0`. -/
lemma advPM_of_const {f : S → α} (hne : ¬ ∃ x y, f x ≠ f y) : advPM f = 0 := by
  have hempty : advPMRatios f = ∅ := by
    ext r
    simp only [advPMRatios, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨Γ, hΓ, h, -⟩
    exact hne (exists_ne_of_adversary hΓ h)
  rw [advPM, hempty, Real.sSup_empty]

/-- From the bound for every `Γ` to the bound for `ADV^±`. -/
lemma bound_of_pointwise {f : S → α} {c : ℝ} {T : ℕ}
    (hp : ∀ Γ : Matrix S S ℂ, IsAdversaryMatrix f Γ → c * ‖Γ‖ ≤ T * maskedMax Γ) :
    c * advPM f ≤ T := by
  by_cases hne : ∃ x y, f x ≠ f y
  · obtain ⟨⟨Γ, hΓ, h, hr⟩, -⟩ := (advIsMax f hne).1
    rw [hr, advRatio, ← mul_div_assoc, div_le_iff₀ (denominatorPos hΓ h)]
    exact hp Γ hΓ
  · rw [advPM_of_const hne, mul_zero]
    exact Nat.cast_nonneg _

/-- **`HLS07`, p. 3**: "the maximization is taken over a larger set". -/
theorem advPos_le_advPM (f : S → α) : advPos f ≤ advPM f := by
  have hnn : 0 ≤ advPM f := by
    refine Real.sSup_nonneg ?_
    rintro r ⟨Γ, -, -, rfl⟩
    exact div_nonneg (norm_nonneg _) (maskedMax_nonneg Γ)
  refine Real.sSup_le ?_ hnn
  rintro r ⟨Γ, hΓ, -, h, rfl⟩
  exact (advIsMax f (exists_ne_of_adversary hΓ h)).1.2 ⟨Γ, hΓ, h, rfl⟩

/-! ## The three claims give the theorem -/

/-- **`HLS07`, p. 7**: "The theorem clearly follows from these three claims", for one `Γ` with its
eigenvector. With `W^T ≤ C ‖Γ‖`, the difference `(1 - C)‖Γ‖ ≤ W⁰ - W^T` is at most `T · 2 max_i ‖Γ ∘ D_i‖`. -/
lemma core_of_eigenvector {W : Type*} [Fintype W] [DecidableEq W] {A : Algorithm W}
    {Q : S → Matrix W W ℂ} {C : ℝ} {Γ : Matrix S S ℂ} {δ : S → ℂ}
    (hstep : ∀ t < A.queries, progress A Q Γ δ t - progress A Q Γ δ (t + 1) ≤ 2 * maskedMax Γ)
    (hend : progress A Q Γ δ A.queries ≤ C * ‖Γ‖) (hδ : ∑ x, ‖δ x‖ ^ 2 = 1)
    (hv : Γ *ᵥ δ = (‖Γ‖ : ℂ) • δ) :
    (1 - C) / 2 * ‖Γ‖ ≤ A.queries * maskedMax Γ := by
  have hz := progress_zero A Q hδ hv
  have ht := telescope (fun t => progress A Q Γ δ t) A.queries (2 * maskedMax Γ) hstep
  simp only [hz] at ht
  have e1 : (A.queries : ℝ) * (2 * maskedMax Γ) = 2 * (A.queries * maskedMax Γ) := by ring
  have e2 : (1 - C) / 2 * ‖Γ‖ = (‖Γ‖ - C * ‖Γ‖) / 2 := by ring
  rw [e2]
  linarith

/-- **`HLS07`, p. 7**: `Γ` and `-Γ` have the same adversary value, so one of them has the top eigenvalue
`‖Γ‖`. -/
theorem pointwise_core {f : S → α} {W : Type*} [Fintype W] [DecidableEq W] {A : Algorithm W}
    {Q : S → Matrix W W ℂ} {C : ℝ}
    (hstep : ∀ (Γ : Matrix S S ℂ) (δ : S → ℂ), Γ.IsHermitian → ∑ x, ‖δ x‖ ^ 2 = 1 →
      ∀ t < A.queries, progress A Q Γ δ t - progress A Q Γ δ (t + 1) ≤ 2 * maskedMax Γ)
    (hend : ∀ (Γ : Matrix S S ℂ) (δ : S → ℂ), IsAdversaryMatrix f Γ → ∑ x, ‖δ x‖ ^ 2 = 1 →
      progress A Q Γ δ A.queries ≤ C * ‖Γ‖)
    {Γ : Matrix S S ℂ} (hΓ : IsAdversaryMatrix f Γ) :
    (1 - C) / 2 * ‖Γ‖ ≤ A.queries * maskedMax Γ := by
  by_cases h0 : Γ = 0
  · subst h0
    rw [norm_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (maskedMax_nonneg _)
  have : Nonempty S := by
    obtain ⟨x, -, -⟩ := exists_entry_ne_zero h0
    exact ⟨x⟩
  obtain ⟨δ, hδ, hv | hv⟩ := topEigenvector hΓ.1
  · exact core_of_eigenvector (hstep Γ δ hΓ.1 hδ) (hend Γ δ hΓ hδ) hδ hv
  · have hneg := isAdversary_neg hΓ
    have h := core_of_eigenvector (hstep (-Γ) δ hneg.1 hδ) (hend (-Γ) δ hneg hδ) hδ
      (by rw [norm_neg]; exact hv)
    rwa [norm_neg, maskedMax_neg] at h

end Adversary

/-! ## The claims of the statement -/

theorem topEigenvector_claim : TopEigenvector := by
  intro I _ _ _ Γ hΓ
  exact topEigenvector hΓ

theorem progressStart_claim : ProgressStart := by
  intro W I _ _ _ _ A Q Γ δ hδ hv
  exact progress_zero A Q hδ hv

/-- `(1 - C)/2` for the source's general `C` is `advGenConstant`. -/
lemma constant_gen (ε : ℝ) : (1 - (2 * √(ε * (1 - ε)) + 2 * ε)) / 2 = advGenConstant ε := by
  rw [advGenConstant]
  ring

lemma constant_bool (ε : ℝ) : (1 - 2 * √(ε * (1 - ε))) / 2 = advConstant ε := rfl

section Pointwise

variable {P Z α : Type} {q : ℕ} [NeZero q] [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
  [Fintype α] [DecidableEq α] {S : Finset (P → Fin q)} {f : S → α}
  {A : Algorithm (P × Fin q × Z)} {μ : α → Matrix (P × Fin q × Z) (P × Fin q × Z) ℂ} {ε : ℝ}

omit [Fintype α] [DecidableEq α] in
lemma step_phase (Γ : Matrix S S ℂ) (δ : S → ℂ) (hH : Γ.IsHermitian) (hδ : ∑ x, ‖δ x‖ ^ 2 = 1)
    (t : ℕ) (ht : t < A.queries) :
    progress A (fun x : S => rootPhaseQuery Z x.1) Γ δ t -
      progress A (fun x : S => rootPhaseQuery Z x.1) Γ δ (t + 1) ≤ 2 * maskedMax Γ :=
  (progressStep_claim P Z q S A Γ δ t hH hδ ht).1

omit [Fintype α] [DecidableEq α] in
lemma step_xor (Γ : Matrix S S ℂ) (δ : S → ℂ) (hH : Γ.IsHermitian) (hδ : ∑ x, ‖δ x‖ ^ 2 = 1)
    (t : ℕ) (ht : t < A.queries) :
    progress A (fun x : S => xorQuery Z x.1) Γ δ t -
      progress A (fun x : S => xorQuery Z x.1) Γ δ (t + 1) ≤ 2 * maskedMax Γ :=
  (progressStep_claim P Z q S A Γ δ t hH hδ ht).2

omit [NeZero q] [Fintype α] [DecidableEq α] in
lemma unitary_phase (x : S) : rootPhaseQuery Z x.1 ∈ Matrix.unitaryGroup (P × Fin q × Z) ℂ :=
  rootPhaseQuery_mem_unitaryGroup Z x.1

omit [Fintype α] [DecidableEq α] in
lemma unitary_xor (x : S) : xorQuery Z x.1 ∈ Matrix.unitaryGroup (P × Fin q × Z) ℂ :=
  xorQuery_mem_unitaryGroup Z x.1

/-- The bound for one `Γ`, with the source's general constant. -/
theorem pointwise_gen {Γ : Matrix S S ℂ} (hΓ : IsAdversaryMatrix f Γ) (hμ : IsProjective μ)
    (hε : ε ≤ 1 / 2)
    (hA : ComputesOn A (fun x : S => rootPhaseQuery Z x.1) μ f Set.univ ε ∨
      ComputesOn A (fun x : S => xorQuery Z x.1) μ f Set.univ ε) :
    advGenConstant ε * ‖Γ‖ ≤ A.queries * maskedMax Γ := by
  rw [← constant_gen]
  rcases hA with hA | hA
  · exact pointwise_core (f := f) (Q := fun x : S => rootPhaseQuery Z x.1) step_phase
      (fun Γ δ h hδ => progress_final_le unitary_phase hμ h.2 hδ hε hA) hΓ
  · exact pointwise_core (f := f) (Q := fun x : S => xorQuery Z x.1) step_xor
      (fun Γ δ h hδ => progress_final_le unitary_xor hμ h.2 hδ hε hA) hΓ

/-- The bound for one `Γ`, with the source's Boolean constant. -/
theorem pointwise_bool (hα : Fintype.card α = 2) {Γ : Matrix S S ℂ} (hΓ : IsAdversaryMatrix f Γ)
    (hμ : IsProjective μ) (hε : ε ≤ 1 / 2)
    (hA : ComputesOn A (fun x : S => rootPhaseQuery Z x.1) μ f Set.univ ε ∨
      ComputesOn A (fun x : S => xorQuery Z x.1) μ f Set.univ ε) :
    advConstant ε * ‖Γ‖ ≤ A.queries * maskedMax Γ := by
  rw [← constant_bool]
  rcases hA with hA | hA
  · exact pointwise_core (f := f) (Q := fun x : S => rootPhaseQuery Z x.1) step_phase
      (fun Γ δ h hδ => progress_final_le_boolean hα unitary_phase hμ h.2 hδ hε hA) hΓ
  · exact pointwise_core (f := f) (Q := fun x : S => xorQuery Z x.1) step_xor
      (fun Γ δ h hδ => progress_final_le_boolean hα unitary_xor hμ h.2 hδ hε hA) hΓ

end Pointwise

theorem pointwiseBound_claim : PointwiseBound := by
  intro P Z α q _ _ _ _ _ _ _ S f Γ A μ ε hΓ hμ _ hε hA
  exact pointwise_gen hΓ hμ hε hA

theorem pointwiseBoundBoolean_claim : PointwiseBoundBoolean := by
  intro P Z α q _ _ _ _ _ _ _ S f Γ A μ ε hα hΓ hμ _ hε hA
  exact pointwise_bool hα hΓ hμ hε hA

theorem denominatorPos_claim : DenominatorPos := by
  intro P L α _ _ S f Γ hΓ h
  exact denominatorPos hΓ h

theorem advIsMax_claim : AdvIsMax := by
  intro P L α _ _ S f hne
  exact advIsMax f hne

/-- **`HLS07` Theorem 2.** -/
theorem theorem2_claim : Theorem2 := by
  intro P Z α q _ _ _ _ _ _ _ S f A μ ε hμ _ hε hA
  exact ⟨bound_of_pointwise fun Γ hΓ => pointwise_gen hΓ hμ hε hA,
    fun hα => bound_of_pointwise fun Γ hΓ => pointwise_bool hα hΓ hμ hε hA⟩

theorem advLeAdvPM_claim : AdvLeAdvPM := by
  intro P L α _ _ S f
  exact advPos_le_advPM f

/-- The statement of item `ADVGEN`. -/
theorem statement : Statement :=
  ⟨topEigenvector_claim, progressStart_claim, progressStep_claim, progressEnd_claim,
    progressEndBoolean_claim, pointwiseBound_claim, pointwiseBoundBoolean_claim, denominatorPos_claim,
    advIsMax_claim, theorem2_claim, advLeAdvPM_claim⟩

end

end QCertBench.ADVGEN
