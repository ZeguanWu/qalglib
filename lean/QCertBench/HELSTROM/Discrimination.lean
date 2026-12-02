import QCertBench.HELSTROM.Basic

/-!
# HELSTROM: TQI Theorem 3.4

The proof of TQI Theorem 3.4 (printed pp. 128–129), universe-polymorphic so that later items can
apply it directly:
* `outcomeProb_eq`, `probabilities_claim`: TQI (2.201);
* `successProb_eq`: TQI (3.14);
* `norm_diff_le_one`: `‖μ(0) − μ(1)‖ ≤ 1`, from Lemma 3.3;
* `successProb_le`: TQI (3.11), from (3.14), (3.15) and Hölder;
* `exists_projective_successProb_eq`: attainment, TQI (3.16)–(3.19), with the projection onto the
  positive eigenspaces of `X` given through the functional calculus.
-/

namespace QCertBench.HELSTROM

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **TQI (2.201).** `⟨μ(a), ρ⟩` is the nonnegative real number `p(a)`. -/
lemma outcomeProb_eq {α : Type*} [Fintype α] {μ : α → Matrix ι ι ℂ} {ρ : Matrix ι ι ℂ}
    (hμ : IsMeasurement μ) (hρ : IsDensity ρ) (a : α) :
    hsInner (μ a) ρ = (outcomeProb μ ρ a : ℂ) ∧ 0 ≤ outcomeProb μ ρ a := by
  have h := hsInner_nonneg (hμ.1 a) hρ.1
  have him : (hsInner (μ a) ρ).im = 0 := (Complex.nonneg_iff.1 h).2.symm
  refine ⟨Complex.ext (by simp [outcomeProb]) (by simp [him]), (Complex.nonneg_iff.1 h).1⟩

/-- **TQI (2.201).** The `p(a)` sum to `1`. -/
lemma sum_outcomeProb {α : Type*} [Fintype α] {μ : α → Matrix ι ι ℂ} {ρ : Matrix ι ι ℂ}
    (hμ : IsMeasurement μ) (hρ : IsDensity ρ) : ∑ a, outcomeProb μ ρ a = 1 := by
  have h : ∑ a, hsInner (μ a) ρ = 1 := by
    simp only [hsInner, ← trace_sum, ← Finset.sum_mul, fun a => (hμ.1 a).isHermitian.eq, hμ.2,
      one_mul, hρ.2]
  simpa [outcomeProb, ← Complex.re_sum] using congrArg Complex.re h

/-- **The claim `Probabilities`.** -/
theorem probabilities_claim : Probabilities := fun _ _ _ _ _ _ _ hμ hρ =>
  ⟨outcomeProb_eq hμ hρ, sum_outcomeProb hμ hρ⟩

/-- **TQI (3.14).** With `X = λρ₀ − (1 − λ)ρ₁`,
`λ⟨μ(0), ρ₀⟩ + (1 − λ)⟨μ(1), ρ₁⟩ = ½ + ½⟨μ(0) − μ(1), X⟩`. -/
lemma successProb_eq (lam : ℝ) {μ : Fin 2 → Matrix ι ι ℂ} {ρ₀ ρ₁ : Matrix ι ι ℂ}
    (hμ : IsMeasurement μ) (h₀ : IsDensity ρ₀) (h₁ : IsDensity ρ₁) :
    successProb lam μ ρ₀ ρ₁ =
      1 / 2 + 1 / 2 * (hsInner (μ 0 - μ 1) ((lam : ℂ) • ρ₀ - ((1 - lam : ℝ) : ℂ) • ρ₁)).re := by
  have hsum : μ 1 = 1 - μ 0 := by
    have := hμ.2
    rw [Fin.sum_univ_two] at this
    exact eq_sub_of_add_eq' this
  have hH0 : (μ 0)ᴴ = μ 0 := (hμ.1 0).isHermitian.eq
  have hH1 : (μ 1)ᴴ = μ 1 := (hμ.1 1).isHermitian.eq
  have ht : ∀ ρ : Matrix ι ι ℂ, IsDensity ρ → (trace (μ 1 * ρ)).re = 1 - (trace (μ 0 * ρ)).re := by
    intro ρ hρ
    rw [hsum, sub_mul, one_mul, trace_sub, hρ.2]
    simp
  have hDiff : hsInner (μ 0 - μ 1) ((lam : ℂ) • ρ₀ - ((1 - lam : ℝ) : ℂ) • ρ₁) =
      (lam : ℂ) * trace (μ 0 * ρ₀) - ((1 - lam : ℝ) : ℂ) * trace (μ 0 * ρ₁) -
        (lam : ℂ) * trace (μ 1 * ρ₀) + ((1 - lam : ℝ) : ℂ) * trace (μ 1 * ρ₁) := by
    rw [hsInner, conjTranspose_sub, hH0, hH1, sub_mul, mul_sub, mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
    simp only [trace_sub, trace_smul, smul_eq_mul]
    ring
  simp only [successProb, outcomeProb, hsInner, hH0, hH1]
  rw [← hsInner.eq_def, hDiff]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, ht ρ₀ h₀, ht ρ₁ h₁]
  ring

/-- `‖μ(0) − μ(1)‖ ≤ 1`: **TQI Lemma 3.3** with `u = (1, −1)` and `∑ μ(a) = 1`. -/
lemma norm_diff_le_one {μ : Fin 2 → Matrix ι ι ℂ} (hμ : IsMeasurement μ) : ‖μ 0 - μ 1‖ ≤ 1 := by
  have h := norm_sum_smul_le μ hμ.1 ![1, -1]
  have hu : ‖(![1, -1] : Fin 2 → ℂ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i <;> simp
  have hone : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  rw [hμ.2, Fin.sum_univ_two] at h
  have h2 : (![1, -1] : Fin 2 → ℂ) 0 • μ 0 + (![1, -1] : Fin 2 → ℂ) 1 • μ 1 = μ 0 - μ 1 := by
    simp [sub_eq_add_neg]
  rw [h2] at h
  exact h.trans ((mul_le_mul hu hone (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- **TQI (3.11)**, from (3.14), (3.15) and Hölder. No hypothesis on `lam` is needed. -/
theorem successProb_le (lam : ℝ) {μ : Fin 2 → Matrix ι ι ℂ} {ρ₀ ρ₁ : Matrix ι ι ℂ}
    (hμ : IsMeasurement μ) (h₀ : IsDensity ρ₀) (h₁ : IsDensity ρ₁) :
    successProb lam μ ρ₀ ρ₁ ≤
      1 / 2 + 1 / 2 * traceNorm ((lam : ℂ) • ρ₀ - ((1 - lam : ℝ) : ℂ) • ρ₁) := by
  rw [successProb_eq lam hμ h₀ h₁]
  have hX := traceNorm_nonneg ((lam : ℂ) • ρ₀ - ((1 - lam : ℝ) : ℂ) • ρ₁)
  have hle := (Complex.re_le_norm _).trans
    (norm_hsInner_le (μ 0 - μ 1) ((lam : ℂ) • ρ₀ - ((1 - lam : ℝ) : ℂ) • ρ₁))
  have := mul_le_of_le_one_left hX (norm_diff_le_one hμ)
  linarith

/-- The indicator of the positive reals, whose functional calculus on `X` is the projection onto
the positive eigenspaces, `Π_{im(P)}` of TQI (3.17). -/
private def posInd (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- **TQI (3.16)–(3.18).** For a Hermitian `X`, there is a projective measurement with
`⟨μ(0) − μ(1), X⟩ = ‖X‖₁`. -/
theorem exists_projective_inner_eq {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ∃ μ : Fin 2 → Matrix ι ι ℂ, IsProjective μ ∧ (hsInner (μ 0 - μ 1) X).re = traceNorm X := by
  have hsa : IsSelfAdjoint X := hX.isSelfAdjoint
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ X) := fun f =>
    (finite_real_spectrum (A := X)).continuousOn f
  set Pr : Matrix ι ι ℂ := cfc posInd X with hPr
  have hH : Prᴴ = Pr := by
    have : IsSelfAdjoint Pr := cfc_predicate posInd X
    rwa [IsSelfAdjoint, star_eq_conjTranspose] at this
  have hId : Pr * Pr = Pr := by
    rw [hPr, ← cfc_mul posInd posInd X (hc _) (hc _)]
    congr 1
    funext x
    by_cases h : 0 < x <;> simp [posInd, h]
  have hPos : Pr.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self Pr
    rwa [hH, hId] at this
  have hId' : (1 - Pr) * (1 - Pr) = 1 - Pr := by
    rw [mul_sub, sub_mul, sub_mul, hId]
    simp
  have hH' : (1 - Pr)ᴴ = 1 - Pr := by rw [conjTranspose_sub, conjTranspose_one, hH]
  have hPos' : (1 - Pr).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (1 - Pr)
    rwa [hH', hId'] at this
  refine ⟨![Pr, 1 - Pr], ⟨⟨fun a => ?_, ?_⟩, fun a => ?_⟩, ?_⟩
  · fin_cases a
    · exact hPos
    · exact hPos'
  · simp [Fin.sum_univ_two]
  · fin_cases a
    · exact hId
    · exact hId'
  · have hM : (![Pr, 1 - Pr] : Fin 2 → Matrix ι ι ℂ) 0 - (![Pr, 1 - Pr] : Fin 2 → Matrix ι ι ℂ) 1 =
        cfc (fun x : ℝ => 2 * posInd x - 1) X := by
      have h1 : cfc (fun x : ℝ => 2 * posInd x - 1) X = (2 : ℝ) • Pr - 1 := by
        rw [cfc_sub (fun x : ℝ => 2 * posInd x) (fun _ : ℝ => 1) X (hc _) (hc _),
          cfc_const_mul 2 posInd X (hc _), cfc_const_one ℝ X]
      rw [h1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, two_smul]
      abel
    have hAbs : cfc (fun x : ℝ => 2 * posInd x - 1) X * X = cfc (fun x : ℝ => |x|) X := by
      rw [show cfc (fun x : ℝ => 2 * posInd x - 1) X * X =
          cfc (fun x : ℝ => 2 * posInd x - 1) X * cfc (fun x : ℝ => x) X by rw [cfc_id' ℝ X],
        ← cfc_mul _ _ X (hc _) (hc _)]
      congr 1
      funext x
      by_cases h : 0 < x
      · simp [posInd, h, abs_of_pos h]
        ring
      · simp [posInd, h, abs_of_nonpos (not_lt.1 h)]
    have hMH : (cfc (fun x : ℝ => 2 * posInd x - 1) X)ᴴ = cfc (fun x : ℝ => 2 * posInd x - 1) X := by
      have : IsSelfAdjoint (cfc (fun x : ℝ => 2 * posInd x - 1) X) := cfc_predicate _ X
      rwa [IsSelfAdjoint, star_eq_conjTranspose] at this
    rw [hM, hsInner, hMH, hAbs, TRACEDIST.trace_cfc hX, traceNorm_of_isHermitian hX, Complex.re_sum]
    simp

/-- **TQI (3.19).** Equality in (3.11) for a projective measurement. -/
theorem exists_projective_successProb_eq (lam : ℝ) {ρ₀ ρ₁ : Matrix ι ι ℂ}
    (h₀ : IsDensity ρ₀) (h₁ : IsDensity ρ₁) :
    ∃ μ : Fin 2 → Matrix ι ι ℂ, IsProjective μ ∧
      successProb lam μ ρ₀ ρ₁ =
        1 / 2 + 1 / 2 * traceNorm ((lam : ℂ) • ρ₀ - ((1 - lam : ℝ) : ℂ) • ρ₁) := by
  have hX : ((lam : ℂ) • ρ₀ - ((1 - lam : ℝ) : ℂ) • ρ₁).IsHermitian := by
    refine IsHermitian.sub ?_ ?_
    · simp [IsHermitian, conjTranspose_smul, h₀.1.isHermitian.eq]
    · simp [IsHermitian, conjTranspose_smul, h₁.1.isHermitian.eq]
  obtain ⟨μ, hμ, h⟩ := exists_projective_inner_eq hX
  exact ⟨μ, hμ, by rw [successProb_eq lam hμ.1 h₀ h₁, h]⟩

/-- **The claim `HolevoHelstrom`: TQI Theorem 3.4.** -/
theorem holevoHelstrom_claim : HolevoHelstrom := fun _ _ _ _ _ lam h₀ h₁ _ _ =>
  ⟨fun _ hμ => successProb_le lam hμ h₀ h₁, exists_projective_successProb_eq lam h₀ h₁⟩

/-- `‖½ρ − ½σ‖₁ = ½‖ρ − σ‖₁`: TQI's value at `λ = ½` is the block's. -/
lemma half_value (ρ σ : Matrix ι ι ℂ) :
    1 / 2 + 1 / 2 * traceNorm (((1 / 2 : ℝ) : ℂ) • ρ - ((1 - 1 / 2 : ℝ) : ℂ) • σ) =
      1 / 2 + 1 / 4 * traceNorm (ρ - σ) := by
  have h : ((1 / 2 : ℝ) : ℂ) • ρ - ((1 - 1 / 2 : ℝ) : ℂ) • σ = ((1 / 2 : ℝ) : ℂ) • (ρ - σ) := by
    rw [smul_sub]
    norm_num
  rw [h, traceNorm_real_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- **The block's first sentence**, an upper bound (universe-polymorphic form). -/
theorem successProb_half_le {μ : Fin 2 → Matrix ι ι ℂ} {ρ σ : Matrix ι ι ℂ}
    (hμ : IsMeasurement μ) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    successProb (1 / 2) μ ρ σ ≤ 1 / 2 + 1 / 4 * traceNorm (ρ - σ) :=
  (successProb_le (1 / 2) hμ hρ hσ).trans_eq (half_value ρ σ)

/-- **The block's first sentence**, attainment (universe-polymorphic form). -/
theorem exists_projective_successProb_half_eq {ρ σ : Matrix ι ι ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) :
    ∃ μ : Fin 2 → Matrix ι ι ℂ, IsProjective μ ∧
      successProb (1 / 2) μ ρ σ = 1 / 2 + 1 / 4 * traceNorm (ρ - σ) := by
  obtain ⟨μ, hμ, h⟩ := exists_projective_successProb_eq (1 / 2) hρ hσ
  exact ⟨μ, hμ, h.trans (half_value ρ σ)⟩

/-- **The claim `EqualPriors`.** -/
theorem equalPriors_claim : EqualPriors := fun _ _ _ _ _ hρ hσ =>
  ⟨fun _ hμ => successProb_half_le hμ hρ hσ, exists_projective_successProb_half_eq hρ hσ,
    by rw [traceDist]; ring⟩

/-! ## Tensor powers -/

omit [Fintype ι] in
/-- **TQI (1.69).** The entries of `ρ^{⊗n}`. -/
lemma tensorPower_apply (ρ : Matrix ι ι ℂ) (n : ℕ) (x y : Fin n → ι) :
    tensorPower ρ n x y = ∏ i, ρ (x i) (y i) := by
  induction n with
  | zero =>
    rw [Subsingleton.elim x y]
    simp [tensorPower]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    show ρ (x 0) (y 0) * tensorPower ρ n (Fin.tail x) (Fin.tail y) = _
    rw [ih]
    rfl

/-- `ρ^{⊗n}` is a density operator. -/
lemma isDensity_tensorPower {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) (n : ℕ) :
    IsDensity (tensorPower ρ n) := by
  induction n with
  | zero =>
    refine ⟨PosSemidef.one, ?_⟩
    simp [tensorPower]
  | succ n ih =>
    have hK : (ρ ⊗ₖ tensorPower ρ n).PosSemidef := PosSemidef.kronecker hρ.1 ih.1
    refine ⟨hK.submatrix _, ?_⟩
    have hT : trace ((ρ ⊗ₖ tensorPower ρ n).submatrix (Fin.consEquiv fun _ => ι).symm
        (Fin.consEquiv fun _ => ι).symm) = trace (ρ ⊗ₖ tensorPower ρ n) :=
      Equiv.sum_comp (Fin.consEquiv fun _ => ι).symm fun p => (ρ ⊗ₖ tensorPower ρ n) p p
    show trace ((ρ ⊗ₖ tensorPower ρ n).submatrix (Fin.consEquiv fun _ => ι).symm
      (Fin.consEquiv fun _ => ι).symm) = 1
    rw [hT, trace_kronecker, hρ.2, ih.2, one_mul]

/-- **The claim `TensorPowers`.** -/
theorem tensorPowers_claim : TensorPowers := fun _ _ _ ρ n =>
  ⟨tensorPower_apply ρ n, fun hρ => isDensity_tensorPower hρ n⟩

/-- **The claim `NCopies`:** TQI Theorem 3.4 at `λ = ½` on the `n`-copy system. -/
theorem nCopies_claim : NCopies := fun _ _ _ _ _ n hρ hσ =>
  ⟨fun _ hμ => successProb_half_le hμ (isDensity_tensorPower hρ n)
      (isDensity_tensorPower hσ n),
    exists_projective_successProb_half_eq (isDensity_tensorPower hρ n) (isDensity_tensorPower hσ n)⟩

end

end QCertBench.HELSTROM
