import QCertBench.TORDERED.Lemmas
import QCertBench.HYBRID.Sanity

/-!
# TORDERED: sanity checks for the statement

Everything here is proved; nothing here is part of the statement.

1. **The norm is CSTWZ's spectral norm.** `‖A‖ = sup_{‖ψ‖=1} ‖Aψ‖`, as item `HYBRID` showed
   (`norm_eq_sSup_sphere`).
2. **The hypotheses can hold, for every continuous generator.**
   * `texp H s` solves `U' = HU` on every interval (`solvesOn_texp`), so the uniqueness clause of
     `ExistsUnique` is not vacuous.
   * The formula (11) solves `U' = HU + R` on every interval (`lemma1_hyps`).
   * `U = texp H 0` satisfies the hypotheses of `Lemma3` (`lemma3_hyps`).
   * `H(τ) = iA` with `A` Hermitian is continuous and anti-Hermitian (`corollary5_hyps`).
3. **Lemma 3 as printed is false** (issue TORD-2): on a nonzero space, `U ≡ 0` satisfies statement 2
   (with `H = 0`) but `U(0)` is not invertible (`lemma3_printed_false`). The statement adds
   "`U(0)` invertible".
4. **Claims excluded for lack of a readable proof, derived here as evidence for the issues.** They
   are not source theorems of this item; later items that use them must prove them (rule 4) and may
   reuse these proofs.
   * Lemma 3, direction 1 ⇒ 2 (TORD-1): an invertible `C¹` family is `exp_T(∫₀^τ H) U(0)` with
     `H = U'U⁻¹` (`lemma3_converse`).
   * Lemma 4.2 (TORD-3): for anti-Hermitian `H` on a nonzero space, `‖exp_T(∫_{t₁}^{t₂} H)‖ = 1`
     (`norm_texp_eq_one`); unitarity itself is the route lemma `star_texp_mul_texp`.
   * The second rule of (7) (TORD-5): `∂_{t₁} exp_T(∫_{t₁}^{t₂} H) = −exp_T(∫_{t₁}^{t₂} H) H(t₁)`
     (`hasDerivAt_texp_left`).
-/

namespace QCertBench.TORDERED

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H R : ℝ → Matrix ι ι ℂ}

/-- CSTWZ's spectral norm `sup_{‖ψ‖=1} ‖Aψ‖` is the norm used here (item `HYBRID`). -/
theorem norm_eq_sSup_sphere (A : Matrix ι ι ℂ) :
    ‖A‖ = sSup ((fun ψ => ‖toEuclideanLin A ψ‖) '' Metric.sphere (0 : EuclideanSpace ℂ ι) 1) :=
  QCertBench.HYBRID.norm_eq_sSup_sphere A

theorem solvesOn_texp (hH : Continuous H) (a b s : ℝ) : SolvesOn a b H 0 (texp H s) :=
  fun t _ => by simpa using (hasDerivAt_texp hH s t).hasDerivWithinAt

theorem lemma1_hyps (hH : Continuous H) (hR : Continuous R) (U₀ : Matrix ι ι ℂ) (a b : ℝ) :
    variationOfParameters H R U₀ 0 = U₀ ∧ SolvesOn a b H R (variationOfParameters H R U₀) :=
  ⟨variationOfParameters_zero hH hR U₀,
    fun t _ => (hasDerivAt_variationOfParameters hH hR U₀ t).hasDerivWithinAt⟩

theorem lemma3_hyps (hH : Continuous H) :
    IsUnit (texp H 0 0) ∧ ∀ τ, texp H 0 τ = texp H 0 τ * texp H 0 0 :=
  ⟨by rw [texp_self hH]; exact isUnit_one, fun τ => by rw [texp_self hH, Matrix.mul_one]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem corollary5_hyps {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Continuous (fun _ : ℝ => Complex.I • A) ∧
      ∀ τ : ℝ, ((fun _ : ℝ => Complex.I • A) τ)ᴴ = -((fun _ : ℝ => Complex.I • A) τ) := by
  refine ⟨continuous_const, fun _ => ?_⟩
  simp [conjTranspose_smul, hA.eq, Complex.conj_I]

/-- **Issue TORD-2.** CSTWZ's Lemma 3 as printed fails: `U ≡ 0` is `exp_T(∫₀^τ 0) U(0)` but is not
invertible. -/
theorem lemma3_printed_false [Nonempty ι] :
    ∃ U : ℝ → Matrix ι ι ℂ, (∃ H : ℝ → Matrix ι ι ℂ, Continuous H ∧
      ∀ τ, U τ = texp H 0 τ * U 0) ∧ ¬ IsUnit (U 0) :=
  ⟨fun _ => 0, ⟨fun _ => 0, continuous_const, fun τ => by simp⟩, not_isUnit_zero⟩

/-- **Issue TORD-1 (derivation).** Lemma 3, direction 1 ⇒ 2: an invertible `C¹` family `U` is
`exp_T(∫₀^τ H) U(0)` with the continuous `H = U'U⁻¹`. -/
theorem lemma3_converse {U : ℝ → Matrix ι ι ℂ} (hunit : ∀ τ, IsUnit (U τ))
    (hU : ContDiff ℝ 1 U) :
    ∃ H : ℝ → Matrix ι ι ℂ, Continuous H ∧ ∀ τ, U τ = texp H 0 τ * U 0 := by
  obtain ⟨hdiff, hcd⟩ := contDiff_one_iff_deriv.1 hU
  have hdet : ∀ τ, IsUnit (U τ).det := fun τ => (Matrix.isUnit_iff_isUnit_det _).1 (hunit τ)
  have hinv : Continuous fun τ => (U τ)⁻¹ := continuous_iff_continuousAt.2 fun τ =>
    (continuousAt_matrix_inv (U τ) (NormedRing.inverse_continuousAt (hdet τ).unit)).comp
      (hdiff.continuous.continuousAt)
  set H : ℝ → Matrix ι ι ℂ := fun τ => deriv U τ * (U τ)⁻¹
  have hH : Continuous H := hcd.mul hinv
  refine ⟨H, hH, fun τ => ?_⟩
  have hUd : ∀ τ, HasDerivAt U (H τ * U τ) τ := fun τ => by
    have h := (hdiff τ).hasDerivAt
    rwa [show H τ * U τ = deriv U τ by
      simp only [H]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdet τ), Matrix.mul_one]]
  have hWd : ∀ τ, HasDerivAt (fun τ => texp H 0 τ * U 0) (H τ * (texp H 0 τ * U 0)) τ :=
    fun τ => by simpa [Matrix.mul_assoc] using (hasDerivAt_texp hH 0 τ).mul_const (U 0)
  exact Linear.eqOn_of_solWithin (continuous_leftMul hH) ⟨min_le_left 0 τ, le_max_left 0 τ⟩
    (solWithin_of_hasDerivAt hUd) (solWithin_of_hasDerivAt hWd) (by simp [texp_self hH])
    ⟨min_le_right 0 τ, le_max_right 0 τ⟩

/-- **Issue TORD-3 (derivation).** Lemma 4.2: for anti-Hermitian `H` on a nonzero space,
`‖exp_T(∫_{t₁}^{t₂} H)‖ = 1`. -/
theorem norm_texp_eq_one [Nonempty ι] (hH : Continuous H) (hanti : ∀ τ, (H τ)ᴴ = -H τ)
    (t₁ t₂ : ℝ) : ‖texp H t₁ t₂‖ = 1 :=
  CStarRing.norm_of_mem_unitary (texp_mem_unitaryGroup hH hanti t₁ t₂)

/-- **Issue TORD-5 (derivation).** The second rule of CSTWZ (7):
`∂_{t₁} exp_T(∫_{t₁}^{t₂} H) = −exp_T(∫_{t₁}^{t₂} H) H(t₁)`. -/
theorem hasDerivAt_texp_left (hH : Continuous H) (s t : ℝ) :
    HasDerivAt (fun s => texp H s t) (-(texp H s t * H s)) s := by
  have h : (fun s => texp H s t) = fun s => texp H 0 t * adj H 0 s :=
    funext fun s => texp_eq hH 0 s t
  rw [h]
  have h' := ((adj_spec hH 0).2 s).const_mul (texp H 0 t)
  convert h' using 1
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← texp_eq hH 0 s t]

end QCertBench.TORDERED
