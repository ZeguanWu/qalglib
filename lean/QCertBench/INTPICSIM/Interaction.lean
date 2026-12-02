import QCertBench.INTPICSIM.Statement
import QCertBench.INTPIC.Main
import QCertBench.DYSONTRUNC.Main

/-!
# INTPICSIM: the segment Hamiltonian `H_I`

The hypotheses of item DYSONSIM's Theorem 3 for `H_I(s) = e^{iAs}Be^{−iAs}` on `[0, τ]`, for Hermitian `A`, `B`:
`H_I(s)` is Hermitian (`isHermitian_interactionH`); `H_I` is differentiable with `‖Ḣ_I(s)‖ ≤ 2‖A‖‖B‖`
(`hasDerivAt_interactionH`, `norm_deriv_le`), so it is `Regular` (`regular_interactionH`); `maxNorm = ‖B‖`
(item INTPIC's `normHI`); `avgDeriv ≤ 2‖A‖‖B‖`; so `mLower ≤ M` gives DYSONTRUNC's `MBound` (`mBound_of_le`).
Its evolution is item INTPIC's `interactionU` (`isEvolutionOn_interactionU`, by DYSONTRUNC's `agreesWithTexp`).
These are (21)'s facts `max_s ‖H_I(s)‖ ≤ ‖B‖` and `⟨‖Ḣ‖⟩ ≤ 2‖A‖‖B‖`.
-/

namespace QCertBench.INTPICSIM

open Matrix QCertBench.TORDERED QCertBench.DYSONTRUNC Set
open QCertBench.INTPIC (interactionH interactionU schr)
open MeasureTheory
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `e^{iAs}`, the left factor of `H_I(s)`. -/
local notation "E" A:max s:max => NormedSpace.exp ((Complex.I * ((s : ℝ) : ℂ)) • A)

/-- `(e^{iAs})† = e^{−iAs}` for Hermitian `A`. -/
lemma conjTranspose_expI {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : ℝ) :
    (E A s)ᴴ = schr A s := by
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hA.eq, schr]
  congr 2
  simp [Complex.conj_ofReal]

/-- `H_I(s)` is Hermitian. -/
lemma isHermitian_interactionH {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (s : ℝ) : (interactionH A B s).IsHermitian := by
  have h1 := conjTranspose_expI hA s
  have h2 : (schr A s)ᴴ = E A s := by rw [← h1, conjTranspose_conjTranspose]
  rw [Matrix.IsHermitian, interactionH, conjTranspose_mul, conjTranspose_mul, h1, h2, hB.eq,
    Matrix.mul_assoc]

/-- The derivative of `H_I`: `(iA)e^{iAs}Be^{−iAs} + e^{iAs}B(−iA)e^{−iAs}`. -/
lemma hasDerivAt_interactionH (A B : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (interactionH A B)
      ((Complex.I • A) * E A s * B * schr A s + E A s * B * (-(Complex.I • A) * schr A s)) s := by
  have h1 := ((INTPIC.hasDerivAt_expI A s).mul_const B).mul (INTPIC.hasDerivAt_schr A s)
  exact h1

/-- `‖Ḣ_I(s)‖ ≤ 2‖A‖‖B‖`. -/
lemma norm_deriv_le {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : ℝ) :
    ‖(Complex.I • A) * E A s * B * schr A s + E A s * B * (-(Complex.I • A) * schr A s)‖ ≤
      2 * ‖A‖ * ‖B‖ := by
  have hE := INTPIC.expI_mem_unitary hA s
  have hS := INTPIC.schr_mem_unitary hA s
  have hIA : ‖Complex.I • A‖ = ‖A‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have t1 : ‖(Complex.I • A) * E A s * B * schr A s‖ ≤ ‖A‖ * ‖B‖ := by
    rw [DISCADIAB.norm_mul_unitary hS, Matrix.mul_assoc]
    refine (norm_mul_le _ _).trans ?_
    rw [hIA, DISCADIAB.norm_unitary_mul hE]
  have t2 : ‖E A s * B * (-(Complex.I • A) * schr A s)‖ ≤ ‖A‖ * ‖B‖ := by
    rw [Matrix.mul_assoc, DISCADIAB.norm_unitary_mul hE]
    refine (norm_mul_le _ _).trans ?_
    rw [DISCADIAB.norm_mul_unitary hS, norm_neg, hIA, mul_comm]
  linarith [norm_add_le ((Complex.I • A) * E A s * B * schr A s)
    (E A s * B * (-(Complex.I • A) * schr A s))]

/-- On `[0, τ]`, `τ > 0`, the derivative within `[0, τ]` is the derivative. -/
lemma derivWithin_interactionH (A B : Matrix ι ι ℂ) {τ : ℝ} (hτ : 0 < τ) {s : ℝ}
    (hs : s ∈ Icc 0 τ) :
    derivWithin (interactionH A B) (Icc 0 τ) s =
      (Complex.I • A) * E A s * B * schr A s + E A s * B * (-(Complex.I • A) * schr A s) :=
  (hasDerivAt_interactionH A B s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hτ s hs)

/-- `‖derivWithin H_I [0, τ] s‖ ≤ 2‖A‖‖B‖` on `[0, τ]`. -/
lemma norm_derivWithin_le {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) {τ : ℝ} (hτ : 0 < τ) {s : ℝ}
    (hs : s ∈ Icc 0 τ) : ‖derivWithin (interactionH A B) (Icc 0 τ) s‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [derivWithin_interactionH A B hτ hs]
  exact norm_deriv_le hA s

/-- The continuous function `s ↦ ‖Ḣ_I(s)‖`. -/
lemma continuous_normDeriv (A B : Matrix ι ι ℂ) :
    Continuous fun s : ℝ =>
      ‖(Complex.I • A) * E A s * B * schr A s + E A s * B * (-(Complex.I • A) * schr A s)‖ := by
  have hE := INTPIC.continuous_expI A
  have hS := INTPIC.continuous_schr A
  exact (((continuous_const.mul hE).mul continuous_const).mul hS |>.add
    ((hE.mul continuous_const).mul (continuous_const.mul hS))).norm

/-- `H_I` is `Regular` on `[0, τ]`. -/
lemma regular_interactionH (A B : Matrix ι ι ℂ) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    Regular (interactionH A B) τ := by
  refine ⟨fun s _ => (hasDerivAt_interactionH A B s).differentiableAt.differentiableWithinAt, ?_⟩
  rcases hτ0.lt_or_eq with hτ | hτ
  · refine ((continuous_normDeriv A B).intervalIntegrable 0 τ).congr ?_
    rw [uIoc_of_le hτ.le]
    intro s hs
    simp only
    rw [derivWithin_interactionH A B hτ (Ioc_subset_Icc_self hs)]
  · rw [← hτ]

/-- `maxNorm H_I τ = ‖B‖` for `τ ≥ 0` (item INTPIC's `normHI`). -/
lemma maxNorm_interactionH {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {τ : ℝ} (hτ : 0 ≤ τ) : maxNorm (interactionH A B) τ = ‖B‖ := by
  have h : (fun s => ‖interactionH A B s‖) = fun _ => ‖B‖ :=
    funext fun s => ((INTPIC.statement ι).2.2.1 A B hA hB s).1
  rw [maxNorm, h, (nonempty_Icc.2 hτ).image_const, csSup_singleton]

/-- `avgDeriv H_I τ ≤ 2‖A‖‖B‖` (LW18 (21): `⟨‖Ḣ‖⟩ = ‖[A, B]‖ ≤ 2‖A‖‖B‖`). -/
lemma avgDeriv_interactionH_le {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) {τ : ℝ} (hτ : 0 ≤ τ) :
    avgDeriv (interactionH A B) τ ≤ 2 * ‖A‖ * ‖B‖ := by
  have hC : 0 ≤ 2 * ‖A‖ * ‖B‖ := by positivity
  rcases hτ.lt_or_eq with hτ' | hτ'
  · rw [avgDeriv]
    have hb : ∀ s ∈ Ι (0 : ℝ) τ, ‖‖derivWithin (interactionH A B) (Icc 0 τ) s‖‖ ≤ 2 * ‖A‖ * ‖B‖ := by
      intro s hs
      rw [uIoc_of_le hτ, mem_Ioc] at hs
      rw [norm_norm]
      exact norm_derivWithin_le hA hτ' ⟨hs.1.le, hs.2⟩
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos hτ'] at hint
    have hle := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hint)
    rw [one_div, inv_mul_le_iff₀ hτ']
    linarith
  · rw [← hτ', avgDeriv, intervalIntegral.integral_same, mul_zero]
    exact hC

/-- **DYSONTRUNC's `MBound` for `H_I`** from `mLower ≤ M`. -/
lemma mBound_of_le {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {αA αB τ ε : ℝ}
    {L M : ℕ} (hτ : 0 ≤ τ) (hε : 0 < ε) (hL : 0 < L) (hAn : ‖A‖ ≤ αA) (hBn : ‖B‖ ≤ αB)
    (hM : mLower αA αB τ ε L ≤ M) :
    MBound (interactionH A B) τ (DYSONSIM.stepError (ε / L)) (DYSONSIM.order (ε / L)) M := by
  unfold MBound
  refine le_trans ?_ hM
  rw [mLower, segOrder]
  refine max_le_max ?_ le_rfl
  have hδ : 0 < DYSONSIM.stepError (ε / L) := lt_min (by positivity) (by positivity)
  have hfac : 0 ≤ 16 * τ ^ 2 / DYSONSIM.stepError (ε / L) := div_nonneg (by positivity) hδ.le
  refine mul_le_mul_of_nonneg_left ?_ hfac
  rw [maxNorm_interactionH hA hB hτ]
  have h1 := avgDeriv_interactionH_le (B := B) hA hτ
  have hA0 := norm_nonneg A
  have hB0 := norm_nonneg B
  have h2 : 2 * ‖A‖ * ‖B‖ ≤ 2 * αA * αB := by
    have := mul_le_mul hAn hBn hB0 (hA0.trans hAn)
    linarith
  have h3 : ‖B‖ ^ 2 ≤ αB ^ 2 := pow_le_pow_left₀ hB0 hBn 2
  linarith

/-- `𝒯[e^{−i∫₀^· H_I}]` is item INTPIC's `interactionU`, an evolution in DYSONTRUNC's sense. -/
lemma isEvolutionOn_interactionU (A B : Matrix ι ι ℂ) (τ : ℝ) :
    IsEvolutionOn (interactionH A B) τ (interactionU A B) := by
  have h := (DYSONTRUNC.statement ι).2.2.2 (interactionH A B) τ
    (INTPIC.continuous_interactionH A B)
  have hg : generator (interactionH A B) = fun s => -(Complex.I • interactionH A B s) :=
    funext fun u => by rw [generator, neg_smul]
  rw [hg] at h
  exact h

end

end QCertBench.INTPICSIM
