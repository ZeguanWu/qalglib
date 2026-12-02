import QCertBench.ADIABATIC.Statement
import QCertBench.TORDERED.Basic
import QCertBench.RIESZ.Main

/-!
# ADIABATIC: checks of the definitions, written before the freeze

These show that the hypotheses of `Statement.lean` can hold together, with no result of the proof,
for nontrivial families:
* `generalConditions_interp`: `H(s) = (1 - s)Z + sX` on `[0, 1]`, `2 × 2`, with
  `b₋ = -2`, `b₊ = 0`, `g₀ = 1/2`; `bandGap_interp`: its gap is `2r(s) > 0` with
  `r(s)² = (1 - s)² + s²`; `bandCount_interp`: `m(s) = 1`;
* `generalConditions_interp₂`: the same family tensored with `1` on `ℂ²`, whose band projection has
  rank above `1` (`two_le_finrank_range_interp₂`): the band eigenvalue is degenerate;
* `generalConditions_cross`: `diag(-1 + (s - 1/2), -1 - (s - 1/2), 5)`, whose two band eigenvalues
  cross at `s = 1/2`, so `m(0) = 2` and `m(1/2) = 1` (`bandCount_cross_zero`,
  `bandCount_cross_half`);
* `exists_isPropagator`: every continuous `H` has a propagator, by `TORDERED`.
-/

namespace QCertBench.ADIABATIC

open Set Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every continuous `H` has a propagator for every `τ`: `TORDERED`'s `texp`. -/
theorem exists_isPropagator {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H) (τ T : ℝ) :
    ∃ U : ℝ → Matrix ι ι ℂ, IsPropagator τ T H U := by
  have hG : Continuous fun s => (-(Complex.I * (τ : ℂ))) • H s := (continuous_const_smul _).comp hH
  refine ⟨TORDERED.texp _ 0, TORDERED.texp_self hG 0, fun t _ => ?_⟩
  simpa using (TORDERED.hasDerivAt_texp hG 0 t).hasDerivWithinAt

theorem scal_sq (c : ℂ) (H : Matrix ι ι ℂ) :
    (c • (1 : Matrix ι ι ℂ) - H) * (c • (1 : Matrix ι ι ℂ) + H) = (c ^ 2) • 1 - H * H := by
  rw [sub_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]
  abel

/-- A matrix with `H² = r²` has real spectrum in `{r, -r}`. -/
theorem sq_eq_of_mem_realSpectrum {H : Matrix ι ι ℂ} {r μ : ℝ}
    (hsq : H * H = ((r : ℂ) ^ 2) • (1 : Matrix ι ι ℂ)) (hμ : μ ∈ realSpectrum H) : μ ^ 2 = r ^ 2 := by
  by_contra hne
  apply hμ
  rw [spectrum.mem_resolventSet_iff]
  have hne' : ((r : ℂ) ^ 2 - (μ : ℂ) ^ 2) ≠ 0 := by
    intro h
    apply hne
    have : ((r ^ 2 - μ ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h
    have := Complex.ofReal_eq_zero.1 this
    linarith
  have hmul : (algebraMap ℂ (Matrix ι ι ℂ) (μ : ℂ) - H) * (-(algebraMap ℂ _ (μ : ℂ) + H)) =
      ((r : ℂ) ^ 2 - (μ : ℂ) ^ 2) • (1 : Matrix ι ι ℂ) := by
    simp only [Algebra.algebraMap_eq_smul_one]
    have e : ((μ : ℂ) • (1 : Matrix ι ι ℂ) - H) * (-((μ : ℂ) • (1 : Matrix ι ι ℂ) + H)) =
        H * H - ((μ : ℂ) ^ 2) • (1 : Matrix ι ι ℂ) := by
      rw [mul_neg, scal_sq, neg_sub]
    rw [e, hsq, sub_smul]
  have hright : (algebraMap ℂ (Matrix ι ι ℂ) (μ : ℂ) - H) *
      (((r : ℂ) ^ 2 - (μ : ℂ) ^ 2)⁻¹ • (-(algebraMap ℂ _ (μ : ℂ) + H))) = 1 := by
    rw [Matrix.mul_smul, hmul, smul_smul, inv_mul_cancel₀ hne', one_smul]
  exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hright)

/-- A traceless matrix with `H² = r²`, `r ≠ 0`, on a nonempty space has `r` in its spectrum. -/
theorem mem_realSpectrum_of_sq {H : Matrix ι ι ℂ} {r : ℝ} [Nonempty ι] (hr : r ≠ 0)
    (hsq : H * H = ((r : ℂ) ^ 2) • (1 : Matrix ι ι ℂ)) (htr : H.trace = 0) : r ∈ realSpectrum H := by
  by_contra hne
  have hunit : IsUnit (algebraMap ℂ (Matrix ι ι ℂ) (r : ℂ) - H) := by
    by_contra hnu
    exact hne (spectrum.mem_iff.2 hnu)
  have hmul : (algebraMap ℂ (Matrix ι ι ℂ) (r : ℂ) - H) * (algebraMap ℂ _ (r : ℂ) + H) = 0 := by
    simp only [Algebra.algebraMap_eq_smul_one]
    have e : ((r : ℂ) • (1 : Matrix ι ι ℂ) - H) * ((r : ℂ) • (1 : Matrix ι ι ℂ) + H) =
        ((r : ℂ) ^ 2) • (1 : Matrix ι ι ℂ) - H * H := scal_sq _ _
    rw [e, hsq, sub_self]
  have hz : algebraMap ℂ (Matrix ι ι ℂ) (r : ℂ) + H = 0 := (hunit.mul_right_eq_zero).1 hmul
  have ht := congrArg Matrix.trace hz
  rw [Matrix.trace_add, htr, add_zero, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul,
    Matrix.trace_one, Matrix.trace_zero, smul_eq_mul] at ht
  have hcard : ((Fintype.card ι : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rcases mul_eq_zero.1 ht with h | h
  · exact hr (Complex.ofReal_eq_zero.1 h)
  · exact hcard h

/-- `Z`. -/
def Zm : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `X`. -/
def Xm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The interpolation `H(s) = (1 - s)Z + sX`. -/
noncomputable def interp (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - s : ℝ) : ℂ) • Zm + ((s : ℝ) : ℂ) • Xm

theorem interp_sq (s : ℝ) :
    interp s * interp s = (((((1 - s) ^ 2 + s ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interp, Zm, Xm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem interp_trace (s : ℝ) : (interp s).trace = 0 := by
  simp [interp, Zm, Xm, Matrix.trace, Fin.sum_univ_two]

theorem interp_isHermitian (s : ℝ) : (interp s).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [interp, Zm, Xm, Matrix.conjTranspose_apply]

/-- The derivative of the interpolation. -/
noncomputable def interp' : Matrix (Fin 2) (Fin 2) ℂ := Xm - Zm

theorem hasDerivAt_interp (s : ℝ) : HasDerivAt interp interp' s := by
  have h1 : HasDerivAt (fun s : ℝ => s • (Xm - Zm) + Zm) ((1 : ℝ) • (Xm - Zm)) s :=
    ((hasDerivAt_id s).smul_const (Xm - Zm)).add_const Zm
  have e : interp = fun s : ℝ => s • (Xm - Zm) + Zm := by
    funext t
    ext i j
    simp [interp, Matrix.smul_apply, Complex.real_smul]
    ring
  rw [e]
  simpa [interp'] using h1

/-- The conditions for a family with `H(s)² = r(s)²`, `1/2 ≤ r(s)² ≤ 1`, and the band `[-2, 0]`. -/
theorem gap_of_sq {H : Matrix ι ι ℂ} {r2 : ℝ} (hsq : H * H = ((r2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
    (h1 : 1 / 2 ≤ r2) (h2 : r2 ≤ 1) :
    ∀ μ ∈ realSpectrum H, (1 / 2 : ℝ) < |(0 : ℝ) - μ| ∧ (1 / 2 : ℝ) < |(-2 : ℝ) - μ| := by
  intro μ hμ
  have hr : (√r2) ^ 2 = r2 := Real.sq_sqrt (by linarith)
  have hsq' : H * H = (((√r2 : ℝ) : ℂ) ^ 2) • (1 : Matrix ι ι ℂ) := by
    rw [hsq, ← Complex.ofReal_pow, hr]
  have hμ2 : μ ^ 2 = r2 := by
    rw [sq_eq_of_mem_realSpectrum hsq' hμ, hr]
  have habs : |μ| ^ 2 = r2 := by rw [sq_abs, hμ2]
  have hle : |μ| ≤ 1 := by
    have := abs_nonneg μ
    nlinarith
  have hge : (1 / 2 : ℝ) < |μ| := by
    have := abs_nonneg μ
    nlinarith
  constructor
  · rwa [zero_sub, abs_neg]
  · have h3 := abs_le.1 hle
    rw [abs_of_neg (by linarith [h3.2])]
    linarith [h3.2]

theorem interp_r2_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ (1 - s) ^ 2 + s ^ 2 ∧ (1 - s) ^ 2 + s ^ 2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := hs
  constructor <;> nlinarith [sq_nonneg (2 * s - 1), mul_nonneg h0 (sub_nonneg.2 h1)]

/-- **The `2 × 2` interpolation** satisfies conditions (i)–(iii). -/
theorem generalConditions_interp :
    GeneralConditions 1 (1 / 2) interp (fun _ => interp') (fun _ => 0) (fun _ => -2) (fun _ => 0) where
  T_pos := one_pos
  g₀_pos := by norm_num
  isHermitian s _ := interp_isHermitian s
  isC2 :=
    { hasDeriv := fun s _ => (hasDerivAt_interp s).hasDerivWithinAt
      hasDeriv' := fun s _ => (hasDerivAt_const s _).hasDerivWithinAt
      continuousOn'' := continuousOn_const }
  continuousOn_bm := continuousOn_const
  continuousOn_bp := continuousOn_const
  bm_lt_bp _ _ := by norm_num
  gap s hs := gap_of_sq (interp_sq s) (interp_r2_bounds hs).1 (interp_r2_bounds hs).2

/-- The spectrum of a traceless `H` with `H² = r²`, `0 < r`, on a nonempty space, is `{-r, r}`, and
the band `[-2, 0]` with `r ≤ 1` holds `-r`. -/
theorem band_of_sq {H : Matrix ι ι ℂ} [Nonempty ι] {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hsq : H * H = ((r : ℂ) ^ 2) • (1 : Matrix ι ι ℂ)) (htr : H.trace = 0) :
    realSpectrum H ∩ Icc (-2) 0 = {-r} ∧ realSpectrum H \ Icc (-2) 0 = {r} := by
  have hmem : r ∈ realSpectrum H := mem_realSpectrum_of_sq hr.ne' hsq htr
  have hmem' : -r ∈ realSpectrum H := by
    have h1 : (-H) * (-H) = ((r : ℂ) ^ 2) • (1 : Matrix ι ι ℂ) := by rw [neg_mul_neg, hsq]
    have h2 := mem_realSpectrum_of_sq (H := -H) hr.ne' h1 (by rw [Matrix.trace_neg, htr, neg_zero])
    have h3 : (r : ℂ) ∈ spectrum ℂ (-H) := h2
    rw [← spectrum.neg_eq, Set.mem_neg] at h3
    show ((-r : ℝ) : ℂ) ∈ spectrum ℂ H
    rwa [Complex.ofReal_neg]
  have hval : ∀ μ ∈ realSpectrum H, μ = r ∨ μ = -r := fun μ hμ =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (sq_eq_of_mem_realSpectrum hsq hμ)
  constructor
  · ext μ
    simp only [mem_inter_iff, mem_singleton_iff, mem_Icc]
    constructor
    · rintro ⟨hμ, _, h0⟩
      rcases hval μ hμ with h | h
      · linarith
      · exact h
    · rintro rfl
      exact ⟨hmem', by linarith, by linarith⟩
  · ext μ
    simp only [mem_sdiff, mem_singleton_iff, mem_Icc, not_and, not_le]
    constructor
    · rintro ⟨hμ, hn⟩
      rcases hval μ hμ with h | h
      · exact h
      · have := hn (by linarith)
        linarith
    · rintro rfl
      exact ⟨hmem, fun _ => hr⟩

theorem bandCount_bandGap_of_sq {H : Matrix ι ι ℂ} [Nonempty ι] {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hsq : H * H = ((r : ℂ) ^ 2) • (1 : Matrix ι ι ℂ)) (htr : H.trace = 0) :
    bandCount H (-2) 0 = 1 ∧ bandGap H (-2) 0 = 2 * r := by
  obtain ⟨h1, h2⟩ := band_of_sq hr hr1 hsq htr
  refine ⟨by rw [bandCount, h1, ncard_singleton], ?_⟩
  have : {d | ∃ x ∈ realSpectrum H ∩ Icc (-2) 0, ∃ y ∈ realSpectrum H \ Icc (-2) 0, d = |x - y|} =
      {2 * r} := by
    rw [h1, h2]
    ext d
    simp only [mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
    rw [show -r - r = -(2 * r) by ring, abs_neg, abs_of_pos (by linarith)]
  rw [bandGap, this, csInf_singleton]

theorem interp_r_sq (s : ℝ) :
    interp s * interp s = ((√((1 - s) ^ 2 + s ^ 2) : ℝ) : ℂ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [interp_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]

/-- `m(s) = 1` for the interpolation: one eigenvalue in the band. -/
theorem bandCount_interp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : bandCount (interp s) (-2) 0 = 1 := by
  obtain ⟨h1, h2⟩ := interp_r2_bounds hs
  exact (bandCount_bandGap_of_sq (Real.sqrt_pos.2 (by linarith))
    (Real.sqrt_le_one.2 h2) (interp_r_sq s) (interp_trace s)).1

/-- `g(s) = 2√((1 - s)² + s²) > 0` for the interpolation. -/
theorem bandGap_interp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    bandGap (interp s) (-2) 0 = 2 * √((1 - s) ^ 2 + s ^ 2) ∧ 0 < bandGap (interp s) (-2) 0 := by
  obtain ⟨h1, h2⟩ := interp_r2_bounds hs
  have hpos : 0 < √((1 - s) ^ 2 + s ^ 2) := Real.sqrt_pos.2 (by linarith)
  have := (bandCount_bandGap_of_sq hpos (Real.sqrt_le_one.2 h2) (interp_r_sq s) (interp_trace s)).2
  exact ⟨this, by rw [this]; linarith⟩

/-! ### A degenerate band: the interpolation on `ℂ² ⊗ ℂ²` -/

/-- `H(s) ⊗ 1`. -/
noncomputable def interp₂ (s : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) (interp s) (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem interp₂_sq (s : ℝ) :
    interp₂ s * interp₂ s = ((((1 - s) ^ 2 + s ^ 2 : ℝ) : ℂ)) •
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  have h : interp₂ s * interp₂ s = Matrix.kroneckerMap (· * ·) (interp s * interp s)
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1) := (Matrix.mul_kronecker_mul _ _ _ _).symm
  rw [h, interp_sq, Matrix.one_mul]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]

theorem interp₂_trace (s : ℝ) : (interp₂ s).trace = 0 := by
  simp [interp₂, Matrix.trace_kronecker, interp_trace]

theorem interp₂_isHermitian (s : ℝ) : (interp₂ s).IsHermitian := by
  rw [interp₂, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (interp_isHermitian s).eq,
    Matrix.conjTranspose_one]

theorem hasDerivAt_interp₂ (s : ℝ) :
    HasDerivAt interp₂ (Matrix.kroneckerMap (· * ·) interp' (1 : Matrix (Fin 2) (Fin 2) ℂ)) s := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin 2) (Fin 2) ℂ)
        map_add' := fun A B => by
          ext ⟨i, k⟩ ⟨j, l⟩
          simp [add_mul]
        map_smul' := fun c A => by
          ext ⟨i, k⟩ ⟨j, l⟩
          simp [Complex.real_smul, mul_assoc] }
  exact L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_interp s)

/-- **The degenerate family** satisfies conditions (i)–(iii). -/
theorem generalConditions_interp₂ :
    GeneralConditions 1 (1 / 2) interp₂
      (fun _ => Matrix.kroneckerMap (· * ·) interp' (1 : Matrix (Fin 2) (Fin 2) ℂ)) (fun _ => 0)
      (fun _ => -2) (fun _ => 0) where
  T_pos := one_pos
  g₀_pos := by norm_num
  isHermitian s _ := interp₂_isHermitian s
  isC2 :=
    { hasDeriv := fun s _ => (hasDerivAt_interp₂ s).hasDerivWithinAt
      hasDeriv' := fun s _ => (hasDerivAt_const s _).hasDerivWithinAt
      continuousOn'' := continuousOn_const }
  continuousOn_bm := continuousOn_const
  continuousOn_bp := continuousOn_const
  bm_lt_bp _ _ := by norm_num
  gap s hs := gap_of_sq (interp₂_sq s) (interp_r2_bounds hs).1 (interp_r2_bounds hs).2

/-- A vector in the spectral subspace is fixed by the band projection. -/
theorem bandProjection_apply_of_mem {H : Matrix ι ι ℂ} {lo hi : ℝ} {v : EuclideanSpace ℂ ι}
    (hv : v ∈ RIESZ.spectralSubspace H (Icc lo hi)) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (bandProjection H lo hi) v = v := by
  rw [bandProjection, StarAlgEquiv.apply_symm_apply]
  exact Submodule.starProjection_eq_self_iff.2 hv

/-- The basis vector `|a, b⟩`. -/
noncomputable def ket₂ (a b : Fin 2) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  EuclideanSpace.single (a, b) 1

/-- `|1, b⟩` is an eigenvector of `H(0) ⊗ 1 = Z ⊗ 1` for the eigenvalue `-1`, in the band. -/
theorem ket₂_mem (b : Fin 2) : ket₂ 1 b ∈ RIESZ.spectralSubspace (interp₂ 0) (Icc (-2) 0) := by
  have hmem : (-1 : ℝ) ∈ Icc (-2 : ℝ) 0 := by norm_num
  refine Submodule.mem_iSup_of_mem (-1 : ℝ) (Submodule.mem_iSup_of_mem hmem ?_)
  rw [RIESZ.mem_eigenspace_iff_mulVec]
  funext ⟨i, k⟩
  fin_cases i <;> fin_cases k <;> fin_cases b <;>
    simp [ket₂, interp₂, interp, Zm, Xm, Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- **Rank above `1`.** At `s = 0` the band projection of the degenerate family fixes two
independent vectors, so its range has dimension at least `2`. -/
theorem two_le_finrank_range_interp₂ :
    2 ≤ Module.finrank ℂ (LinearMap.range
      (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ)
        (bandProjection (interp₂ 0) (-2) 0)).toLinearMap) := by
  set A := (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ)
    (bandProjection (interp₂ 0) (-2) 0)).toLinearMap
  have hfix : ∀ b, ket₂ 1 b ∈ LinearMap.range A := fun b =>
    ⟨ket₂ 1 b, bandProjection_apply_of_mem (ket₂_mem b)⟩
  have hli : LinearIndependent ℂ (fun b : Fin 2 =>
      (⟨ket₂ 1 b, hfix b⟩ : LinearMap.range A)) := by
    apply LinearIndependent.of_comp (LinearMap.range A).subtype
    have horth : Orthonormal ℂ (fun b : Fin 2 => ket₂ 1 b) := by
      rw [orthonormal_iff_ite]
      intro a b
      simp [ket₂, EuclideanSpace.inner_single_left]
    exact horth.linearIndependent
  simpa using hli.fintype_card_le_finrank

/-! ### A crossing -/

/-- `diag(-1 + (s - 1/2), -1 - (s - 1/2), 5)`. -/
noncomputable def cross (s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => (((![-1 + (s - 1 / 2), -1 - (s - 1 / 2), 5] : Fin 3 → ℝ) i : ℝ) : ℂ)

/-- The derivative of the crossing family. -/
noncomputable def cross' : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => (((![1, -1, 0] : Fin 3 → ℝ) i : ℝ) : ℂ)

theorem hasDerivAt_cross (s : ℝ) : HasDerivAt cross cross' s := by
  have h1 : HasDerivAt (fun s : ℝ => s • cross' + cross 0) ((1 : ℝ) • cross') s :=
    ((hasDerivAt_id s).smul_const cross').add_const _
  have e : cross = fun s : ℝ => s • cross' + cross 0 := by
    funext t
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp [cross, cross'] <;> ring
    · simp [cross, cross', hij]
  rw [e]
  simpa using h1

/-- The real spectrum of a real diagonal matrix is its set of entries. -/
theorem realSpectrum_diagonal {d : ι → ℝ} :
    realSpectrum (Matrix.diagonal fun i => (d i : ℂ)) = Set.range d := by
  ext μ
  rw [realSpectrum, mem_ofPred_eq, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub,
    Matrix.det_diagonal, isUnit_iff_ne_zero, not_not, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Complex.ofReal_injective hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩

theorem realSpectrum_cross (s : ℝ) :
    realSpectrum (cross s) = {-1 + (s - 1 / 2), -1 - (s - 1 / 2), 5} := by
  rw [cross, realSpectrum_diagonal]
  ext μ
  simp only [Set.mem_range, Fin.exists_fin_succ, mem_insert_iff, mem_singleton_iff]
  simp [eq_comm]

/-- **The crossing family** satisfies conditions (i)–(iii) with `b₋ = -3`, `b₊ = 1`, `g₀ = 1`. -/
theorem generalConditions_cross :
    GeneralConditions 1 1 cross (fun _ => cross') (fun _ => 0) (fun _ => -3) (fun _ => 1) where
  T_pos := one_pos
  g₀_pos := one_pos
  isHermitian s _ := by
    rw [cross, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  isC2 :=
    { hasDeriv := fun s _ => (hasDerivAt_cross s).hasDerivWithinAt
      hasDeriv' := fun s _ => (hasDerivAt_const s _).hasDerivWithinAt
      continuousOn'' := continuousOn_const }
  continuousOn_bm := continuousOn_const
  continuousOn_bp := continuousOn_const
  bm_lt_bp _ _ := by norm_num
  gap s hs μ hμ := by
    obtain ⟨h0, h1⟩ := hs
    rw [realSpectrum_cross] at hμ
    simp only [mem_insert_iff, mem_singleton_iff] at hμ
    rcases hμ with rfl | rfl | rfl <;> constructor <;>
      first
      | (rw [abs_of_pos (by linarith)]; linarith)
      | (rw [abs_of_neg (by linarith)]; linarith)

/-- `m(0) = 2`: two distinct eigenvalues in the band. -/
theorem bandCount_cross_zero : bandCount (cross 0) (-3) 1 = 2 := by
  have : realSpectrum (cross 0) ∩ Icc (-3) 1 = {(-3 / 2 : ℝ), -1 / 2} := by
    rw [realSpectrum_cross]
    ext μ
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Icc]
    constructor
    · rintro ⟨h | h | h, _, h1⟩
      · left; rw [h]; norm_num
      · right; rw [h]; norm_num
      · rw [h] at h1; norm_num at h1
    · rintro (rfl | rfl)
      · exact ⟨by left; norm_num, by norm_num, by norm_num⟩
      · exact ⟨by right; left; norm_num, by norm_num, by norm_num⟩
  rw [bandCount, this, ncard_pair (by norm_num)]

/-- `m(1/2) = 1`: at the crossing the two band eigenvalues are one. The rank of `P` does not change;
JRS07's `m(s)` does. -/
theorem bandCount_cross_half : bandCount (cross (1 / 2)) (-3) 1 = 1 := by
  have : realSpectrum (cross (1 / 2)) ∩ Icc (-3) 1 = {(-1 : ℝ)} := by
    rw [realSpectrum_cross]
    ext μ
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Icc]
    constructor
    · rintro ⟨h | h | h, _, h1⟩
      · rw [h]; norm_num
      · rw [h]; norm_num
      · rw [h] at h1; norm_num at h1
    · rintro rfl
      exact ⟨by left; norm_num, by norm_num, by norm_num⟩
  rw [bandCount, this, ncard_singleton]

end QCertBench.ADIABATIC
