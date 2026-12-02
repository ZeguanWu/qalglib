import QCertBench.SK.Lemma2

/-!
# SK: the logarithm of a unitary near `I` (DN05 §5.2, before (33))

DN05: "We can find Hermitian `H` such that `U = exp(iH)` and `d(I, U) = ‖H‖ + O(‖H‖³)`." A local
derivation (issue SK-7), with Lemma 2's requirement `tr H = 0` made explicit.

* `logH U = arg(U)` through Mathlib's continuous functional calculus for the normal element `U`
  (the matrices with the L2 operator norm form a C⋆-algebra). For `‖U − I‖ < 1` the spectrum lies
  in `{z : |z| = 1, |z − 1| ≤ ‖U − I‖}`, away from the cut of `arg`, so `exp(i logH U) = U` and
  `‖logH U‖ ≤ (π/2)‖U − I‖` (from `|z − 1| = 2|sin(arg z/2)| ≥ (2/π)|arg z|`).
* `det exp(iH) = exp(i tr H)` for Hermitian `H` (spectral theorem; Mathlib has no `det_exp`).
  For `U ∈ SU(d)` this gives `tr H ∈ 2πℤ`, and `|tr H| ≤ d √d ‖H‖ < 2π` forces `tr H = 0`.
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

/-- `det exp(iH) = exp(i tr H)` for Hermitian `H`. -/
theorem det_exp_I_smul {H : Mat d} (hH : H.IsHermitian) :
    (NormedSpace.exp (Complex.I • H)).det = Complex.exp (Complex.I * H.trace) := by
  set P : Mat d := (hH.eigenvectorUnitary : Mat d) with hP
  have uP : P ∈ unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.2
  have hPP : Pᴴ * P = 1 := conjTranspose_mul_self uP
  have hunit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 (isUnit_iff_exists_inv.2 ⟨Pᴴ.det,
    by rw [← det_mul, mul_conjTranspose_self uP, det_one]⟩)
  have hPinv : P⁻¹ = Pᴴ := inv_eq_left_inv hPP
  have hspec : H = P * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Pᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    simp [hP, star_eq_conjTranspose]
  have h1 : Complex.I • H =
      P * diagonal (fun k => Complex.I * (RCLike.ofReal (hH.eigenvalues k) : ℂ)) * P⁻¹ := by
    conv_lhs => rw [hspec]
    have hD : diagonal (fun k => Complex.I * (RCLike.ofReal (hH.eigenvalues k) : ℂ)) =
        Complex.I • diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      rw [← diagonal_smul]; rfl
    rw [hPinv, hD, Matrix.mul_smul, Matrix.smul_mul]
  have h2 := Matrix.exp_conj P
    (diagonal fun k => Complex.I * (RCLike.ofReal (hH.eigenvalues k) : ℂ)) hunit
  rw [h1, h2, det_conj hunit, Matrix.exp_diagonal, det_diagonal]
  rw [hH.trace_eq_sum_eigenvalues, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- An entry is at most `√d` times the operator norm. -/
theorem norm_entry_le (A : Mat d) (i j : Fin d) : ‖A i j‖ ≤ Real.sqrt d * ‖A‖ := by
  have h := frob_le A
  have h1 : ‖A i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
    (Finset.single_le_sum (f := fun j => ‖A i j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ i))
  have h2 : ‖A i j‖ ^ 2 ≤ (Real.sqrt d * ‖A‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

theorem norm_trace_le (A : Mat d) : ‖A.trace‖ ≤ d * Real.sqrt d * ‖A‖ := by
  unfold trace
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖diag A i‖ ≤ ∑ _i : Fin d, Real.sqrt d * ‖A‖ :=
        Finset.sum_le_sum fun i _ => norm_entry_le A i i
    _ = d * Real.sqrt d * ‖A‖ := by simp [mul_assoc]

/-- `|arg z| ≤ (π/2)|z − 1|` on the unit circle. -/
theorem abs_arg_le {z : ℂ} (hz : ‖z‖ = 1) : |Complex.arg z| ≤ Real.pi / 2 * ‖z - 1‖ := by
  have hz' : Complex.exp (Complex.I * ((Complex.arg z : ℝ) : ℂ)) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul, mul_comm] at this; exact this
  have h1 : ‖z - 1‖ = 2 * |Real.sin (Complex.arg z / 2)| := by
    calc ‖z - 1‖ = ‖Complex.exp (Complex.I * ((Complex.arg z : ℝ) : ℂ)) - 1‖ := by rw [hz']
      _ = ‖2 * Real.sin (Complex.arg z / 2)‖ := Complex.norm_exp_I_mul_ofReal_sub_one _
      _ = 2 * |Real.sin (Complex.arg z / 2)| := by rw [norm_mul, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_two]
  have hpi := Real.pi_pos
  have harg : |Complex.arg z| ≤ Real.pi := Complex.abs_arg_le_pi z
  set y := Complex.arg z / 2 with hy
  have hy2 : |y| ≤ Real.pi / 2 := by rw [hy, abs_div, abs_two]; linarith
  have hjordan : 2 / Real.pi * |y| ≤ |Real.sin y| := by
    rcases le_or_gt 0 y with h | h
    · rw [abs_of_nonneg h] at hy2 ⊢
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))]
      exact Real.mul_le_sin h hy2
    · rw [abs_of_neg h] at hy2 ⊢
      rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h.le (by linarith)),
        ← Real.sin_neg]
      exact Real.mul_le_sin (by linarith) hy2
  have : |Complex.arg z| = 2 * |y| := by rw [hy, abs_div, abs_two]; ring
  rw [h1, this]
  have := mul_le_mul_of_nonneg_left hjordan (by positivity : (0 : ℝ) ≤ Real.pi)
  rw [← mul_assoc, mul_div_cancel₀ _ hpi.ne'] at this
  nlinarith

/-- The logarithm `arg(U)` through the continuous functional calculus. -/
def logH (U : Mat d) : Mat d := cfc (fun z : ℂ => ((Complex.arg z : ℝ) : ℂ)) U

theorem logH_isHermitian (U : Mat d) : (logH U).IsHermitian := by
  rw [IsHermitian, ← star_eq_conjTranspose]
  unfold logH
  rw [← cfc_star]
  congr 1
  ext z
  simp [Complex.conj_ofReal]

theorem spectrum_near_one (hd : 1 ≤ d) {U : Mat d} (hu : U ∈ unitaryGroup (Fin d) ℂ)
    (ht : ‖U - 1‖ < 1) :
    ∀ z ∈ spectrum ℂ U, ‖z - 1‖ ≤ ‖U - 1‖ ∧ ‖z‖ = 1 ∧ z ∈ Complex.slitPlane := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro z hz
  have h1 : z - 1 ∈ spectrum ℂ (U - 1) := by
    rw [show (U - 1 : Mat d) = U - algebraMap ℂ (Mat d) 1 by simp, ← spectrum.sub_singleton_eq]
    exact Set.sub_mem_sub hz rfl
  have h2 : ‖z - 1‖ ≤ ‖U - 1‖ := spectrum.norm_le_norm_of_mem h1
  have h3 : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hu hz
  refine ⟨h2, h3, ?_⟩
  rw [Complex.mem_slitPlane_iff]
  left
  have hre := Complex.abs_re_le_norm (z - 1)
  rw [Complex.sub_re, Complex.one_re] at hre
  linarith [abs_lt.1 (hre.trans_lt (h2.trans_lt ht))]

theorem exp_logH (hd : 1 ≤ d) {U : Mat d} (hu : U ∈ unitaryGroup (Fin d) ℂ) (ht : ‖U - 1‖ < 1) :
    NormedSpace.exp (Complex.I • logH U) = U := by
  have hn : IsStarNormal U := Unitary.coe_isStarNormal ⟨U, hu⟩
  have hs := spectrum_near_one hd hu ht
  have hcont : ContinuousOn (fun z : ℂ => Complex.I * ((Complex.arg z : ℝ) : ℂ))
      (spectrum ℂ U) :=
    fun z hz => (continuous_const.continuousAt.mul
      (Complex.continuous_ofReal.continuousAt.comp (Complex.continuousAt_arg (hs z hz).2.2))
      ).continuousWithinAt
  have hcomp := cfc_comp (NormedSpace.exp : ℂ → ℂ)
    (fun z : ℂ => Complex.I * ((Complex.arg z : ℝ) : ℂ)) U hn
    (NormedSpace.exp_continuous.continuousOn) hcont
  have hg : ContinuousOn (fun z : ℂ => ((Complex.arg z : ℝ) : ℂ)) (spectrum ℂ U) :=
    fun z hz => (Complex.continuous_ofReal.continuousAt.comp
      (Complex.continuousAt_arg (hs z hz).2.2)).continuousWithinAt
  have e1 : Complex.I • cfc (fun z : ℂ => ((Complex.arg z : ℝ) : ℂ)) U =
      cfc (fun z : ℂ => Complex.I * ((Complex.arg z : ℝ) : ℂ)) U :=
    (cfc_const_mul Complex.I _ U hg).symm
  have e4 : cfc ((NormedSpace.exp : ℂ → ℂ) ∘ fun z : ℂ => Complex.I * ((Complex.arg z : ℝ) : ℂ)) U =
      cfc (fun z : ℂ => z) U := by
    apply cfc_congr
    intro z hz
    simp only [Function.comp_apply]
    rw [← Complex.exp_eq_exp_ℂ, mul_comm]
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [(hs z hz).2.1, Complex.ofReal_one, one_mul] at this
    exact this
  unfold logH
  calc NormedSpace.exp (Complex.I • cfc (fun z : ℂ => ((Complex.arg z : ℝ) : ℂ)) U)
      = NormedSpace.exp (cfc (fun z : ℂ => Complex.I * ((Complex.arg z : ℝ) : ℂ)) U) := by
        rw [e1]
    _ = cfc (NormedSpace.exp : ℂ → ℂ)
          (cfc (fun z : ℂ => Complex.I * ((Complex.arg z : ℝ) : ℂ)) U) :=
        (CFC.exp_eq_normedSpace_exp (cfc_predicate _ U)).symm
    _ = cfc ((NormedSpace.exp : ℂ → ℂ) ∘ fun z : ℂ => Complex.I * ((Complex.arg z : ℝ) : ℂ)) U :=
        hcomp.symm
    _ = cfc (fun z : ℂ => z) U := e4
    _ = U := cfc_id' ℂ U

theorem norm_logH_le (hd : 1 ≤ d) {U : Mat d} (hu : U ∈ unitaryGroup (Fin d) ℂ)
    (ht : ‖U - 1‖ < 1) : ‖logH U‖ ≤ Real.pi / 2 * ‖U - 1‖ := by
  have hn : IsStarNormal U := Unitary.coe_isStarNormal ⟨U, hu⟩
  have hs := spectrum_near_one hd hu ht
  unfold logH
  refine norm_cfc_le (by positivity) fun z hz => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (abs_arg_le (hs z hz).2.1).trans (by gcongr; exact (hs z hz).1)

/-- **The logarithm of DN05 (33)**, with `tr H = 0`: for `U ∈ SU(d)` near `I` there is a traceless
Hermitian `H` with `exp(iH) = U` and `‖H‖ ≤ (π/2) d(I, U)`. -/
theorem exists_log (hd : 1 ≤ d) {U : Mat d} (hU : U ∈ SU d) (ht : ‖U - 1‖ < 1)
    (hsmall : d * Real.sqrt d * (Real.pi / 2 * ‖U - 1‖) < 2 * Real.pi) :
    ∃ H : Mat d, H.IsHermitian ∧ H.trace = 0 ∧ NormedSpace.exp (Complex.I • H) = U ∧
      ‖H‖ ≤ Real.pi / 2 * ‖U - 1‖ := by
  obtain ⟨hu, hdet⟩ := mem_specialUnitaryGroup_iff.1 hU
  refine ⟨logH U, logH_isHermitian U, ?_, exp_logH hd hu ht, norm_logH_le hd hu ht⟩
  have he : Complex.exp (Complex.I * (logH U).trace) = 1 := by
    rw [← det_exp_I_smul (logH_isHermitian U), exp_logH hd hu ht, hdet]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he
  have htr : (logH U).trace = n * (2 * Real.pi) := by
    have : Complex.I * (logH U).trace = Complex.I * (n * (2 * Real.pi)) := by rw [hn]; ring
    exact mul_left_cancel₀ Complex.I_ne_zero this
  have hle : ‖(logH U).trace‖ < 2 * Real.pi :=
    (norm_trace_le _).trans_lt (lt_of_le_of_lt (by gcongr; exact norm_logH_le hd hu ht) hsmall)
  rw [htr, norm_mul, Complex.norm_intCast, Complex.norm_mul, Complex.norm_two,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hle
  have hn0 : |(n : ℝ)| < 1 := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    by_contra hc; push Not at hc; nlinarith
  have : n = 0 := by
    have : |n| < 1 := by exact_mod_cast hn0
    exact Int.abs_lt_one_iff.1 this
  rw [htr, this]; simp

end

end QCertBench.SK
