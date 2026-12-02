import QCertBench.SMOOTHHAM.Approx

/-!
# SMOOTHHAM: from the scalar bound to the operator bound

For Hermitian `H` with `‖H − x₀I‖ ≤ r`, if `|∑_i c_i e^{iμ_i x} − f(x)| ≤ η` on `[x₀ − r, x₀ + r]`, then
`‖∑_i c_i e^{iμ_i H} − f(H)‖ ≤ η` (AGGW17 p. 53: "`f̃` is an `ε′`-precise Fourier approximation of `f` on the
interval `[x₀ − r, x₀ + r]`", used for `‖f̃(H) − f(H)‖`). Both sides are functions of `H` in the complex continuous
functional calculus; `‖g(H)‖ ≤ sup |g|` over the spectrum, which is real and lies in `[x₀ − r, x₀ + r]`. Every function
is continuous on the finite spectrum of a matrix.
-/

namespace QCertBench.SMOOTHHAM

open Matrix QCertBench.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

lemma expI_eq_cfc {s : ℕ} {H : Op s} (hH : H.IsHermitian) (t : ℝ) :
    expI t H = cfc (fun z : ℂ => Complex.exp (Complex.I * (t : ℂ) * z)) H := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  have : IsStarNormal H := hsa.isStarNormal
  have hn : IsStarNormal ((Complex.I * (t : ℂ)) • H) :=
    ⟨by rw [star_smul, hsa.star_eq]; exact ((Commute.refl H).smul_left _).smul_right _⟩
  rw [expI, ← CFC.complex_exp_eq_normedSpace_exp (ha := hn),
    ← cfc_comp_smul (Complex.I * (t : ℂ)) Complex.exp H]
  simp only [smul_eq_mul]

lemma sum_expI_eq_cfc {s : ℕ} {H : Op s} (hH : H.IsHermitian) {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (μ : ι → ℝ) :
    ∑ i ∈ t, c i • expI (μ i) H =
      cfc (fun z : ℂ => ∑ i ∈ t, c i * Complex.exp (Complex.I * (μ i : ℂ) * z)) H := by
  have : IsStarNormal H := hH.isSelfAdjoint.isStarNormal
  have hfin : (spectrum ℂ H).Finite := Matrix.finite_spectrum H
  have h1 : (fun z : ℂ => ∑ i ∈ t, c i * Complex.exp (Complex.I * (μ i : ℂ) * z)) =
      ∑ i ∈ t, fun z : ℂ => c i * Complex.exp (Complex.I * (μ i : ℂ) * z) := by
    ext z
    simp [Finset.sum_apply]
  rw [h1, cfc_sum _ _ _ fun i _ => hfin.continuousOn _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cfc_const_mul _ _ _ (hfin.continuousOn _), expI_eq_cfc hH]

/-- **The spectral step.** -/
lemma norm_sum_expI_sub_cfc_le {s : ℕ} {H : Op s} (hH : H.IsHermitian) {x₀ r η : ℝ} (hη : 0 ≤ η)
    (hr : ‖H - (x₀ : ℂ) • (1 : Op s)‖ ≤ r) {ι : Type*} (t : Finset ι) (c : ι → ℂ) (μ : ι → ℝ)
    (f : ℝ → ℝ)
    (h : ∀ x : ℝ, |x - x₀| ≤ r →
      ‖∑ i ∈ t, c i * Complex.exp (Complex.I * (μ i : ℂ) * (x : ℂ)) - (f x : ℂ)‖ ≤ η) :
    ‖∑ i ∈ t, c i • expI (μ i) H - cfc f H‖ ≤ η := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  have : IsStarNormal H := hsa.isStarNormal
  have hfin : (spectrum ℂ H).Finite := Matrix.finite_spectrum H
  rw [sum_expI_eq_cfc hH, cfc_real_eq_complex f hsa,
    ← cfc_sub _ _ H (hfin.continuousOn _) (hfin.continuousOn _)]
  refine norm_cfc_le hη fun z hz => ?_
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = (x : ℂ) := ⟨z.re, hsa.mem_spectrum_eq_re hz⟩
  have hz' : (x : ℂ) - (x₀ : ℂ) ∈ spectrum ℂ (H - algebraMap ℂ (Op s) (x₀ : ℂ)) := by
    rw [← spectrum.sub_singleton_eq]
    exact Set.sub_mem_sub hz (Set.mem_singleton _)
  have hn := spectrum.norm_le_norm_of_mem hz'
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hn
  have := h x (hn.trans hr)
  simpa using this

end

end QCertBench.SMOOTHHAM
