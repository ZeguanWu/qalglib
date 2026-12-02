import QCertBench.EIGFILTER.Poly
import QCertBench.ADIABATIC.Band
import QCertBench.CAUCHY.SanityDefs

/-!
# EIGFILTER: the filter bound of §3

LT20 §3, p. 8: the spectrum of `H̃ = (H − λI)/(α + |λ|)` lies in `𝒟_Δ̃ ∪ {0}`, `R_ℓ(0) = 1`, and Lemma 2 (ii)
bounds `R_ℓ` on `𝒟_Δ̃`, so `‖R_ℓ(H̃) − P_λ‖ ≤ 2e^{−√2ℓΔ̃}`. In the eigenbasis of `H` (item `CAUCHY`'s
`hermFun`):
* `aeval_hermFun`: `p(g(H)) = (p ∘ g)(H)` for a real polynomial `p`;
* `shifted_eq`: `H̃ = g(H)` with `g(u) = (u − λ)/(α + |λ|)`;
* `P_λ = 1_{λ}(H)` (item `ADIABATIC`'s `bandProjection_eq`), and `‖f(H)‖ ≤ max_j |f(λ_j)|`
  (`ADIABATIC.norm_hermFun_le`);
* at `λ_j = λ` the difference is `R_ℓ(0) − 1 = 0`; at `λ_j ≠ λ`, `Δ̃ ≤ |λ_j − λ|/(α + |λ|) ≤ 1`, since
  `|λ_j|, |λ| ≤ ‖H‖ ≤ α` and `α + |λ| ≤ 2α`.
-/

namespace QCertBench.EIGFILTER

open Polynomial Matrix Set QCertBench.CAUCHY QCertBench.RIESZ QCertBench.ADIABATIC
open scoped Matrix.Norms.L2Operator

noncomputable section

section Herm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- `p(g(H)) = (p ∘ g)(H)` for a real polynomial `p`. -/
theorem aeval_hermFun (hH : H.IsHermitian) (f : ℂ → ℂ) (p : ℝ[X]) :
    aeval (hermFun hH f) p = hermFun hH (fun u => aeval (f u) p) := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
  · simp only [aeval_C]
    rw [hermFun_const, IsScalarTower.algebraMap_apply ℝ ℂ (Matrix ι ι ℂ),
      Algebra.algebraMap_eq_smul_one (A := Matrix ι ι ℂ)]
  · rw [map_add, hp, hq, ← hermFun_add]
    simp only [map_add]
  · rw [show C a * X ^ (n + 1) = C a * X ^ n * X by ring, map_mul, ih, aeval_X, hermFun_mul]
    simp only [map_mul, aeval_X]

/-- `H̃ = g(H)` with `g(u) = (u − λ)/(α + |λ|)`. -/
theorem shifted_eq (hH : H.IsHermitian) (α lam : ℝ) :
    shifted H α lam = hermFun hH (fun u => (((α + |lam|)⁻¹ : ℝ) : ℂ) * (u - lam)) := by
  have e1 := hermFun_mul hH (fun _ => (((α + |lam|)⁻¹ : ℝ) : ℂ)) (fun u => u - (lam : ℂ))
  have e2 := hermFun_sub hH (fun u => u) (fun _ => (lam : ℂ))
  beta_reduce at e1 e2
  rw [← e1, e2, hermFun_id, hermFun_const, hermFun_const, shifted, smul_mul_assoc, one_mul]

/-- A point of the real spectrum is bounded by the operator norm. -/
theorem abs_le_norm_of_mem (hH : H.IsHermitian) {μ : ℝ} (hμ : μ ∈ realSpectrum H) : |μ| ≤ ‖H‖ := by
  obtain ⟨j, -⟩ := (mem_realSpectrum_iff hH).1 hμ
  have : Nonempty ι := ⟨j⟩
  have hμ' : (μ : ℂ) ∈ spectrum ℂ H := hμ
  have := spectrum.norm_le_norm_of_mem hμ'
  rwa [Complex.norm_real, Real.norm_eq_abs] at this

end Herm

/-- A real polynomial at a real point of `ℂ`. -/
theorem aeval_ofReal (p : ℝ[X]) (x : ℝ) : aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
  have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) x p
  simpa using this

theorem mem_setD_of_abs {δ x : ℝ} (h1 : δ ≤ |x|) (h2 : |x| ≤ 1) : x ∈ setD δ := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h1 h2
    exact Or.inr ⟨h1, h2⟩
  · rw [abs_of_neg hx] at h1 h2
    exact Or.inl ⟨by linarith, by linarith⟩

/-- **LT20 §3, p. 8, the filter bound.** -/
theorem filterBound : FilterBound := by
  intro ι _ _ H α lam Δ Δt ℓ hH hα hHα hlam hgap hΔt0 hΔt hΔt12
  set k : ℝ := (α + |lam|)⁻¹ with hkdef
  have hαl : 0 < α + |lam| := by positivity
  have hk : 0 < k := inv_pos.2 hαl
  have hlamα : |lam| ≤ α := (abs_le_norm_of_mem hH hlam).trans hHα
  have hR0 := (lemma2ii ℓ Δt hΔt0 hΔt12).2
  rw [shifted_eq hH, aeval_hermFun hH, eigProj, bandProjection_eq hH, ← hermFun_sub]
  refine norm_hermFun_le hH _ (by positivity) fun j => ?_
  have hμ := eigenvalue_mem_realSpectrum hH j
  set μ := hH.eigenvalues j with hμdef
  have hval : aeval ((k : ℂ) * ((μ : ℂ) - lam)) (Rpoly ℓ Δt) =
      (((Rpoly ℓ Δt).eval (k * (μ - lam)) : ℝ) : ℂ) := by
    rw [show (k : ℂ) * ((μ : ℂ) - lam) = ((k * (μ - lam) : ℝ) : ℂ) by push_cast; ring]
    exact aeval_ofReal _ _
  rw [hval]
  by_cases hμl : μ = lam
  · rw [ind_ofReal_of_mem (show μ ∈ Icc lam lam from ⟨hμl.ge, hμl.le⟩), hμl, sub_self, mul_zero, hR0]
    simp only [Complex.ofReal_one, sub_self, norm_zero]
    positivity
  · rw [ind_ofReal_of_notMem (fun h => hμl (le_antisymm h.2 h.1)), sub_zero, Complex.norm_real,
      Real.norm_eq_abs]
    refine (lemma2ii ℓ Δt hΔt0 hΔt12).1 _ (mem_setD_of_abs ?_ ?_)
    · have hg := hgap μ hμ hμl
      have hΔpos : 0 < Δ := by
        have := lt_of_lt_of_le hΔt0 hΔt
        rwa [div_pos_iff_of_pos_right (by positivity)] at this
      rw [abs_mul, abs_of_pos hk]
      calc Δt ≤ Δ / (2 * α) := hΔt
        _ ≤ Δ / (α + |lam|) := div_le_div_of_nonneg_left hΔpos.le hαl (by linarith)
        _ = k * Δ := by rw [hkdef, div_eq_inv_mul]
        _ ≤ k * |μ - lam| := mul_le_mul_of_nonneg_left hg hk.le
    · have hμα : |μ| ≤ α := (abs_le_norm_of_mem hH hμ).trans hHα
      rw [abs_mul, abs_of_pos hk, hkdef, inv_mul_le_iff₀ hαl, mul_one]
      calc |μ - lam| ≤ |μ| + |lam| := abs_sub _ _
        _ ≤ α + |lam| := by linarith

end

end QCertBench.EIGFILTER
