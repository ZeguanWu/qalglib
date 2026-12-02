import QCertBench.CTDTWALK.Scalar

/-!
# CTDTWALK: Theorem 2 for any isometry (the spectral step)

For Hermitian `g`, `p(g) − i^τ e^{iτg}` is `f(g)` with `f(z) = p(z) − i^τ e^{iτz}` in the continuous
functional calculus, and `‖f(g)‖ ≤ sup |f|` over the spectrum, which is real and lies in
`[−‖g‖, ‖g‖]` (Chi10's spectral expansion (15), (18)–(21)). With `p = p_τ` and the scalar bound of
`Scalar.lean` this is Theorem 2 for any isometry `T` with `T†ST = g`, `‖g‖ ≤ ρ ≤ 1`.
-/

namespace QCertBench.CTDTWALK

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma norm_aeval_sub_exp_le [Nonempty ι] {g : Matrix ι ι ℂ} (hg : g.IsHermitian) (p : Polynomial ℂ) (τ : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ l : ℝ, |l| ≤ ‖g‖ →
      ‖p.eval (l : ℂ) - Complex.I ^ τ * Complex.exp ((τ : ℂ) * Complex.I * (l : ℂ))‖ ≤ B) :
    ‖aeval g p - Complex.I ^ τ • NormedSpace.exp (((τ : ℂ) * Complex.I) • g)‖ ≤ B := by
  have hsa : IsSelfAdjoint g := hg.isSelfAdjoint
  have : IsStarNormal g := hsa.isStarNormal
  have hn : IsStarNormal (((τ : ℂ) * Complex.I) • g) :=
    ⟨by rw [star_smul, hsa.star_eq]; exact ((Commute.refl g).smul_left _).smul_right _⟩
  have h1 : aeval g p = cfc (fun z => p.eval z) g := (cfc_polynomial p g).symm
  have h2 : NormedSpace.exp (((τ : ℂ) * Complex.I) • g) =
      cfc (fun z => Complex.exp ((τ : ℂ) * Complex.I * z)) g := by
    rw [← CFC.complex_exp_eq_normedSpace_exp (ha := hn),
      ← cfc_comp_smul ((τ : ℂ) * Complex.I) Complex.exp g]
    simp only [smul_eq_mul]
  rw [h1, h2, ← cfc_const_mul (Complex.I ^ τ) (fun z => Complex.exp ((τ : ℂ) * Complex.I * z)) g,
    ← cfc_sub (fun z => p.eval z) (fun z => Complex.I ^ τ * Complex.exp ((τ : ℂ) * Complex.I * z))
      g]
  refine norm_cfc_le hB fun x hx => ?_
  have hre := hsa.mem_spectrum_eq_re hx
  have hnorm := spectrum.norm_le_norm_of_mem hx
  rw [hre] at hnorm ⊢
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact h x.re hnorm

/-- **Chi10 Theorem 2 for any isometry** `T` with `T†T = 1`, `T†ST = g` Hermitian, `‖g‖ ≤ ρ ≤ 1`,
with the target of R7. -/
theorem theorem2_abstract {T : Matrix (κ × κ) ι ℂ} {g : Matrix ι ι ℂ} (hT : Tᴴ * T = 1)
    (hS : Tᴴ * swapOp κ * T = g) (hg : g.IsHermitian) {ρ : ℝ} (hgρ : ‖g‖ ≤ ρ) (hρ : ρ ≤ 1)
    (τ : ℕ) :
    ‖walkSim T τ - Complex.I ^ τ • NormedSpace.exp (((τ : ℂ) * Complex.I) • g)‖ ≤
      ρ ^ 2 * (1 + (Real.pi / 2 - 1) * ρ * τ) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg g).trans hgρ
  have hpi : 0 ≤ Real.pi / 2 - 1 := by linarith [Real.pi_gt_three]
  have hB : 0 ≤ ρ ^ 2 * (1 + (Real.pi / 2 - 1) * ρ * τ) := by
    have : 0 ≤ (Real.pi / 2 - 1) * ρ * τ := by positivity
    positivity
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim (walkSim T τ - _) 0, norm_zero]
    exact hB
  · rw [walkSim_eq hT hS]
    exact norm_aeval_sub_exp_le hg _ τ hB fun l hl => sim_bound (hl.trans hgρ) hρ τ

end

end QCertBench.CTDTWALK
