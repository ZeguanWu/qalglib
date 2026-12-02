import QCertBench.ADVPOS.Basic
import QCertBench.HELSTROM.Sanity
import QCertBench.TRACEDIST.Pure

/-!
# ADVPOS: `Amb02` Lemma 1, from the Holevo–Helstrom bound

The claims `FinalOverlap` and `Lemma1`. The library's edge says that `helstrom` gives Lemma 1, and this
is that route; the source's own proof is a direct Cauchy–Schwarz on an answer register (`ITEM.md`,
"Proof route").

Any measurement `μ` becomes a two-outcome measurement `ν`: report `0` on `a` and `1` otherwise
(`IsMeasurement.coarse` of `HELSTROM.Sanity`). Distinguishing `ψ` from `φ` with error `ε` gives success
probability at least `1 - ε` at equal priors. The Holevo–Helstrom bound and the trace norm of two pure
states (`traceNorm_pureDiff` of `TRACEDIST`) give
`1 - ε ≤ ½ + ¼ · 2√(1 - |⟨ψ|φ⟩|²)`, so `|⟨ψ|φ⟩|² ≤ 1 - (1 - 2ε)² = 4ε(1 - ε)`. The direction of
the inequality is the one the source needs, the amplitudes are complex, and `ε ≤ 1/2` is used for the
squaring step.
-/

namespace QCertBench.ADVPOS

open Matrix Finset QCertBench.DENSITY QCertBench.HELSTROM QCertBench.TRACEDIST
open scoped InnerProductSpace

noncomputable section

/-- **`Amb02` Lemma 1 for vectors**, universe-polymorphic. -/
theorem overlap_le {W α : Type*} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    {μ : α → Matrix W W ℂ} {ψ φ : EuclideanSpace ℂ W} {a b : α} {ε : ℝ}
    (hμ : IsMeasurement μ) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hab : a ≠ b) (hε : ε < 1 / 2)
    (ha : 1 - ε ≤ outcomeProb μ (ketbra ψ) a) (hb : 1 - ε ≤ outcomeProb μ (ketbra φ) b) :
    ‖⟪ψ, φ⟫_ℂ‖ ≤ 2 * √(ε * (1 - ε)) := by
  set g : α → Fin 2 := fun c => if c = a then 0 else 1 with hg
  have hρ := isDensity_ketbra hψ
  have hσ := isDensity_ketbra hφ
  have hν := hμ.coarse g
  -- The coarse measurement reports `0` with at least the probability of `a` on `ψ`.
  have h0 : outcomeProb μ (ketbra ψ) a ≤
      outcomeProb (fun b : Fin 2 => ∑ c with g c = b, μ c) (ketbra ψ) 0 := by
    rw [outcomeProb_coarse]
    exact Finset.single_le_sum (f := fun c => outcomeProb μ (ketbra ψ) c)
      (fun c _ => (outcomeProb_eq hμ hρ c).2) (by simp [hg])
  -- It reports `1` with at least the probability of `b` on `φ`.
  have h1 : outcomeProb μ (ketbra φ) b ≤
      outcomeProb (fun b : Fin 2 => ∑ c with g c = b, μ c) (ketbra φ) 1 := by
    rw [outcomeProb_coarse]
    exact Finset.single_le_sum (f := fun c => outcomeProb μ (ketbra φ) c)
      (fun c _ => (outcomeProb_eq hμ hσ c).2) (by simp [hg, hab.symm])
  have hle := successProb_half_le hν hρ hσ
  have hnorm := traceNorm_pureDiff hψ hφ (zero_le_one (α := ℝ)) (zero_le_one (α := ℝ))
  simp only [Complex.ofReal_one, one_smul] at hnorm
  have hsqrt : √((1 + 1 : ℝ) ^ 2 - 4 * 1 * 1 * ‖⟪ψ, φ⟫_ℂ‖ ^ 2) =
      2 * √(1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2) := by
    rw [show (1 + 1 : ℝ) ^ 2 - 4 * 1 * 1 * ‖⟪ψ, φ⟫_ℂ‖ ^ 2 =
      2 ^ 2 * (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hnorm, hsqrt] at hle
  simp only [successProb] at hle
  have hmain : 1 - 2 * ε ≤ √(1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2) := by linarith
  have hsq : (1 - 2 * ε) ^ 2 ≤ 1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2 :=
    (Real.le_sqrt' (by linarith)).1 hmain
  have hfinal : ‖⟪ψ, φ⟫_ℂ‖ ^ 2 ≤ 2 ^ 2 * (ε * (1 - ε)) := by nlinarith
  have := Real.abs_le_sqrt hfinal
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at this
  exact (le_abs_self _).trans this

theorem finalOverlap_claim : FinalOverlap := by
  intro W α _ _ _ _ μ ψ φ a b ε hμ hψ hφ hab _ hε ha hb
  exact overlap_le hμ hψ hφ hab hε ha hb

lemma norm_rho {W I : Type*} [Fintype W] [DecidableEq W] (A : Algorithm W) (Q : I → Matrix W W ℂ)
    (a : I → ℝ) (t : ℕ) (x y : I) :
    ‖rho A Q a t x y‖ = |a x| * |a y| * ‖⟪A.stateAfter (Q x) t, A.stateAfter (Q y) t⟫_ℂ‖ := by
  rw [rho, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- **`Amb02` Lemma 1**, universe-polymorphic. -/
theorem rho_final_le {W I α : Type*} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    {A : Algorithm W} {Q : I → Matrix W W ℂ} {μ : α → Matrix W W ℂ} {f : I → α} {D : Set I} {ε : ℝ}
    (a : I → ℝ) {x y : I}
    (hQ : ∀ x, Q x ∈ Matrix.unitaryGroup W ℂ) (hμ : IsMeasurement μ) (hε : ε < 1 / 2)
    (hA : ComputesOn A Q μ f D ε) (hx : x ∈ D) (hy : y ∈ D) (hf : f x ≠ f y) :
    ‖rho A Q a A.queries x y‖ ≤ 2 * √(ε * (1 - ε)) * (|a x| * |a y|) := by
  rw [norm_rho, mul_comm]
  have h := overlap_le hμ (A.norm_stateAfter (hQ x) _) (A.norm_stateAfter (hQ y) _) hf hε
    (hA x hx) (hA y hy)
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem lemma1_claim : Lemma1 := by
  intro W I α _ _ _ _ A Q μ f D ε a x y hQ hμ _ hε hA hx hy hf
  exact rho_final_le a hQ hμ hε hA hx hy hf

end

end QCertBench.ADVPOS
