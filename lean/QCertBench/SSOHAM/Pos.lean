import QCertBench.SSOHAM.AMat

/-!
# SSOHAM: the `A > 0` family (`PosFamily`; SSO19 p. 2 and Supp. p. 8, issue SSO-14)

SSO19 asserts "the same bounds for the spectral gap … also hold" without proof; the local derivation: for `A`
with eigenvalues in `[1/κ, 1]` and `s ∈ [0, 1]`, `A(s) = (1 − s)1 + sA` is `g(A)` for `g(u) = (1 − s) + su`
(LTQLSP's `Af_eq_hermFun`), so `A(s) − (1 − s + s/κ)1 = U diag(s(λ_j − 1/κ)) U† ⪰ 0` and `‖A(s)‖ ≤ 1`; LTQLSP's
`norm_act_Af_ge` gives `‖A(s)v‖ ≥ (1 − s + s/κ)‖v‖ ≥ √Δ*(s)‖v‖`, because `(1 − s + s/κ)² = Δ*(s) + 2(1 − s)s/κ`.
Then `Spectral` follows from `spectral_of`, and `|x(0)⟩ = |b⟩`, `|x(1)⟩ = |x⟩` from `A(0) = 1`, `A(1) = A`.
-/

namespace QCertBench.SSOHAM

open Matrix Set QCertBench.CIRCUIT
open QCertBench.LTQLSP (Af gapLB IsPDQLSPMatrix Af_eq_hermFun Af_isHermitian norm_act_Af_ge gapLB_pos isUnit_of_ge
  eigenvalues_mem_spectrum)
open QCertBench.QLSP (solState)
open QCertBench.CAUCHY (hermFun)
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

noncomputable section

variable {n : ℕ}

/-- `g(A) ⪰ 0` when `g ≥ 0` on the eigenvalues of the Hermitian `A`. -/
theorem posSemidef_hermFun {A : Op n} (hA : A.IsHermitian) {g : ℂ → ℂ} (hg : ∀ j, 0 ≤ g (hA.eigenvalues j : ℂ)) :
    (hermFun hA g).PosSemidef := by
  rw [hermFun, Matrix.star_eq_conjTranspose]
  exact (Matrix.PosSemidef.diagonal fun j => hg j).mul_mul_conjTranspose_same _

theorem gapStar_le_gapLB_sq {κ s : ℝ} (hκ : 0 < κ) (hs : s ∈ Icc (0 : ℝ) 1) : gapStar κ s ≤ gapLB κ s ^ 2 := by
  have h : 0 ≤ (1 - s) * (s / κ) := mul_nonneg (by linarith [hs.2]) (div_nonneg hs.1 hκ.le)
  unfold gapStar gapLB
  nlinarith [h]

/-- **`PosFamily`**. -/
theorem posFamily : PosFamily := by
  intro n κ A b hA hb
  have hκ1 : 1 ≤ κ := hA.1.1
  have hκ0 : 0 < κ := by linarith
  have hAh : A.IsHermitian := hA.1.2.1
  have hmem : ∀ j, hAh.eigenvalues j ∈ Icc κ⁻¹ 1 := fun j => hA.2 (eigenvalues_mem_spectrum hAh j)
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · have hg := gapStar_pos hκ0 s
    have hsg : 0 < Real.sqrt (gapStar κ s) := Real.sqrt_pos.2 hg
    have hLB := gapLB_pos hκ1 hs
    have hsqrt : Real.sqrt (gapStar κ s) ≤ gapLB κ s := by
      calc Real.sqrt (gapStar κ s) ≤ Real.sqrt (gapLB κ s ^ 2) :=
            Real.sqrt_le_sqrt (gapStar_le_gapLB_sq hκ0 hs)
        _ = gapLB κ s := Real.sqrt_sq hLB.le
    have hlow : ∀ v : State n, Real.sqrt (gapStar κ s) * ‖v‖ ≤ ‖act (Af A s) v‖ := fun v =>
      (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg v)).trans (norm_act_Af_ge hA hs v)
    have hnorm : ‖Af A s‖ ≤ 1 := by
      rw [Af_eq_hermFun hAh s]
      refine ADIABATIC.norm_hermFun_le hAh _ zero_le_one fun j => ?_
      have hval : ((1 - s : ℝ) : ℂ) + (s : ℂ) * (hAh.eigenvalues j : ℂ) =
          ((1 - s + s * hAh.eigenvalues j : ℝ) : ℂ) := by push_cast; ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h1 := hmem j
      have h2 : s * hAh.eigenvalues j ≤ s := by nlinarith [hs.1, h1.2]
      have h3 : 0 ≤ s * hAh.eigenvalues j := mul_nonneg hs.1 (le_trans (inv_nonneg.2 hκ0.le) h1.1)
      constructor <;> linarith [hs.2]
    have hpsd : (Af A s - ((gapLB κ s : ℝ) : ℂ) • (1 : Op n)).PosSemidef := by
      rw [Af_eq_hermFun hAh s, ← CAUCHY.hermFun_const hAh, ← CAUCHY.hermFun_sub]
      refine posSemidef_hermFun hAh fun j => ?_
      have hval : ((1 - s : ℝ) : ℂ) + (s : ℂ) * (hAh.eigenvalues j : ℂ) - ((gapLB κ s : ℝ) : ℂ) =
          ((s * (hAh.eigenvalues j - κ⁻¹) : ℝ) : ℂ) := by
        unfold gapLB
        push_cast
        ring
      rw [hval]
      exact Complex.zero_le_real.2 (mul_nonneg hs.1 (sub_nonneg.2 (hmem j).1))
    exact ⟨Af_isHermitian hAh s, hpsd, gapStar_le_gapLB_sq hκ0 hs, hlow, isUnit_of_ge hsg hlow,
      norm_inv_le_of_ge hsg hlow, hnorm, spectral_of (Af_isHermitian hAh s) hg hlow hnorm hb,
      fun ψ _ => Vsub_invariant hb (Af_isHermitian hAh s) ψ⟩
  · have h0 : Af A 0 = 1 := by simp [Af]
    rw [xpos, h0, solState, inv_one, act_one, one_apply_eq_self, hb]
    simp
  · have h1 : Af A 1 = A := by simp [Af]
    rw [xpos, h1]

end

end QCertBench.SSOHAM
