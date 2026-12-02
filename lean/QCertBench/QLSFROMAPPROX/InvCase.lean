import QCertBench.QLSFROMAPPROX.OpFun

/-!
# QLSFROMAPPROX: the case `f(x) = 1/x`

CKS p. 10, after Corollary 10: on `D_κ`, `|1/x| ≥ 1` (`one_le_abs_inv`: `0 < |x| ≤ 1`); the QLSP promise puts the
spectrum in `D_κ` (`spectrum_subset`), so no eigenvalue is `0`, and `(1/x)(A) · A = (1/x · x)(A) = I`
(`funOf_inv_eq`, with `A = id(A)` by item CAUCHY's `hermFun_id`); the lower transfer then gives `‖A⁻¹b‖ ≥ ‖b‖`.
-/

namespace QCertBench.QLSFROMAPPROX

open QCertBench.CIRCUIT Matrix

noncomputable section

/-- **`|1/x| ≥ 1` on `D_κ`.** -/
lemma one_le_abs_inv {κ x : ℝ} (hκ : 1 ≤ κ) (hx : x ∈ APPROXINV.domainD κ) : 1 ≤ |1 / x| := by
  have hk : 0 < 1 / κ := by positivity
  have h : 0 < |x| ∧ |x| ≤ 1 := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨abs_pos.2 (by linarith : x < 0).ne, abs_le.2 ⟨h1, by linarith⟩⟩
    · exact ⟨abs_pos.2 (by linarith : 0 < x).ne', abs_le.2 ⟨by linarith, h2⟩⟩
  rw [abs_div, abs_one, le_div_iff₀ h.1, one_mul]
  exact h.2

/-- **The QLSP promise puts the spectrum in `D_κ`** (`κ⁻¹ = 1/κ`). -/
lemma spectrum_subset {s : ℕ} {κ : ℝ} {A : Op s} (h : QLSP.IsQLSPMatrix κ A) :
    spectrum ℝ A ⊆ APPROXINV.domainD κ := by
  intro x hx
  simpa only [APPROXINV.domainD, one_div] using h.2.2 hx

/-- **`(1/x)(A) = A⁻¹`** under the QLSP promise. -/
lemma funOf_inv_eq {s : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) {A : Op s} (hA : A.IsHermitian) (h : QLSP.IsQLSPMatrix κ A) :
    funOf hA (fun x => ((1 / x : ℝ) : ℂ)) = A⁻¹ := by
  have hne : ∀ j, hA.eigenvalues j ≠ 0 := fun j h0 => by
    have hm := spectrum_subset h (eigenvalue_mem_spectrum hA j)
    rw [h0] at hm
    have h1 := one_le_abs_inv hκ hm
    norm_num at h1
  have hid : funOf hA (fun x => (x : ℂ)) = A := by
    rw [funOf, CAUCHY.hermFun_congr hA (g' := fun u => u) (fun j => by simp only [Complex.ofReal_re])]
    exact CAUCHY.hermFun_id hA
  have hmul : funOf hA (fun x => ((1 / x : ℝ) : ℂ)) * funOf hA (fun x => (x : ℂ)) = 1 := by
    rw [funOf_mul, funOf_congr hA (g' := fun _ => 1) (fun j => ?_)]
    · exact CAUCHY.hermFun_one hA
    · show ((1 / hA.eigenvalues j : ℝ) : ℂ) * (hA.eigenvalues j : ℂ) = 1
      rw [one_div, Complex.ofReal_inv]
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hne j))
  rw [hid] at hmul
  exact (Matrix.inv_eq_left_inv hmul).symm

/-- **The case `f(x) = 1/x`.** -/
theorem invCase : InvCase := by
  intro κ hκ
  refine ⟨fun x hx => one_le_abs_inv hκ hx, fun s A hA h => ?_⟩
  have hinv := funOf_inv_eq hκ hA h
  refine ⟨spectrum_subset h, hinv, fun b => by rw [hinv]; rfl, fun b hb => ?_⟩
  rw [← hinv]
  calc (1 : ℝ) = ‖b‖ := hb.symm
    _ ≤ _ := norm_le_norm_funOf_apply hA _ (fun j => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact one_le_abs_inv hκ (spectrum_subset h (eigenvalue_mem_spectrum hA j))) b

end

end QCertBench.QLSFROMAPPROX
