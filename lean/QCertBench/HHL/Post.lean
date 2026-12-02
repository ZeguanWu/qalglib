import QCertBench.HHL.Exact

/-!
# HHL: (A7)–(A9) and the QLSP link

`f(A)|b⟩ = ∑_j f(λ_j) β_j |u_j⟩` (`act_cfc`), so the `{well, ill}` part of `U|b⟩` is
`|0⟩(f(A)|b⟩|well⟩ + g(A)|b⟩|ill⟩)` and `‖f(A)b‖² = ∑_j |β_j|² f(λ_j)²` (`norm_act_cfc_sq`). In the
well-conditioned subspace `f(λ_j) = 1/(2κλ_j)` and `g(λ_j) = 0` wherever `β_j ≠ 0`, so
`f(A)|b⟩ = (1/2κ)A⁻¹|b⟩` (`A⁻¹ = U diag(1/λ) U†`, `inv_eq`), `g(A)|b⟩ = 0`, and with `λ_j ≤ 1`,
`f(λ_j)² ≥ 1/(4κ²)`.
-/

namespace QCertBench.HHL

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {n : ℕ}

lemma act_eq_mulVec (M : Op n) (b : State n) : (act M b).ofLp = M *ᵥ b.ofLp := by
  funext x
  rw [act_apply]
  rfl

lemma act_cfc {A : Op n} (hA : A.IsHermitian) (f : ℝ → ℝ) (b : State n) :
    (act (hA.cfc f) b).ofLp =
      fun x => ∑ j, ((f (hA.eigenvalues j) : ℝ) : ℂ) * beta hA b j * hA.eigenvectorBasis j x := by
  funext x
  rw [act_eq_mulVec, cfc_mulVec]
  simp_rw [beta_eq_coef]

lemma act_inv {A : Op n} (hA : A.IsHermitian) (hdet : IsUnit A.det) (b : State n) :
    (act A⁻¹ b).ofLp = fun x => ∑ j, (((hA.eigenvalues j)⁻¹ : ℝ) : ℂ) * beta hA b j *
      hA.eigenvectorBasis j x := by
  funext x
  rw [act_eq_mulVec, inv_eq hA hdet, conj_diag_mulVec]
  simp_rw [beta_eq_coef]

lemma norm_act_cfc_sq {A : Op n} (hA : A.IsHermitian) (f : ℝ → ℝ) (b : State n) :
    ‖act (hA.cfc f) b‖ ^ 2 = ∑ j, ‖beta hA b j‖ ^ 2 * f (hA.eigenvalues j) ^ 2 := by
  have h := norm_sq_eq_sum (act (hA.cfc f) b)
  have hg := gram1 hA (fun j => ((f (hA.eigenvalues j) : ℝ) : ℂ) * beta hA b j)
    (fun j => ((f (hA.eigenvalues j) : ℝ) : ℂ) * beta hA b j)
  simp only at hg
  simp only [act_cfc hA f b] at h
  rw [hg] at h
  have h2 : ∑ j, star (((f (hA.eigenvalues j) : ℝ) : ℂ) * beta hA b j) *
      (((f (hA.eigenvalues j) : ℝ) : ℂ) * beta hA b j) =
      ((∑ j, ‖beta hA b j‖ ^ 2 * f (hA.eigenvalues j) ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul_self_c, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    push_cast
    ring
  rw [h2] at h
  exact_mod_cast h

/-- **The claim `Postselect`.** -/
theorem postselect : Postselect := by
  intro n A hA κ hκ T hT b
  refine ⟨fun p hp => ?_, ?_, fun hwc hdet => ?_⟩
  · -- (A7)–(A8)
    obtain ⟨⟨k, x⟩, s⟩ := p
    simp only [ideal, PiLp.toLp_apply]
    split_ifs with hk hs
    · subst hs
      rw [act_cfc]
      exact Finset.sum_congr rfl fun j _ => by
        rw [(flagState_apply κ (hA.eigenvalues j)).2.1]; ring
    · have hs' : s = ill := by
        fin_cases s
        · exact absurd rfl hp
        · exact absurd rfl hs
        · rfl
      subst hs'
      rw [act_cfc]
      exact Finset.sum_congr rfl fun j _ => by
        rw [(flagState_apply κ (hA.eigenvalues j)).2.2]; ring
    · rfl
  · -- (A9)
    rw [norm_act_cfc_sq, norm_act_cfc_sq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · -- the well-conditioned case
    have hterm : ∀ j, beta hA b j ≠ 0 → 1 / κ ≤ hA.eigenvalues j := by
      intro j hj
      by_contra h
      exact hj (hwc j (not_le.1 h))
    have hfA : act (hA.cfc (filterF κ)) b = ((1 / (2 * κ) : ℝ) : ℂ) • act A⁻¹ b := by
      ext x
      rw [PiLp.smul_apply, act_cfc, act_inv hA hdet]
      simp only
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : beta hA b j = 0
      · rw [hj]; ring
      · rw [(filter_high (hterm j hj)).1]
        have hl : hA.eigenvalues j ≠ 0 := by
          have := hterm j hj
          have : 0 < hA.eigenvalues j := lt_of_lt_of_le (by positivity) this
          exact this.ne'
        push_cast
        field_simp
    have hgA : act (hA.cfc (filterG κ)) b = 0 := by
      ext x
      rw [act_cfc]
      simp only [WithLp.ofLp_zero, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : beta hA b j = 0
      · rw [hj]; ring
      · rw [(filter_high (hterm j hj)).2]; simp
    refine ⟨hfA, hgA, fun hb hle => ⟨?_, ?_⟩⟩
    · -- p ≥ 1/(4κ²)
      rw [norm_act_cfc_sq]
      have hpar := sum_norm_beta hA b
      rw [hb, one_pow] at hpar
      calc 1 / (4 * κ ^ 2) = ∑ j, ‖beta hA b j‖ ^ 2 * (1 / (4 * κ ^ 2)) := by
            rw [← Finset.sum_mul, hpar, one_mul]
        _ ≤ ∑ j, ‖beta hA b j‖ ^ 2 * filterF κ (hA.eigenvalues j) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj : beta hA b j = 0
            · rw [hj]; simp
            · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have h1 := hterm j hj
              have h2 := hle j
              have hl : 0 < hA.eigenvalues j := lt_of_lt_of_le (by positivity) h1
              rw [(filter_high h1).1, div_pow, one_pow, mul_pow, mul_pow]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have : hA.eigenvalues j ^ 2 ≤ 1 := by nlinarith
              nlinarith [sq_nonneg κ]
    · -- the postselected state is QLSP's target
      rw [hfA, QLSP.solState, norm_smul, smul_smul]
      congr 1
      have hc : (0 : ℝ) < 1 / (2 * κ) := by positivity
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      push_cast
      rw [mul_inv, mul_comm ((1 / (2 * (κ : ℂ)))⁻¹), mul_assoc, inv_mul_cancel₀ (by
        have : ((1 / (2 * κ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
        simpa using this), mul_one]

end

end QCertBench.HHL
