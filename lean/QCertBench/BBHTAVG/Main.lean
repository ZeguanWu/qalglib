import QCertBench.BBHTAVG.Trig
import QCertBench.BBHTAVG.Register
import QCertBench.ROT2.Main

/-!
# BBHTAVG: main theorem

BBHT Lemma 2: `|Ψ₀⟩ = sin θ g + cos θ b` for unit vectors `g`, `b`, because `‖P_K Ψ₀‖² = t/N`.
Item `ROT2`'s rotation (the library edge `bbhtavg` → `rot2`) then gives the probability
`sin²((2j + 1)θ)` after `j` iterations (BBHT's `t k_j²`, Eq. (3)), and `Average` finishes.
-/

namespace QCertBench.BBHTAVG

open scoped InnerProductSpace

variable {N : ℕ}

/-- If `sin(2θ) ≠ 0` then neither `sin θ` nor `cos θ` vanishes. -/
theorem sin_cos_ne_zero {θ : ℝ} (h : Real.sin (2 * θ) ≠ 0) :
    Real.sin θ ≠ 0 ∧ Real.cos θ ≠ 0 := by
  rw [Real.sin_two_mul] at h
  exact ⟨fun h0 => h (by simp [h0]), fun h0 => h (by simp [h0])⟩

/-- **BBHT's `t k_j² = sin²((2j + 1)θ)`** (p. 3, from Eq. (3)): the probability of a solution after
`j` iterations. -/
theorem solutionProb_iterate (A : Finset (Fin N)) {θ : ℝ}
    (hθ : Real.sin θ ^ 2 = (A.card : ℝ) / N) (h2θ : Real.sin (2 * θ) ≠ 0) (j : ℕ) :
    solutionProb A ((groverIteration A ^ j) (initialState N)) =
      Real.sin ((2 * j + 1) * θ) ^ 2 := by
  obtain ⟨hs, hc⟩ := sin_cos_ne_zero h2θ
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp only [Nat.cast_zero, div_zero] at hθ
      exact absurd ((pow_eq_zero_iff two_ne_zero).mp hθ) hs
    · exact h0
  set K := solutionSpace A with hK
  set ψ := initialState N with hψ
  have hgood : ‖ROT2.good K ψ‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [hθ, ← solutionProb_initialState A]
    exact (solutionProb_eq_succProb A ψ).symm
  have hbad : ‖ROT2.bad K ψ‖ ^ 2 = Real.cos θ ^ 2 := by
    have h := ROT2.norm_sq_eq (𝕜 := ℂ) K ψ
    rw [norm_initialState hN, ROT2.succProb, hgood] at h
    rw [Real.cos_sq']
    linarith
  -- The unit vectors of the rotation.
  have hunit : ∀ (x : Register N) (s : ℝ), s ≠ 0 → ‖x‖ ^ 2 = s ^ 2 →
      ‖((1 / s : ℝ) : ℂ) • x‖ = 1 := fun x s hs hx => by
    have h : ‖x‖ = |s| := by
      rw [← Real.sqrt_sq (norm_nonneg x), hx, Real.sqrt_sq_eq_abs]
    rw [norm_smul, Complex.norm_real, h, Real.norm_eq_abs, abs_div, abs_one, one_div,
      inv_mul_cancel₀ (abs_ne_zero.mpr hs)]
  set g : Register N := ((1 / Real.sin θ : ℝ) : ℂ) • ROT2.good K ψ with hg
  set b : Register N := ((1 / Real.cos θ : ℝ) : ℂ) • ROT2.bad K ψ with hb
  have hgK : g ∈ K := K.smul_mem _ (ROT2.good_mem K ψ)
  have hbK : b ∈ Kᗮ := Kᗮ.smul_mem _ (ROT2.bad_mem K ψ)
  have hg1 : ‖g‖ = 1 := hunit _ _ hs hgood
  have hb1 : ‖b‖ = 1 := hunit _ _ hc hbad
  have hscale : ∀ (x : Register N) (s : ℝ), s ≠ 0 →
      (s : ℂ) • ((1 / s : ℝ) : ℂ) • x = x := fun x s hs => by
    rw [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hs, Complex.ofReal_one, one_smul]
  have hsplit : ψ = (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b := by
    rw [hg, hb, hscale _ _ hs, hscale _ _ hc, ROT2.good_add_bad]
  have hrot := ((ROT2.rotation_proof ℂ (Register N)) K g b ψ θ hgK hbK hg1 hb1 hsplit).2 j
  have hit : (groverIteration A ^ j) ψ =
      ((Real.sin ((2 * j + 1) * θ) : ℝ) : ℂ) • g + ((Real.cos ((2 * j + 1) * θ) : ℝ) : ℂ) • b :=
    hrot
  rw [hit]
  exact solutionProb_comb A hgK hbK hg1 _ _

/-- **BBHT Lemma 2**. -/
theorem lemma2_proof : Lemma2 := by
  intro N A θ m hθ hm h2θ
  exact average_proof θ m _ hm h2θ fun j _ => solutionProb_iterate A hθ h2θ j

/-- The statement of item `BBHTAVG`. -/
theorem statement : Statement :=
  ⟨lemma1_proof, lemma1Special_proof, average_proof, lemma2_proof⟩

end QCertBench.BBHTAVG
