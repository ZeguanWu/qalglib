import QCertBench.AAUNK.Basic
import QCertBench.BBHTAVG.Trig

/-!
# AAUNK: BHMT Eq. (9), corrected

`eq9_proof : Eq9Corrected`. BBHT Lemma 1 with `α = 6θ`, `β = 2θ` gives the average over
`j ∈ {1, …, M}` (`items/BBHTAVG/ITEM.md`, issue BBHTAVG-2), and `sin 2θ ≥ √a` for `a ≤ 3/4`.

`failProb_le` is BHMT's "fails with probability at most `p₀`" for `M ≥ 1/(c₀√a)`, with the two cases
of the sketch: step 7 for `a < 3/4`, step 3 for `a ≥ 3/4`.
-/

namespace QCertBench.AAUNK

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix

noncomputable section

variable {n : ℕ}

lemma sum_Icc_eq_range (f : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, f j = ∑ k ∈ Finset.range M, f (k + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- **The shifted average** (a helper; no source states it): the average of `sin²((2j + 1)θ)` over
`j ∈ {1, …, M}` is at least `1/2 − 1/(2M sin 2θ)`. -/
theorem shifted_average {θ : ℝ} (hs : 0 < Real.sin (2 * θ)) {M : ℕ} (hM : 0 < M) :
    1 / 2 - 1 / (2 * M * Real.sin (2 * θ)) ≤
      ∑ j ∈ Finset.Icc 1 M, (1 / (M : ℝ)) * Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set S := ∑ k ∈ Finset.range M, Real.cos (6 * θ + 2 * (2 * θ) * k) with hS
  have hterm : ∀ k : ℕ, (1 / (M : ℝ)) * Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) ^ 2 =
      1 / (2 * M) - (1 / (2 * M)) * Real.cos (6 * θ + 2 * (2 * θ) * k) := fun k => by
    rw [BBHTAVG.sin_sq_half]
    have : 2 * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) = 6 * θ + 2 * (2 * θ) * k := by
      push_cast
      ring
    rw [this]
    field_simp
  have hsum : ∑ j ∈ Finset.Icc 1 M, (1 / (M : ℝ)) * Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 =
      1 / 2 - S / (2 * M) := by
    rw [sum_Icc_eq_range (fun j => (1 / (M : ℝ)) * Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2)]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hprod : S * Real.sin (2 * θ) ≤ 1 := by
    rw [hS, BBHTAVG.sum_cos_mul_sin]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_one_of_le (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have hS1 : S ≤ 1 / Real.sin (2 * θ) := (le_div_iff₀ hs).2 hprod
  rw [hsum]
  have hdiv : S / (2 * M) ≤ 1 / (2 * M * Real.sin (2 * θ)) := by
    rw [div_le_iff₀ (by positivity)]
    calc S ≤ 1 / Real.sin (2 * θ) := hS1
      _ = 1 / (2 * M * Real.sin (2 * θ)) * (2 * M) := by field_simp
  linarith

/-- **BHMT Eq. (9), corrected.** -/
theorem eq9_proof : Eq9Corrected := by
  intro n U χ hU ha0 ha34 M hM
  set a := goodProb χ (act U (ket 0)) with ha
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hroot : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hroot1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  set θ := Real.arcsin (Real.sqrt a) with hθ
  have hsin : Real.sin θ = Real.sqrt a := Real.sin_arcsin (by linarith) hroot1
  have hsq : Real.sin θ ^ 2 = a := by rw [hsin, Real.sq_sqrt ha0.le]
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr hroot
  have hθ1 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hcos0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθ1
  have hcos : 1 / 2 ≤ Real.cos θ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hsin2 : Real.sqrt a ≤ Real.sin (2 * θ) := by
    rw [Real.sin_two_mul, hsin]
    nlinarith
  have hs2 : 0 < Real.sin (2 * θ) := lt_of_lt_of_le hroot hsin2
  have hp : ∀ j : ℕ, goodProb χ (attemptState U χ j) = Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 :=
    fun j => measureAfter_proof n U χ hU ha0 (by linarith) θ hsq hθ0.le hθ1 j
  have hstep : stepSevenProb U χ M =
      ∑ j ∈ Finset.Icc 1 M, (1 / (M : ℝ)) * Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [hp]
  rw [hstep]
  refine le_trans ?_ (shifted_average hs2 hM)
  have hdiv : 1 / (2 * M * Real.sin (2 * θ)) ≤ 1 / (2 * M * Real.sqrt a) :=
    one_div_le_one_div_of_le (by positivity) (by
      exact mul_le_mul_of_nonneg_left hsin2 (by positivity))
  have heq : 1 / 2 * (1 - 1 / (M * Real.sqrt a)) = 1 / 2 - 1 / (2 * M * Real.sqrt a) := by
    field_simp
  rw [heq]
  linarith

/-- BHMT's failure bound, with their `c₀` and `p₀ = (1 + c₀)/2`: a round with `M ≥ 1/(c₀√a)` fails
with probability at most `p₀`. For `a < 3/4` this is step 7 (Eq. (9), corrected); for `a ≥ 3/4` it
is step 3 alone, where the sketch gives no bound (AA-1). -/
theorem failProb_le {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    (ha0 : 0 < goodProb χ (act U (ket 0))) {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ} (hM : 0 < M)
    (hbig : 1 / (c₀ * Real.sqrt (goodProb χ (act U (ket 0)))) ≤ M) :
    failProb U χ M ≤ (1 + c₀) / 2 := by
  set a := goodProb χ (act U (ket 0)) with ha
  have ha1 : a ≤ 1 := goodProb_le_one (norm_act_ket_zero hU) χ
  have hA0 := stepSevenProb_nonneg U χ M
  have hA1 := stepSevenProb_le_one hU χ hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [failProb, ← ha]
  by_cases h34 : a < 3 / 4
  · have h9 := eq9_proof n U χ hU ha0 h34 M hM
    rw [← ha] at h9
    have hroot : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    have hsmall : 1 / (M * Real.sqrt a) ≤ c₀ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hbig
      linarith
    have hA : 1 - stepSevenProb U χ M ≤ (1 + c₀) / 2 := by linarith
    calc (1 - a) * (1 - stepSevenProb U χ M)
        ≤ 1 * (1 - stepSevenProb U χ M) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (1 + c₀) / 2 := by linarith
  · rw [not_lt] at h34
    calc (1 - a) * (1 - stepSevenProb U χ M)
        ≤ (1 - a) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ (1 + c₀) / 2 := by linarith

end

end QCertBench.AAUNK
