import QCertBench.BBHTAVG.Statement

/-!
# BBHTAVG: the cosine sums and the average

BBHT (arXiv:quant-ph/9605034v1) §4, p. 3: Lemma 1, "proved by straightforward algebra" (here by
induction on `m` with the angle-addition formulas), and the display in the proof of Lemma 2, which
gives the block's form `Average`.
-/

namespace QCertBench.BBHTAVG

/-- Lemma 1 with `sin β` cleared. This form also holds for `m = 0` and for `sin β = 0`. -/
theorem sum_cos_mul_sin (α β : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, Real.cos (α + 2 * β * j)) * Real.sin β =
      Real.sin (m * β) * Real.cos (α + (m - 1) * β) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : α + (m - 1) * β = (α + m * β) - β := by ring
    have h2 : α + 2 * β * m = (α + m * β) + m * β := by ring
    have h3 : ((m + 1 : ℕ) : ℝ) * β = m * β + β := by
      push_cast
      ring
    have h4 : α + (((m + 1 : ℕ) : ℝ) - 1) * β = α + m * β := by
      push_cast
      ring
    rw [h1, h2, h3, h4]
    generalize α + m * β = A
    generalize (m : ℝ) * β = u
    rw [Real.cos_sub, Real.cos_add, Real.sin_add]
    ring

/-- **BBHT Lemma 1**, first display. -/
theorem lemma1_proof : Lemma1 := fun α β m _ hβ =>
  (eq_div_iff hβ).mpr (sum_cos_mul_sin α β m)

/-- **BBHT Lemma 1**, second display. -/
theorem lemma1Special_proof : Lemma1Special := by
  intro α m hm hα
  have h := lemma1_proof α α m hm hα
  have hsum : ∀ j : ℕ, Real.cos ((2 * j + 1) * α) = Real.cos (α + 2 * α * j) := fun j => by
    congr 1
    ring
  have h1 : α + (m - 1) * α = m * α := by ring
  have h2 : 2 * (m : ℝ) * α = 2 * (m * α) := by ring
  simp only [hsum]
  rw [h, h1, h2, Real.sin_two_mul]
  field_simp

/-- `sin²x = 1/2 − cos(2x)/2`. -/
theorem sin_sq_half (x : ℝ) : Real.sin x ^ 2 = 1 / 2 - Real.cos (2 * x) / 2 := by
  rw [Real.cos_two_mul, Real.cos_sq']
  ring

/-- The display in the proof of Lemma 2. -/
theorem average_sin_sq (θ : ℝ) (m : ℕ) (hm : 0 < m) (hθ : Real.sin (2 * θ) ≠ 0) :
    average m (fun j => Real.sin ((2 * j + 1) * θ) ^ 2) = closedForm m θ := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc := lemma1Special_proof (2 * θ) m hm hθ
  have hsum : ∑ j ∈ Finset.range m, (1 / (m : ℝ)) * Real.sin ((2 * j + 1) * θ) ^ 2 =
      1 / 2 - (1 / (2 * m)) * ∑ j ∈ Finset.range m, Real.cos ((2 * j + 1) * (2 * θ)) := by
    have hterm : ∀ j : ℕ, (1 / (m : ℝ)) * Real.sin ((2 * j + 1) * θ) ^ 2 =
        (1 / (m : ℝ)) * (1 / 2) - (1 / (2 * m)) * Real.cos ((2 * j + 1) * (2 * θ)) := fun j => by
      have h : 2 * ((2 * (j : ℝ) + 1) * θ) = (2 * j + 1) * (2 * θ) := by ring
      rw [sin_sq_half, h]
      field_simp
    simp only [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum, nsmul_eq_mul]
    generalize ∑ j ∈ Finset.range m, Real.cos ((2 * (j : ℝ) + 1) * (2 * θ)) = S
    field_simp
  rw [average, hsum, hc, closedForm]
  have h : 2 * (m : ℝ) * (2 * θ) = 4 * m * θ := by ring
  rw [h]
  field_simp
  ring

/-- `sin(4mθ) / (4m sin(2θ)) ≤ 1 / (4m sin(2θ)) ≤ 1/4`. -/
theorem quarter_le_closedForm (θ : ℝ) (m : ℕ) (hs : 0 < Real.sin (2 * θ))
    (hm : 1 / Real.sin (2 * θ) ≤ m) : 1 / 4 ≤ closedForm m θ := by
  have h1 : 1 ≤ m * Real.sin (2 * θ) := (div_le_iff₀ hs).mp hm
  have hms : 0 < m * Real.sin (2 * θ) := by linarith
  have h4 : 0 < 4 * m * Real.sin (2 * θ) := by linarith
  have h2 : Real.sin (4 * m * θ) / (4 * m * Real.sin (2 * θ)) ≤
      1 / (4 * m * Real.sin (2 * θ)) :=
    div_le_div_of_nonneg_right (Real.sin_le_one _) h4.le
  have h3 : 1 / (4 * m * Real.sin (2 * θ)) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  rw [closedForm]
  linarith

/-- **Library block `bbhtavg`**. -/
theorem average_proof : Average := by
  intro θ m p hm hθ hp
  have h : average m p = closedForm m θ := by
    rw [← average_sin_sq θ m hm hθ]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hp j (Finset.mem_range.mp hj)]
  exact ⟨h, fun hs hle => h ▸ quarter_le_closedForm θ m hs hle⟩

end QCertBench.BBHTAVG
