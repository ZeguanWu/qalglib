import QCertBench.APPROXTAYLOR.Core66

/-!
# APPROXTAYLOR: Corollary 66

For `ε ≥ B`, `P = 0` satisfies (62)–(64), since `|f| ≤ B` on `[x₀ − r − δ, x₀ + r + δ]`
(APPROXTAYLOR-8). For `ε < B` (so `ε < 1`, as `ε ≤ 1/(2B)`), the construction `core66` is applied to
`u ↦ f(5u)` at `(x₀/5, r/5, δ/5)`, whose interval `[x₀/5 − (r + δ)/5, x₀/5 + (r + δ)/5]` lies in `[−1, 1]`,
and `P(x) = Q(x/5)` (R6, APPROXTAYLOR-2).
-/

namespace QCertBench.APPROXTAYLOR

open Polynomial

noncomputable section

theorem eval_comp_fifth (Q : ℂ[X]) (x : ℝ) :
    (Q.comp (C ((1 / 5 : ℝ) : ℂ) * X)).eval (x : ℂ) = Q.eval ((x / 5 : ℝ) : ℂ) := by
  rw [eval_comp, eval_mul, eval_C, eval_X]
  congr 1
  push_cast
  ring

theorem natDegree_comp_fifth (Q : ℂ[X]) :
    (Q.comp (C ((1 / 5 : ℝ) : ℂ) * X)).natDegree ≤ Q.natDegree := by
  refine natDegree_comp_le.trans ?_
  have : (C ((1 / 5 : ℝ) : ℂ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc Q.natDegree * (C ((1 / 5 : ℝ) : ℂ) * X).natDegree ≤ Q.natDegree * 1 :=
        Nat.mul_le_mul_left _ this
    _ = Q.natDegree := mul_one _

/-- **`GSLW` (arXiv:1806.01838v1) Corollary 66** (R2–R7). -/
theorem corollary66 : Corollary66 := by
  obtain ⟨K, h29⟩ := window29
  refine ⟨5 * (461 + 24 * max K 0), ?_⟩
  intro x₀ r δ hx₀ hr hδ f a B hB hT ε hε hεB
  have hK0 : 0 ≤ 461 + 24 * max K 0 := by have := le_max_right K 0; linarith
  obtain ⟨hδ0, hδr⟩ := hδ
  have hA1 : 1 ≤ max 1 (Real.log (B / ε)) := le_max_left _ _
  have hX0 : 0 ≤ 1 / δ * max 1 (Real.log (B / ε)) := mul_nonneg (by positivity) (by linarith)
  have hfB : ∀ y ∈ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2), ‖f y‖ ≤ B := fun y hy =>
    hT.norm_le' ⟨by linarith [hy.1], by linarith [hy.2]⟩
  by_cases hdeg : B ≤ ε
  · refine ⟨0, ?_, fun x hx => ?_, fun M hM x _ => ?_, hfB, fun x _ => ?_⟩
    · rw [natDegree_zero, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hK0) hX0
    · rw [eval_zero, sub_zero]
      exact (hT.norm_le' ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hdeg
    · rw [eval_zero, norm_zero]
      have := (norm_nonneg _).trans (hM x₀ ⟨by linarith, by linarith⟩)
      linarith
    · rw [eval_zero, norm_zero]
      exact hε.le
  · rw [not_le] at hdeg
    have hε1 : ε < 1 := by
      have h1 : ε * (2 * B) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hεB
      nlinarith
    have hT5 := hT.scale (s := 5) (by norm_num)
    have e5 : (r + δ) / 5 = r / 5 + δ / 5 := by ring
    rw [e5] at hT5
    obtain ⟨Q, hQdeg, hQ62, hQ63, hQ64⟩ := core66 h29 (x₀ := x₀ / 5) (r := r / 5) (δ := δ / 5)
      (by positivity) (by linarith) (by linarith [hx₀.1, hr.2]) (by linarith [hx₀.2, hr.2]) hT5 hε
      hdeg hε1
    refine ⟨Q.comp (C ((1 / 5 : ℝ) : ℂ) * X), ?_, fun x hx => ?_, fun M hM x hx => ?_, hfB,
      fun x hx => ?_⟩
    · have e : 1 / (δ / 5) = 5 * (1 / δ) := by field_simp
      calc ((Q.comp (C ((1 / 5 : ℝ) : ℂ) * X)).natDegree : ℝ) ≤ Q.natDegree := by
            exact_mod_cast natDegree_comp_fifth Q
        _ ≤ (461 + 24 * max K 0) * (1 / (δ / 5) * max 1 (Real.log (B / ε))) := hQdeg
        _ = 5 * (461 + 24 * max K 0) * (1 / δ * max 1 (Real.log (B / ε))) := by rw [e]; ring
    · rw [eval_comp_fifth]
      have h := hQ62 (x / 5) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [show 5 * (x / 5) = x by ring] at h
      exact h
    · rw [eval_comp_fifth]
      refine hQ63 M (fun u hu => ?_) (x / 5) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact hM (5 * u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [eval_comp_fifth]
      refine hQ64 (x / 5) ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, fun h => hx.2 ?_⟩
      exact ⟨by linarith [h.1], by linarith [h.2]⟩

end

end QCertBench.APPROXTAYLOR
