import QCertBench.SPANALG.Statement
import QCertBench.ADVGEN.Main
import QCertBench.ADVGEN.Sanity

/-!
# SPANALG: the lower bound of Theorem 1.4

Proof module. The source takes `Q(f) = Ω(Adv^±(f))` from [HLS07] (its Theorem 2.6); here it comes from
item `ADVGEN` (`theorem2_claim`, Boolean output), with `ε = 1/10` (Definition 2.5).

* `advPMCost_one_le_advPM`: the source's `Adv^±` (Definition 2.4, real symmetric `Γ` with
  `‖Γ ∘ Δ_j‖ ≤ 1`) is at most `ADVGEN`'s `advPM` (Hermitian `Γ`, the ratio `‖Γ‖ / max_j ‖Γ ∘ D_j‖`).
* `advConstant_tenth`: the constant is `(1 − 2√(1/10 · 9/10))/2 = 1/5`.
* `theorem14Lower_claim`.
-/

namespace QCertBench.SPANALG

open Matrix Finset QCertBench.ADVGEN QCertBench.ADVPOS QCertBench.HELSTROM
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **`Adv^±_{1⃗}(f) ≤ ADV^±(f)`**: a feasible `Γ` of Definition 2.4 has `max_j ‖Γ ∘ Δ_j‖ ≤ 1`, so its ratio
is at least `‖Γ‖`. -/
theorem advPMCost_one_le_advPM {P L α : Type} [Fintype P] [DecidableEq L] {S : Finset (P → L)}
    (f : S → α) : advPMCost (fun _ => (1 : ℝ)) f ≤ advPM f := by
  have h0 : 0 ≤ advPM f := by
    by_cases hc : ∃ x y, f x ≠ f y
    · exact (advIsMax_claim P L α S f hc).2.le
    · push Not at hc
      have he : advPMRatios f = ∅ := by
        ext r
        simp only [advPMRatios, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨Γ, hΓ, hne, -⟩
        exact hne (by ext x y; exact hΓ.2 x y (hc x y))
      unfold advPM
      rw [he, Real.sSup_empty]
  refine Real.sSup_le (fun r hr => ?_) h0
  obtain ⟨Γ, ⟨hadv, hne, -⟩, hmask, rfl⟩ := hr
  have hc : ∃ x y, f x ≠ f y := by
    by_contra h
    push Not at h
    exact hne (by ext x y; exact hadv.2 x y (h x y))
  have hmax := advIsMax_claim P L α S f hc
  have hpos := denominatorPos_claim P L α S f Γ hadv hne
  have hle1 : maskedMax Γ ≤ 1 := Real.iSup_le (fun j => hmask j) zero_le_one
  have hratio : advRatio Γ ≤ advPM f := hmax.1.2 ⟨Γ, hadv, hne, rfl⟩
  calc ‖Γ‖ ≤ ‖Γ‖ / maskedMax Γ := le_div_self (norm_nonneg _) hpos hle1
    _ = advRatio Γ := rfl
    _ ≤ advPM f := hratio

lemma advConstant_tenth : advConstant (1 / 10) = 1 / 5 := by
  unfold advConstant
  rw [show (1 : ℝ) / 10 * (1 - 1 / 10) = (3 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem theorem14Lower_claim : Theorem14Lower := by
  refine ⟨advConstant (1 / 10), by rw [advConstant_tenth]; norm_num, ?_⟩
  intro n Z _ _ D f A μ hμ hA
  have hA' : ComputesOn A (fun x : D => rootPhaseQuery Z x.1) μ f Set.univ (1 / 10) ∨
      ComputesOn A (fun x : D => xorQuery Z x.1) μ f Set.univ (1 / 10) := by
    have hq : (fun x : D => rootPhaseQuery Z x.1) = fun x : D => phaseQuery Z x.1 :=
      funext fun x => rootPhaseQuery_two x.1
    rw [hq]
    exact hA
  have h2 := (theorem2_claim (Fin n) Z (Fin 2) 2 D f A μ (1 / 10) hμ (by norm_num) (by norm_num)
    hA').2 (by simp)
  have hC : 0 ≤ advConstant (1 / 10) := by rw [advConstant_tenth]; norm_num
  exact le_trans (mul_le_mul_of_nonneg_left (advPMCost_one_le_advPM f) hC) h2

end

end QCertBench.SPANALG
