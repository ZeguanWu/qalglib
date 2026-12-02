import QCertBench.DISCADIAB.OffDiag2

/-!
# DISCADIAB: CAS22 Theorem 15 and Proposition 4

`‖U(m) − U^A(m)‖ = ‖Ω(m) − I‖ ≤` two diagonal sums (94) `+` two off-diagonal sums (100), which is
the bound (80) (`bound15_eq`).
-/

namespace QCertBench.DISCADIAB

open Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- (80) is twice (100) plus twice (94). -/
theorem bound15_eq (T : ℕ) (c₁ c₂ : ℕ → ℝ) (Δ : ℕ → ℕ → ℝ) (m : ℕ) :
    bound15 T c₁ c₂ Δ m = 2 * offBound T c₁ c₂ Δ m + 2 * diagBound T c₁ Δ m := by
  have e1 : (∑ n ∈ Ico 1 m, 4 * (1 / Δ 0 (n + 1) + 2 / Δ 0 n) * D₂ (zArg T c₁ Δ n) *
        D₂ (zArg T c₁ Δ (n - 1))) +
      (∑ n ∈ Ico 1 m, 4 * G₃ T c₁ c₂ Δ (n - 1) / ((T : ℝ) ^ 2 * Δ 1 n)) +
      (∑ n ∈ Ico 1 m, 4 * c₁ n / (Real.pi * T * (1 - Real.cos (Δ 1 n / 2))) *
        D₂ (zArg T c₁ Δ (n - 1))) +
      (∑ n ∈ Ico 1 m, 4 * G₄ T c₁ c₂ Δ (n - 1) / (T * Δ 0 n) * D₂ (zArg T c₁ Δ (n - 1))) =
      2 * ∑ n ∈ Ico 1 m, offTerm T c₁ c₂ Δ n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by unfold offTerm; ring
  have e2 : (∑ n ∈ range m, 24 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ 1 n ^ 2)) +
      (∑ n ∈ range m, 4 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ 1 n ^ 2) * (1 - zArg T c₁ Δ n)⁻¹) =
      2 * diagBound T c₁ Δ m := by
    rw [← Finset.sum_add_distrib, diagBound, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  unfold bound15 offBound
  linear_combination e1 + e2

section Hyp

variable {T : ℕ} {W : ℕ → Matrix ι ι ℂ} {σP : ℕ → Set ℂ} {c₁ c₂ : ℕ → ℝ} {Δ : ℕ → ℕ → ℝ}
  (H : Hyp15 T W σP c₁ c₂ Δ)
include H

/-- **CAS22 Theorem 15** under `Hyp15`. -/
theorem Hyp15.theorem15 {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ T) :
    ‖evolution W m - adiabaticEvolution W σP m‖ ≤ bound15 T c₁ c₂ Δ m := by
  rw [H.norm_sub_eq hm, H.wave_sub_one hm, bound15_eq]
  set P₀ := proj W σP 0
  set Q₀ := 1 - P₀
  -- (87): insert `I = P₀ + Q₀` on both sides of `t(n)`
  have split : ∀ n ∈ Ico 1 (m + 1), tterm W σP n * wave W σP (n - 1) =
      P₀ * tterm W σP n * P₀ * wave W σP (n - 1) + Q₀ * tterm W σP n * Q₀ * wave W σP (n - 1) +
      Q₀ * tterm W σP n * P₀ * wave W σP (n - 1) + P₀ * tterm W σP n * Q₀ * wave W σP (n - 1) := by
    intro n _
    simp only [Q₀]
    noncomm_ring
  rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have dP := H.norm_diag_sum_le hm P₀ (Or.inl rfl)
  have dQ := H.norm_diag_sum_le hm Q₀ (Or.inr rfl)
  have oQP := H.norm_off_sum_le (L := Q₀) (R := P₀) (ε := -1) h1 hm (Or.inl ⟨rfl, rfl, rfl⟩)
  have oPQ := H.norm_off_sum_le (L := P₀) (R := Q₀) (ε := 1) h1 hm (Or.inr ⟨rfl, rfl, rfl⟩)
  calc _ ≤ ‖∑ n ∈ Ico 1 (m + 1), P₀ * tterm W σP n * P₀ * wave W σP (n - 1)‖ +
        ‖∑ n ∈ Ico 1 (m + 1), Q₀ * tterm W σP n * Q₀ * wave W σP (n - 1)‖ +
        ‖∑ n ∈ Ico 1 (m + 1), Q₀ * tterm W σP n * P₀ * wave W σP (n - 1)‖ +
        ‖∑ n ∈ Ico 1 (m + 1), P₀ * tterm W σP n * Q₀ * wave W σP (n - 1)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ diagBound T c₁ Δ m + diagBound T c₁ Δ m + offBound T c₁ c₂ Δ m +
          offBound T c₁ c₂ Δ m := by gcongr
    _ = _ := by ring

end Hyp

/-- **CAS22 Theorem 15.** -/
theorem theorem15 : Theorem15 ι := fun _ _ _ _ _ _ H _ h1 hm => H.theorem15 h1 hm

/-- **CAS22 Proposition 4** (30) and unitarity of `U^A`. -/
theorem proposition4 : Proposition4 ι := fun _ _ _ _ _ _ H _ hm => H.prop4 hm

end QCertBench.DISCADIAB
