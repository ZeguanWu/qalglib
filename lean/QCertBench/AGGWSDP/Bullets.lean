import QCertBench.AGGWSDP.Lemma6
import QCertBench.AGGWSDP.Sparse

/-!
# AGGWSDP: the two bullets after AGGW17 Lemma 15

"By Lemma 6 and Lemma 15" (p. 23), with `p_j = (b_j, ã_j)` and `c' = c̃ − (r + 1)θ`:
* if `y ∈ P_0(X)` with `Σ_j y_j ≤ r`, Lemma 6 puts `y` in `P̃(ã, c')`, and Lemma 15 gives a 2-sparse `y′` there;
  `N = Σ_j y′_j` is positive (else `y′ = 0`, so `α ≥ 0` and `c' ≤ 0`), and `q = y′/N` has `Σ_j q_j p_j ∈ G_N`;
* if `Σ_j q_j p_j ∈ G_N` with `N ∈ (0, r]`, then `y = Nq ∈ P̃(ã, c') ⊆ P_{4Rrθ}(X)` (Lemma 6), and `Σ_j y_j = N ≤ r`.
-/

namespace QCertBench.AGGWSDP

open Matrix QCertBench.MMW
open scoped ComplexOrder

universe u v

lemma mem_regionG {α c' r : ℝ} {p : ℝ × ℝ} :
    p ∈ regionG α c' r ↔ ∃ N, (0 < N ∧ N ≤ r) ∧ p.1 ≤ α / N ∧ c' / N ≤ p.2 := by
  simp only [regionG, Set.mem_iUnion₂, Set.mem_Ioc, exists_prop, quadrant, Set.mem_ofPred_eq]

section

variable {κ : Type*} [Fintype κ]

/-- `y ∈ P̃(ã, c')` with `N = Σ_j y_j > 0` gives `Σ_j (y_j/N) p_j ∈ G_N ⊆ G`. -/
lemma combo_mem_regionG (b ã y : κ → ℝ) (α r c' : ℝ) (hy : y ∈ approxPolytope b α r ã c')
    (hN : 0 < ∑ j, y j) : combo b ã ((∑ j, y j)⁻¹ • y) ∈ regionG α c' r := by
  obtain ⟨hyb, hyr, hya, -⟩ := hy
  set N := ∑ j, y j with hNdef
  have hN0 : N ≠ 0 := hN.ne'
  refine mem_regionG.2 ⟨N, ⟨hN, hyr⟩, ?_, ?_⟩
  · calc ∑ j, (N⁻¹ • y) j * b j = N⁻¹ * ∑ j, b j * y j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ ≤ N⁻¹ * α := mul_le_mul_of_nonneg_left hyb (inv_nonneg.2 hN.le)
      _ = α / N := by ring
  · calc c' / N = N⁻¹ * c' := by ring
      _ ≤ N⁻¹ * ∑ j, ã j * y j := mul_le_mul_of_nonneg_left hya (inv_nonneg.2 hN.le)
      _ = ∑ j, (N⁻¹ • y) j * ã j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `Σ_j q_j p_j ∈ G_N` with `N ∈ (0, r]`, `q ≥ 0` and `Σ_j q_j = 1` gives `Nq ∈ P̃(ã, c')`. -/
lemma smul_mem_approxPolytope (b ã q : κ → ℝ) (α r c' N : ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hN : 0 < N) (hNr : N ≤ r) (h1 : (combo b ã q).1 ≤ α / N) (h2 : c' / N ≤ (combo b ã q).2) :
    N • q ∈ approxPolytope b α r ã c' := by
  have hN0 : N ≠ 0 := hN.ne'
  have h1' : ∑ j, q j * b j ≤ α / N := h1
  have h2' : c' / N ≤ ∑ j, q j * ã j := h2
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · calc ∑ j, b j * (N • q) j = N * ∑ j, q j * b j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ ≤ N * (α / N) := mul_le_mul_of_nonneg_left h1' hN.le
      _ = α := by field_simp
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hq1, mul_one]
    exact hNr
  · calc c' = N * (c' / N) := by field_simp
      _ ≤ N * ∑ j, q j * ã j := mul_le_mul_of_nonneg_left h2' hN.le
      _ = ∑ j, ã j * (N • q) j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hN.le (hq0 j)

/-- Scaling by a non-zero number keeps the support. -/
lemma supp_smul (y : κ → ℝ) {c : ℝ} (hc : c ≠ 0) : supp (c • y) = supp y := by
  apply Finset.filter_congr
  intro j _
  simp [hc]

end

/-- **The two bullets after AGGW17 Lemma 15.** -/
theorem bullets : Bullets.{u, v} := by
  intro ι κ _ _ _ P X R r α θ ã ctil hH hA hC hX htr hR hr hθ hap
  obtain ⟨h6a, h6b⟩ := lemma6 ι κ P X R r α θ ã ctil hH hA hC hX htr hR hr hθ hap
  set c' := ctil - (r + 1) * θ with hc'
  refine ⟨fun hcase ⟨y, hy⟩ => ?_, fun hempty q hq0 hq1 hG => ?_⟩
  · obtain ⟨y', hy', h2, -⟩ := lemma15 κ P.b ã α r c' y (h6a hy)
    have hN : 0 < ∑ j, y' j := by
      obtain ⟨hyb, -, hya, hy0⟩ := hy'
      by_contra hcon
      have hz : ∀ j, y' j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hy0 j).1
          (le_antisymm (not_lt.1 hcon) (Finset.sum_nonneg fun j _ => hy0 j)) j (Finset.mem_univ j)
      simp only [hz, mul_zero, Finset.sum_const_zero] at hyb hya
      rcases hcase with h | h <;> linarith
    refine ⟨(∑ j, y' j)⁻¹ • y', fun j => ?_, ?_, ?_, combo_mem_regionG _ _ _ _ _ _ hy' hN⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hN.le) (hy'.2.2.2 j)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hN.ne'
    · rw [twoSparse_iff, supp_smul _ (inv_ne_zero hN.ne'), ← twoSparse_iff]
      exact h2
  · obtain ⟨N, ⟨hN, hNr⟩, h1, h2⟩ := mem_regionG.1 hG
    have hy := smul_mem_approxPolytope P.b ã q α r c' N hq0 hq1 hN hNr h1 h2
    have hm : N • q ∈ P.polytope α (4 * R * r * θ) X ∩ sumAtMost r := ⟨h6b hy, hy.2.1⟩
    rw [hempty] at hm
    exact hm

end QCertBench.AGGWSDP
