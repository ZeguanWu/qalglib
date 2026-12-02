import QCertBench.AGGWSDP.Statement
import QCertBench.MMW.Failure

/-!
# AGGWSDP: AGGW17 Lemma 6

The printed proof (p. 15). With `a_j = Tr(A_j ρ)`, `c = Tr(Cρ)`, `ρ = X/Tr X`:
* `Tr((Σ_j y_jA_j − C)X) = Tr X · Tr((Σ_j y_jA_j − C)ρ)` (`gap_eq_trace_mul`);
* if `y ∈ P_0(X)` and `Σ_j y_j ≤ r`, then `Σ_j ã_jy_j − c̃ ≥ −θ‖y‖₁ − θ ≥ −(r + 1)θ`;
* if `y ∈ P̃(ã, c')`, then `Tr((Σ_j y_jA_j − C)ρ) ≥ −(2 + r + ‖y‖₁)θ ≥ −4rθ` (`r ≥ 1`, `‖y‖₁ ≤ r`), so the gap
  at `X` is at least `−4rθ Tr X ≥ −4Rrθ`. (The printed display has `+c̃` for `−c̃`: `ITEM.md`, R8(a).)
-/

namespace QCertBench.AGGWSDP

open Matrix QCertBench.MMW
open scoped ComplexOrder

universe u v

section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

lemma gap_real_smul (P : SDP ι κ) (y : κ → ℝ) (X : Matrix ι ι ℂ) (c : ℝ) :
    P.gap y (c • X) = c * P.gap y X := by
  simp only [SDP.gap, ip_smul, Finset.mul_sum, mul_sub]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma gap_eq_trace_mul (P : SDP ι κ) (y : κ → ℝ) (X : Matrix ι ι ℂ) (h : 0 < X.trace.re) :
    P.gap y X = X.trace.re * P.gap y (normalized X) := by
  rw [normalized, gap_real_smul, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

/-- `Σ_j ã_j y_j ≥ Σ_j a_j y_j − θ Σ_j y_j` for `y ≥ 0` and `|ã_j − a_j| ≤ θ`. -/
lemma sum_approx_ge (a ã y : κ → ℝ) (θ : ℝ) (hy : ∀ j, 0 ≤ y j) (h : ∀ j, |ã j - a j| ≤ θ) :
    (∑ j, y j * a j) - θ * ∑ j, y j ≤ ∑ j, ã j * y j := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := (abs_le.1 (h j)).1
  nlinarith [hy j]

/-- `Σ_j ã_j y_j ≤ Σ_j a_j y_j + θ Σ_j y_j` for `y ≥ 0` and `|ã_j − a_j| ≤ θ`. -/
lemma sum_approx_le (a ã y : κ → ℝ) (θ : ℝ) (hy : ∀ j, 0 ≤ y j) (h : ∀ j, |ã j - a j| ≤ θ) :
    ∑ j, ã j * y j ≤ (∑ j, y j * a j) + θ * ∑ j, y j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := (abs_le.1 (h j)).2
  nlinarith [hy j]

end

/-- **AGGW17 Lemma 6.** -/
theorem lemma6 : Lemma6.{u, v} := by
  intro ι κ _ _ _ P X R r α θ ã ctil _ _ _ _ htr hR hr hθ hap
  obtain ⟨ha, hc⟩ := hap
  set ρ := normalized X with hρ
  set a : κ → ℝ := fun j => ip (P.A j) ρ
  set c := ip P.C ρ
  have hgapρ : ∀ y, P.gap y ρ = (∑ j, y j * a j) - c := fun y => rfl
  refine ⟨?_, ?_⟩
  · rintro y ⟨⟨⟨hy0, hyb⟩, hyg⟩, hyr⟩
    have hyr' : ∑ j, y j ≤ r := hyr
    have hg : 0 ≤ P.gap y ρ := by
      have h1 : 0 ≤ P.gap y X := by simpa using hyg
      rw [gap_eq_trace_mul P y X htr] at h1
      exact (mul_nonneg_iff_of_pos_left htr).1 h1
    refine ⟨hyb, hyr', ?_, hy0⟩
    have h2 := sum_approx_ge a ã y θ hy0 ha
    have hc' := (abs_le.1 hc).2
    have : θ * ∑ j, y j ≤ θ * r := mul_le_mul_of_nonneg_left hyr' hθ
    rw [hgapρ] at hg
    nlinarith
  · rintro y ⟨hyb, hyr, hya, hy0⟩
    refine ⟨⟨hy0, hyb⟩, ?_⟩
    have h2 := sum_approx_le a ã y θ hy0 ha
    have hc' := (abs_le.1 hc).1
    have hsum0 : 0 ≤ ∑ j, y j := Finset.sum_nonneg fun j _ => hy0 j
    have hρgap : -(4 * r * θ) ≤ P.gap y ρ := by
      rw [hgapρ]
      have : θ * ∑ j, y j ≤ θ * r := mul_le_mul_of_nonneg_left hyr hθ
      nlinarith
    rw [gap_eq_trace_mul P y X htr]
    have h4 : 0 ≤ 4 * r * θ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hR h4]

end QCertBench.AGGWSDP
