import QCertBench.MPFSIM.Taylor
import QCertBench.MPFSIM.Derivs

/-!
# MPFSIM: LKW19 (13) and (14)

* `eq13`: `g(δ) = U₂^j(δ/j) − e^{−iHδ}` has `‖g^{(2m+1)}‖ ≤ 2λ^{2m+1}` (`Derivs.lean`), so Taylor's
  theorem with `1/(2m+1)!` (`Taylor.lean`) bounds its remainder `ℛ_{2m}[g](Δ)` by
  `2|Δλ|^{2m+1}/(2m+1)! ≤ 2|Δλ|^{2m+1}e^{|Δλ|}/(2m+1)!`.
* `eq14`: under `TaylorOrder`, `F = U_k − e^{−iH·}` has a zero Taylor polynomial of order `2m`; at
  order `0` it gives `∑_j a_j = 1` (when the space is not empty), so `F = ∑_j a_j g_j` with
  `g_j = U₂^{k_j}(·/k_j) − e^{−iH·}` ("By a triangle inequality"), and
  `‖F(Δ)‖ ≤ ‖a‖₁ · 2λ^{2m+1}|Δ|^{2m+1}/(2m+1)! ≤ ε_Δ`.
-/

namespace QCertBench.MPFSIM

open Matrix Set
open scoped Matrix.Norms.L2Operator ContDiff Nat

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : ℕ}

lemma contDiff_diff (h : Fin Γ → Matrix ι ι ℂ) (j : ℕ) :
    ContDiff ℝ ∞ (fun δ => MPFWELL.symmetricU2 h (δ / j) ^ j - evolution h δ) :=
  (contDiff_u2pow h j).sub (contDiff_evolution h)

/-- `‖dⁿ/dδⁿ (U₂^j(δ/j) − e^{−iHδ})‖ ≤ 2λⁿ`. -/
lemma norm_iteratedDeriv_diff_le {h : Fin Γ → Matrix ι ι ℂ} (hh : ∀ γ, (h γ).IsHermitian)
    {j : ℕ} (hj : 0 < j) (n : ℕ) (δ : ℝ) :
    ‖iteratedDeriv n (fun δ => MPFWELL.symmetricU2 h (δ / j) ^ j - evolution h δ) δ‖ ≤
      2 * lam h ^ n := by
  rw [iteratedDeriv_fun_sub ((contDiff_infty.1 (contDiff_u2pow h j) n).contDiffAt)
    ((contDiff_infty.1 (contDiff_evolution h) n).contDiffAt)]
  calc _ ≤ ‖iteratedDeriv n (fun δ => MPFWELL.symmetricU2 h (δ / j) ^ j) δ‖ +
        ‖iteratedDeriv n (evolution h) δ‖ := norm_sub_le _ _
    _ ≤ lam h ^ n + lam h ^ n :=
        add_le_add (norm_iteratedDeriv_u2pow_le hh hj n δ) (norm_iteratedDeriv_evolution_le hh n δ)
    _ = 2 * lam h ^ n := by ring

/-- `2λ^N|Δ|^N/N! ≤ 2|Δλ|^N e^{|Δλ|}/N!`. -/
lemma bound_le_stepForm (A lam : ℝ) (hA : 0 ≤ A) (hlam : 0 ≤ lam) (N : ℕ) (Δ : ℝ) :
    A * lam ^ N * |Δ| ^ N / N ! ≤ A * |Δ * lam| ^ N / N ! * Real.exp |Δ * lam| := by
  rw [abs_mul, abs_of_nonneg hlam, mul_pow]
  have he : 1 ≤ Real.exp (|Δ| * lam) := Real.one_le_exp (by positivity)
  have hp : 0 ≤ A * (|Δ| ^ N * lam ^ N) / N ! := by positivity
  calc A * lam ^ N * |Δ| ^ N / N ! = A * (|Δ| ^ N * lam ^ N) / N ! * 1 := by ring
    _ ≤ A * (|Δ| ^ N * lam ^ N) / N ! * Real.exp (|Δ| * lam) :=
        mul_le_mul_of_nonneg_left he hp

/-- **LKW19 (13).** -/
theorem eq13 : Eq13 := by
  intro ι _ _ Γ h hh j hj m Δ
  have hT := norm_taylorRem_le (contDiff_diff h j) (2 * m) Δ (2 * lam h ^ (2 * m + 1))
    fun y _ => norm_iteratedDeriv_diff_le hh hj _ y
  refine (show ‖taylorRem (2 * m) (fun δ => MPFWELL.symmetricU2 h (δ / j) ^ j - evolution h δ)
    Δ‖ ≤ _ from hT).trans ?_
  have := bound_le_stepForm 2 (lam h) (by norm_num) (lam_nonneg h) (2 * m + 1) Δ
  calc 2 * lam h ^ (2 * m + 1) * |Δ| ^ (2 * m + 1) / (2 * m + 1)! = _ := rfl
    _ ≤ _ := this

/-- At `Δ = 0` the multiproduct formula is `(∑_j a_j) I` and `e^{−iH·0} = I`. -/
lemma multiproduct_zero (h : Fin Γ → Matrix ι ι ℂ) {M : ℕ} (a : Fin M → ℝ) (k : Fin M → ℕ) :
    MPFWELL.multiproduct (MPFWELL.symmetricU2 h) a k 0 - evolution h 0 =
      ((∑ j, a j : ℝ) - 1 : ℂ) • (1 : Matrix ι ι ℂ) := by
  have hU : ∀ δ : ℝ, δ = 0 → MPFWELL.symmetricU2 h δ = 1 := by
    rintro δ rfl
    rw [symmetricU2_eq, TROTTER.listExp_zero]
  simp only [MPFWELL.multiproduct, zero_div, hU 0 rfl, one_pow, evolution, zero_smul,
    NormedSpace.exp_zero, sub_smul, one_smul, ← Finset.sum_smul]
  push_cast
  rfl

/-- **LKW19 (14)**, conditional on `TaylorOrder`. -/
theorem eq14 : Eq14 := by
  intro ι _ _ Γ h hh M a k m hk _ hT Δ
  have hstep0 : 0 ≤ stepErr (∑ j, |a j|) (lam h) m Δ := by
    unfold stepErr
    have : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  by_cases hι : IsEmpty ι
  · have h0 : MPFWELL.multiproduct (MPFWELL.symmetricU2 h) a k Δ - evolution h Δ = 0 := by
      ext i
      exact isEmptyElim i
    rw [h0, norm_zero]
    exact hstep0
  rw [not_isEmpty_iff] at hι
  set F : ℝ → Matrix ι ι ℂ := fun Δ =>
    MPFWELL.multiproduct (MPFWELL.symmetricU2 h) a k Δ - evolution h Δ with hFdef
  -- `∑_j a_j = 1` from the order-0 condition
  have hsum : ∑ j, a j = 1 := by
    have h0 := hT 0 (Nat.zero_le _)
    rw [iteratedDeriv_zero] at h0
    have h0' : MPFWELL.multiproduct (MPFWELL.symmetricU2 h) a k 0 - evolution h 0 = 0 := h0
    rw [multiproduct_zero] at h0'
    clear h0
    have h0 := h0'
    have h1 := (smul_eq_zero.1 h0).resolve_right one_ne_zero
    have h2 : ((∑ j, a j : ℝ) : ℂ) = 1 := sub_eq_zero.1 h1
    exact_mod_cast h2
  -- `F = ∑_j a_j g_j`
  set g : Fin M → ℝ → Matrix ι ι ℂ := fun j δ =>
    MPFWELL.symmetricU2 h (δ / k j) ^ k j - evolution h δ with hgdef
  have hFg : F = fun δ => ∑ j, (a j : ℂ) • g j δ := by
    funext δ
    simp only [hFdef, hgdef, MPFWELL.multiproduct, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul]
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]
  have hgc : ∀ j, ContDiff ℝ ∞ (g j) := fun j => contDiff_diff h (k j)
  have hFc : ContDiff ℝ ∞ F := by
    rw [hFg]
    exact ContDiff.sum fun j _ => (hgc j).const_smul _
  -- the derivative bound
  have hD : ∀ y, ‖iteratedDeriv (2 * m + 1) F y‖ ≤
      2 * (∑ j, |a j|) * lam h ^ (2 * m + 1) := by
    intro y
    rw [hFg, iteratedDeriv_fun_sum fun j _ =>
      ((contDiff_infty.1 ((hgc j).const_smul ((a j : ℂ))) (2 * m + 1)).contDiffAt)]
    have hj : ∀ j, iteratedDeriv (2 * m + 1) (fun δ => (a j : ℂ) • g j δ) y =
        (a j : ℂ) • iteratedDeriv (2 * m + 1) (g j) y := fun j =>
      iteratedDeriv_fun_const_smul ((contDiff_infty.1 (hgc j) (2 * m + 1)).contDiffAt) _
    simp only [hj]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have := norm_iteratedDeriv_diff_le hh (hk j) (2 * m + 1) y
    calc |a j| * ‖iteratedDeriv (2 * m + 1) (g j) y‖ ≤ |a j| * (2 * lam h ^ (2 * m + 1)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = 2 * |a j| * lam h ^ (2 * m + 1) := by ring
  -- Taylor's theorem: the Taylor polynomial of `F` is `0`
  have hTay := norm_taylorRem_le hFc (2 * m) Δ _ fun y _ => hD y
  rw [taylorWithinEval_eq_zero hT Δ, sub_zero] at hTay
  refine hTay.trans ?_
  have hA : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := bound_le_stepForm (2 * ∑ j, |a j|) (lam h) (by positivity) (lam_nonneg h) (2 * m + 1) Δ
  unfold stepErr
  calc 2 * (∑ j, |a j|) * lam h ^ (2 * m + 1) * |Δ| ^ (2 * m + 1) / (2 * m + 1)!
      = 2 * (∑ j, |a j|) * lam h ^ (2 * m + 1) * |Δ| ^ (2 * m + 1) / (2 * m + 1)! := rfl
    _ ≤ _ := this

end

end QCertBench.MPFSIM
