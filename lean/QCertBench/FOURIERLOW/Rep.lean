import QCertBench.FOURIERLOW.Chernoff

/-!
# FOURIERLOW: low-weight Fourier sums, by composition

`AGGW17` p. 50: "by rearranging the terms in `f̃₃` we can write `f̃₃(x) = ∑_{m=−M}^M c_m e^{iπm x/2}`", and "after
taking the absolute value of each term" `‖c‖₁ ≤ ‖a‖₁`. `Rep M W g` says that `g` has that form with weight at
most `W`. It is closed under the operations (18) uses, so the rearranging need not be written out.
-/

namespace QCertBench.FOURIERLOW

open Finset

noncomputable section

/-- `g(x) = ∑_{m=−M}^M c_m e^{iπm x/2}` for all `x`, with `‖c‖₁ ≤ W`. -/
def Rep (M : ℕ) (W : ℝ) (g : ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, (∀ x, g x = fourierSum M c x) ∧ coeffWeight M c ≤ W

theorem Rep.mono {M : ℕ} {W W' : ℝ} {g : ℝ → ℂ} (h : Rep M W g) (hW : W ≤ W') : Rep M W' g := by
  obtain ⟨c, hc, hw⟩ := h
  exact ⟨c, hc, hw.trans hW⟩

theorem rep_zero (M : ℕ) : Rep M 0 (fun _ => 0) :=
  ⟨fun _ => 0, fun x => by simp [fourierSum], by simp [coeffWeight]⟩

/-- A single frequency in the range. -/
theorem rep_single {M : ℕ} {j : ℤ} (hj : |j| ≤ (M : ℤ)) (u : ℂ) :
    Rep M ‖u‖ (fun x => u * Complex.exp (Complex.I * (Real.pi : ℂ) * (j : ℂ) / 2 * (x : ℂ))) := by
  have hmem : j ∈ Icc (-(M : ℤ)) M := Finset.mem_Icc.mpr (abs_le.mp hj)
  refine ⟨fun m => if m = j then u else 0, fun x => ?_, ?_⟩
  · unfold fourierSum
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm
      simp [hm]
    · intro h
      exact absurd hmem h
  · unfold coeffWeight
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm
      simp [hm]
    · intro h
      exact absurd hmem h

theorem Rep.add {M : ℕ} {W W' : ℝ} {g h : ℝ → ℂ} (hg : Rep M W g) (hh : Rep M W' h) :
    Rep M (W + W') (fun x => g x + h x) := by
  obtain ⟨c, hc, hw⟩ := hg
  obtain ⟨d, hd, hw'⟩ := hh
  refine ⟨fun m => c m + d m, fun x => ?_, ?_⟩
  · show g x + h x = _
    rw [hc, hd]
    unfold fourierSum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · refine le_trans ?_ (add_le_add hw hw')
    unfold coeffWeight
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ => norm_add_le _ _

theorem Rep.const_mul {M : ℕ} {W : ℝ} {g : ℝ → ℂ} (hg : Rep M W g) (s : ℂ) :
    Rep M (‖s‖ * W) (fun x => s * g x) := by
  obtain ⟨c, hc, hw⟩ := hg
  refine ⟨fun m => s * c m, fun x => ?_, ?_⟩
  · show s * g x = _
    rw [hc]
    unfold fourierSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hw (norm_nonneg s))
    unfold coeffWeight
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => norm_mul _ _

theorem rep_sum {M : ℕ} {ι : Type*} (s : Finset ι) (W : ι → ℝ) (g : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, Rep M (W i) (g i)) :
    Rep M (∑ i ∈ s, W i) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rep_zero M
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The truncated `sin^ℓ(πx/2)` has weight at most `1`, with frequencies in `−2M', …, 2M'`. -/
theorem rep_sinTrunc (ℓ M' : ℕ) :
    Rep (2 * M') 1 (fun x : ℝ => sinTrunc ℓ M' (Real.pi * x / 2)) := by
  have hterm : ∀ m ∈ (range (ℓ + 1)).filter (fun m => |freq ℓ m| ≤ 2 * (M' : ℤ)),
      Rep (2 * M') ‖sinTerm ℓ m 0‖ (fun x : ℝ => sinTerm ℓ m (Real.pi * x / 2)) := by
    intro m hm
    have hj : |freq ℓ m| ≤ ((2 * M' : ℕ) : ℤ) := by
      have := (Finset.mem_filter.mp hm).2
      push_cast
      exact this
    have hu : ‖sinTerm ℓ m 0‖ = ‖(Complex.I / 2) ^ ℓ * ((-1) ^ m * (ℓ.choose m : ℂ))‖ := by
      simp [sinTerm]
    rw [hu]
    obtain ⟨c, hc, hw⟩ := rep_single hj ((Complex.I / 2) ^ ℓ * ((-1) ^ m * (ℓ.choose m : ℂ)))
    refine ⟨c, fun x => ?_, hw⟩
    rw [← hc]
    unfold sinTerm
    have e : Complex.I * ((Real.pi * x / 2 : ℝ) : ℂ) * (freq ℓ m : ℂ)
        = Complex.I * (Real.pi : ℂ) * (freq ℓ m : ℂ) / 2 * (x : ℂ) := by
      push_cast
      ring
    simp only [e]
  have h := rep_sum _ _ _ hterm
  exact h.mono (sum_norm_sinTerm_le ℓ M' 0)

end

end QCertBench.FOURIERLOW
