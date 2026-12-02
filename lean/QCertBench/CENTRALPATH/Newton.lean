import QCertBench.CENTRALPATH.Basic
import QCertBench.CENTRALPATH.Statement

/-!
# CENTRALPATH: the Newton step (RTV §6.3–6.7)

Proofs of `NewtonStep` (Theorem II.18, (6.2), (6.3), (6.8), the NES), `FeasibleStep` ((6.4), (6.6),
Lemma II.19), `QuadraticConvergence` (Theorem II.21), `DualityGap` (Theorem II.23, Remark II.24)
and `ProximityAfterUpdate` (Lemma II.26), following RTV's proofs.
-/

namespace QCertBench.CENTRALPATH

open Matrix Finset

noncomputable section

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ} {μ : ℝ}
  {s : Fin n → ℝ}

/-! ## RTV §6.3: the model `t` -/

/-- The change of RTV's model `t` from `Δs` to another direction `ds`. -/
theorem quadModel_eq (hs : EntrywisePos s) (xbar ds : Fin n → ℝ) :
    quadModel μ s xbar ds = quadModel μ s xbar (newtonDs A b μ s) +
      ∑ j, (xbar j - xOf A b μ s j) * (ds j - newtonDs A b μ s j) +
      μ / 2 * ∑ j, ((ds j - newtonDs A b μ s j) / s j) ^ 2 := by
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (xbar j - μ / s j) * ds j + 1 / 2 * μ * (ds j / s j) ^ 2 =
      ((xbar j - μ / s j) * newtonDs A b μ s j + 1 / 2 * μ * (newtonDs A b μ s j / s j) ^ 2) +
      (xbar j - xOf A b μ s j) * (ds j - newtonDs A b μ s j) +
      μ / 2 * ((ds j - newtonDs A b μ s j) / s j) ^ 2 := by
    intro j _
    have hsj : s j ≠ 0 := (hs j).ne'
    simp only [xOf, scaledStep]
    field_simp
    ring
  have hsum := Finset.sum_congr rfl hj
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold quadModel
  linarith [hsum]

/-- `x̄ − x(s, µ)` is orthogonal to every difference of dual-feasible directions. -/
theorem orth_feasible_direction (hA : A.rank = m) (hμ : μ ≠ 0) (hs : EntrywisePos s)
    {xbar : Fin n → ℝ} (hxbar : A *ᵥ xbar = b) {ds : Fin n → ℝ} {dy : Fin m → ℝ}
    (hdy : Aᵀ *ᵥ dy + ds = 0) :
    ∑ j, (xbar j - xOf A b μ s j) * (ds j - newtonDs A b μ s j) = 0 := by
  have hds : ds = -(Aᵀ *ᵥ dy) := eq_neg_of_add_eq_zero_right hdy
  have hw : ds - newtonDs A b μ s = Aᵀ *ᵥ (newtonDy A b μ s - dy) := by
    rw [mulVec_sub, newtonDs, hds]
    abel
  have h0 : (xbar - xOf A b μ s) ⬝ᵥ (ds - newtonDs A b μ s) = 0 := by
    rw [hw, ← mulVec_dotProduct, mulVec_sub, hxbar, A_mulVec_xOf hA hμ hs, sub_self,
      zero_dotProduct]
  simpa [dotProduct] using h0

/-! ## `NewtonStep` -/

theorem newtonStep : NewtonStep := by
  intro m n A b μ s hA hμ hs
  refine ⟨nes_iff hA hs, dual_direction, ?_, A_mulVec_xOf hA hμ.ne' hs, ?_, six_two hs,
    proximity_eq_proximityInf hA hμ hs⟩
  · intro xbar hxbar ds ⟨dy, hdy⟩
    have heq := quadModel_eq (A := A) (b := b) (μ := μ) hs xbar ds
    rw [orth_feasible_direction hA hμ.ne' hs hxbar hdy, add_zero] at heq
    have hq : 0 ≤ ∑ j, ((ds j - newtonDs A b μ s j) / s j) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    refine ⟨by nlinarith [hq, hμ], ?_⟩
    intro hsame
    have hz : ∑ j, ((ds j - newtonDs A b μ s j) / s j) ^ 2 = 0 := by
      have : μ / 2 * ∑ j, ((ds j - newtonDs A b μ s j) / s j) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · exact h
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg ((ds j - newtonDs A b μ s j) / s j)).1 hz
    funext j
    have hj := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hterm j (Finset.mem_univ j))
    rw [div_eq_zero_iff] at hj
    rcases hj with hj | hj
    · exact sub_eq_zero.1 hj
    · exact absurd hj (hs j).ne'
  · intro x hx
    refine ⟨norm2_center_le hA hμ.ne' hs hx, ?_⟩
    intro hnorm
    have hsq : ∑ j, (μ - s j * x j) ^ 2 = ∑ j, (μ - s j * xOf A b μ s j) ^ 2 := by
      have := congrArg (· ^ 2) hnorm
      simpa only [norm2_sq] using this
    have hpy := pythagoras hA hμ.ne' hs hx
    have hz : ∑ j, (s j * (x j - xOf A b μ s j)) ^ 2 = 0 := by linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg (s j * (x j - xOf A b μ s j))).1 hz
    funext j
    have hj := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hterm j (Finset.mem_univ j))
    rcases mul_eq_zero.1 hj with hj | hj
    · exact absurd hj (hs j).ne'
    · exact sub_eq_zero.1 hj

/-! ## Feasibility of the step: §6.4 -/

/-- The new slack `s + Δs` always satisfies the dual equality, with `y + Δy`. -/
theorem step_dual_eq {y : Fin m → ℝ} (hy : Aᵀ *ᵥ y + s = c) :
    Aᵀ *ᵥ (y + newtonDy A b μ s) + (s + newtonDs A b μ s) = c := by
  have h := dual_direction (A := A) (b := b) (μ := μ) (s := s)
  rw [mulVec_add]
  calc Aᵀ *ᵥ y + Aᵀ *ᵥ newtonDy A b μ s + (s + newtonDs A b μ s)
      = (Aᵀ *ᵥ y + s) + (Aᵀ *ᵥ newtonDy A b μ s + newtonDs A b μ s) := by abel
    _ = c := by rw [hy, h, add_zero]

theorem step_entry (hs : EntrywisePos s) (j : Fin n) :
    s j + newtonDs A b μ s j = s j * (1 + scaledStep A b μ s j) := by
  have hsj : s j ≠ 0 := (hs j).ne'
  simp only [scaledStep]
  field_simp

theorem dualFeasible_step_iff (hs : StrictDualFeasible A c s) :
    DualFeasible A c (s + newtonDs A b μ s) ↔ ∀ j, -1 ≤ scaledStep A b μ s j := by
  obtain ⟨⟨y, hy⟩, hpos⟩ := hs
  constructor
  · rintro ⟨_, hnn⟩ j
    have h1 := hnn j
    simp only [Pi.zero_apply, Pi.add_apply] at h1
    rw [step_entry hpos j] at h1
    have := (mul_nonneg_iff_of_pos_left (hpos j)).1 h1
    linarith
  · intro h
    refine ⟨⟨y + newtonDy A b μ s, step_dual_eq hy⟩, fun j => ?_⟩
    simp only [Pi.zero_apply, Pi.add_apply]
    rw [step_entry hpos j]
    exact mul_nonneg (hpos j).le (by linarith [h j])

theorem primalFeasible_xOf_iff (hA : A.rank = m) (hμ : 0 < μ) (hs : EntrywisePos s) :
    PrimalFeasible A b (xOf A b μ s) ↔ ∀ j, scaledStep A b μ s j ≤ 1 := by
  constructor
  · rintro ⟨_, hnn⟩ j
    have h1 := hnn j
    simp only [Pi.zero_apply, xOf] at h1
    have := (mul_nonneg_iff_of_pos_left (div_pos hμ (hs j))).1 h1
    linarith
  · intro h
    refine ⟨A_mulVec_xOf hA hμ.ne' hs, fun j => ?_⟩
    simp only [Pi.zero_apply, xOf]
    exact mul_nonneg (div_pos hμ (hs j)).le (by linarith [h j])

theorem feasibleStep : FeasibleStep := by
  intro m n A b c μ s hA hμ hs
  have h1 := dualFeasible_step_iff (b := b) (μ := μ) hs
  have h2 := primalFeasible_xOf_iff (b := b) hA hμ hs.2
  exact ⟨h1, h2, fun h => ⟨h2.2 fun j => (h j).2, h1.2 fun j => (h j).1⟩⟩

/-! ## Theorem II.21 -/

theorem abs_scaledStep_le (j : Fin n) :
    |scaledStep A b μ s j| ≤ proximity A b μ s :=
  abs_le_norm2 _ j

/-- `µ' − s⁺x(s, µ) = µ' − µ(e − h²)` with `h = s⁻¹Δs` (RTV (6.10)). -/
theorem step_residual (hs : EntrywisePos s) (μ' : ℝ) (j : Fin n) :
    μ' - (s + newtonDs A b μ s) j * xOf A b μ s j =
      μ' - μ * (1 - scaledStep A b μ s j ^ 2) := by
  have hsj : s j ≠ 0 := (hs j).ne'
  simp only [Pi.add_apply, xOf, scaledStep]
  field_simp
  ring

theorem quadraticConvergence : QuadraticConvergence := by
  intro m n A b c μ s hA hμ hs hδ
  have hbox : ∀ j, -1 ≤ scaledStep A b μ s j ∧ scaledStep A b μ s j ≤ 1 := fun j =>
    abs_le.1 ((abs_scaledStep_le j).trans hδ)
  obtain ⟨hP, hD⟩ := (feasibleStep A b c μ s hA hμ hs).2.2 hbox
  refine ⟨hP, hD, ?_⟩
  calc proximityInf A b μ (s + newtonDs A b μ s)
      ≤ 1 / μ * norm2 (fun j => μ - (s + newtonDs A b μ s) j * xOf A b μ s j) :=
        proximityInf_le hμ (A_mulVec_xOf hA hμ.ne' hs.2)
    _ = norm2 (fun j => scaledStep A b μ s j ^ 2) := by
        have : (fun j => μ - (s + newtonDs A b μ s) j * xOf A b μ s j) =
            fun j => μ * scaledStep A b μ s j ^ 2 := by
          funext j; rw [step_residual hs.2 μ j]; ring
        rw [this, norm2_const_mul, abs_of_pos hμ, one_div, inv_mul_cancel_left₀ hμ.ne']
    _ ≤ proximity A b μ s ^ 2 := norm2_sq_entry_le _

/-! ## Theorem II.23 and Remark II.24 -/

theorem dot_xOf (hs : EntrywisePos s) :
    s ⬝ᵥ xOf A b μ s = (n : ℝ) * μ - μ * ∑ j, scaledStep A b μ s j := by
  have : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      s j * xOf A b μ s j = μ - μ * scaledStep A b μ s j := by
    intro j _
    have hsj : s j ≠ 0 := (hs j).ne'
    simp only [xOf]
    field_simp
  rw [dotProduct, Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem dualityGap : DualityGap := by
  intro m n A b c μ s hA hμ hs
  have hdot := dot_xOf (A := A) (b := b) (μ := μ) hs.2
  have habs : |∑ j, scaledStep A b μ s j| ≤ Real.sqrt n * proximity A b μ s :=
    abs_sum_le_sqrt_mul_norm2 _
  have hrem : |s ⬝ᵥ xOf A b μ s - (n : ℝ) * μ| ≤ μ * Real.sqrt n * proximity A b μ s := by
    rw [hdot, show (n : ℝ) * μ - μ * ∑ j, scaledStep A b μ s j - n * μ =
      -(μ * ∑ j, scaledStep A b μ s j) by ring, abs_neg, abs_mul, abs_of_pos hμ, mul_assoc]
    exact mul_le_mul_of_nonneg_left habs hμ.le
  refine ⟨fun _ => ?_, hrem, fun hn => ?_⟩
  · have hsum : |∑ j, scaledStep A b μ s j| ≤ n * proximity A b μ s := by
      calc |∑ j, scaledStep A b μ s j| ≤ ∑ j, |scaledStep A b μ s j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, proximity A b μ s :=
            Finset.sum_le_sum fun j _ => abs_scaledStep_le j
        _ = n * proximity A b μ s := by simp
    have h1 := (abs_le.1 hsum).1
    have h2 := (abs_le.1 hsum).2
    rw [hdot]
    constructor <;> nlinarith [hμ]
  · have hsqrt : (n : ℝ) / Real.sqrt n = Real.sqrt n := Real.div_sqrt
    have hpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have e : (n : ℝ) * μ * (proximity A b μ s / Real.sqrt n) =
        μ * Real.sqrt n * proximity A b μ s := by
      rw [show (n : ℝ) * μ * (proximity A b μ s / Real.sqrt n) =
        μ * proximity A b μ s * ((n : ℝ) / Real.sqrt n) by ring, hsqrt]
      ring
    have h1 := (abs_le.1 hrem).1
    have h2 := (abs_le.1 hrem).2
    constructor <;> nlinarith [e]

/-! ## Lemma II.26 -/

theorem proximityAfterUpdate : ProximityAfterUpdate := by
  intro m n A b c μ θ s hA hμ hs hδ hθ0 hθ1
  set h := scaledStep A b μ s with hh
  set ρ := θ / (1 - θ) with hρ
  have h1θ : 0 < 1 - θ := by linarith
  have hμ' : 0 < (1 - θ) * μ := mul_pos h1θ hμ
  have hρ0 : 0 ≤ ρ := div_nonneg hθ0 h1θ.le
  have hsq1 : ∀ j, h j ^ 2 ≤ 1 := fun j => by
    have := (abs_scaledStep_le (A := A) (b := b) (μ := μ) (s := s) j).trans hδ
    nlinarith [abs_nonneg (h j), sq_abs (h j)]
  -- the vector `(1/µ⁺)(µ⁺e − s⁺x(s, µ)) = h² − ρ(e − h²)`
  have hres : (fun j => (1 - θ) * μ - (s + newtonDs A b μ s) j * xOf A b μ s j) =
      fun j => (1 - θ) * μ * (h j ^ 2 - ρ * (1 - h j ^ 2)) := by
    funext j
    rw [step_residual hs.2 _ j, hρ]
    field_simp
    ring
  have hle := proximityInf_le (b := b) (s' := s + newtonDs A b μ s) hμ'
    (A_mulVec_xOf (b := b) hA hμ.ne' hs.2)
  rw [hres, norm2_const_mul, abs_of_pos hμ', one_div, inv_mul_cancel_left₀ hμ'.ne'] at hle
  have hnn : 0 ≤ proximityInf A b ((1 - θ) * μ) (s + newtonDs A b μ s) :=
    proximityInf_nonneg hμ' ⟨_, A_mulVec_xOf (b := b) hA hμ.ne' hs.2⟩
  -- the entrywise bound `vⱼ² ≤ hⱼ⁴ + ρ²`
  have hent : ∀ j, (h j ^ 2 - ρ * (1 - h j ^ 2)) ^ 2 ≤ h j ^ 4 + ρ ^ 2 := by
    intro j
    have ha0 : 0 ≤ h j ^ 2 := sq_nonneg _
    have ha1 := hsq1 j
    have e : (h j ^ 2 - ρ * (1 - h j ^ 2)) ^ 2 =
        h j ^ 4 + ρ ^ 2 * (1 - h j ^ 2) ^ 2 - 2 * (ρ * (h j ^ 2 * (1 - h j ^ 2))) := by ring
    have hc : 0 ≤ ρ * (h j ^ 2 * (1 - h j ^ 2)) :=
      mul_nonneg hρ0 (mul_nonneg ha0 (by linarith))
    have hq : (1 - h j ^ 2) ^ 2 ≤ 1 := by nlinarith
    have hq' : ρ ^ 2 * (1 - h j ^ 2) ^ 2 ≤ ρ ^ 2 := by
      calc ρ ^ 2 * (1 - h j ^ 2) ^ 2 ≤ ρ ^ 2 * 1 := mul_le_mul_of_nonneg_left hq (sq_nonneg ρ)
        _ = ρ ^ 2 := mul_one _
    linarith
  have hsum : ∑ j, (h j ^ 2 - ρ * (1 - h j ^ 2)) ^ 2 ≤
      proximity A b μ s ^ 4 + θ ^ 2 * n / (1 - θ) ^ 2 := by
    calc ∑ j, (h j ^ 2 - ρ * (1 - h j ^ 2)) ^ 2 ≤ ∑ j, (h j ^ 4 + ρ ^ 2) :=
          Finset.sum_le_sum fun j _ => hent j
      _ = ∑ j, h j ^ 4 + n * ρ ^ 2 := by rw [Finset.sum_add_distrib]; simp
      _ ≤ (∑ j, h j ^ 2) ^ 2 + n * ρ ^ 2 := by linarith [sum_pow_four_le h]
      _ = proximity A b μ s ^ 4 + θ ^ 2 * n / (1 - θ) ^ 2 := by
          rw [proximity, ← hh, ← norm2_sq, hρ]
          field_simp
  calc proximityInf A b ((1 - θ) * μ) (s + newtonDs A b μ s) ^ 2
      ≤ norm2 (fun j => h j ^ 2 - ρ * (1 - h j ^ 2)) ^ 2 := pow_le_pow_left₀ hnn hle 2
    _ = ∑ j, (h j ^ 2 - ρ * (1 - h j ^ 2)) ^ 2 := norm2_sq _
    _ ≤ _ := hsum

end

end QCertBench.CENTRALPATH
