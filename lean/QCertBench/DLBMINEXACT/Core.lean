import QCertBench.DLBMINEXACT.Statement
import QCertBench.CENTRALPATH.Main

/-!
# DLBMINEXACT: Theorem 3.1 and the steps of Lemma 3.2

With `u = s⁻¹Δs`, `v = s⁻¹E^C_{Δs}` and `x = x(s, μ) = μs⁻¹(e − u)`:
* `inexStep_entry`: `s⁺ = s ∘ (e + u + v)`, so `s⁺ > 0` when `|u_j| ≤ 1/2` and `|v_j| < 1/2`;
* `inexStep_dual`: `Aᵀ(y + Δy + E^C_{Δy}) + s⁺ = c`;
* `step_times_x`: `s⁺ ∘ x = μ(e − h)`, `h = u² + (u − e)v`; so for every `μ' > 0`,
  `δ(s⁺, μ') ≤ (1/μ')‖μ'e − μ(e − h)‖` by (6.8) (`prox_plus_le`);
* `norm_h_le`: `‖h‖ ≤ δ² + (3/2)‖v‖` when `δ ≤ 1/2`.
-/

namespace QCertBench.DLBMINEXACT

open Matrix QCertBench.CENTRALPATH

noncomputable section

variable {m n : ℕ}

/-! ## `norm2` -/

lemma norm2_eq_norm (v : Fin n → ℝ) : norm2 v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [norm2, Real.norm_eq_abs, sq_abs]

lemma norm2_add_le (v w : Fin n → ℝ) : norm2 (fun j => v j + w j) ≤ norm2 v + norm2 w := by
  rw [norm2_eq_norm, norm2_eq_norm, norm2_eq_norm]
  exact (norm_add_le _ _).trans_eq' (by congr 1)

lemma norm2_mul_le (a v : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M) (ha : ∀ j, |a j| ≤ M) :
    norm2 (fun j => a j * v j) ≤ M * norm2 v := by
  apply norm2_le_of_sq_le (mul_nonneg hM (norm2_nonneg v))
  rw [mul_pow, norm2_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_pow]
  have h1 : a j ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

lemma dot_le_norm2 (u v : Fin n → ℝ) : |∑ j, u j * v j| ≤ norm2 u * norm2 v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [← norm2_sq, ← norm2_sq, ← mul_pow] at hcs
  exact abs_le_of_sq_le_sq' hcs (mul_nonneg (norm2_nonneg _) (norm2_nonneg _)) |>.elim
    (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)

/-! ## The inexact step -/

variable {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ} {μ : ℝ}
  {s : Fin n → ℝ} {ey : Fin m → ℝ}

/-- `v = s⁻¹E^C_{Δs}`. -/
abbrev vErr (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ) (ey : Fin m → ℝ) : Fin n → ℝ :=
  fun j => errS A ey j / s j

lemma inexStep_entry (hs : EntrywisePos s) (j : Fin n) :
    inexStep A b μ s ey j = s j * (1 + scaledStep A b μ s j + vErr A s ey j) := by
  have hsj : s j ≠ 0 := (hs j).ne'
  simp only [inexStep, Pi.add_apply, vErr, scaledStep]
  field_simp

lemma inexStep_pos (hs : EntrywisePos s) (hu : ∀ j, |scaledStep A b μ s j| ≤ 1 / 2)
    (hv : ∀ j, |vErr A s ey j| < 1 / 2) : EntrywisePos (inexStep A b μ s ey) := by
  intro j
  rw [inexStep_entry hs]
  have h1 := (abs_le.1 (hu j)).1
  have h2 := (abs_lt.1 (hv j)).1
  exact mul_pos (hs j) (by linarith)

lemma inexStep_dual {y : Fin m → ℝ} (hy : Aᵀ *ᵥ y + s = c) :
    Aᵀ *ᵥ (y + newtonDy A b μ s + ey) + inexStep A b μ s ey = c := by
  have h := step_dual_eq (A := A) (b := b) (μ := μ) (s := s) hy
  rw [mulVec_add, inexStep, errS]
  calc Aᵀ *ᵥ (y + newtonDy A b μ s) + Aᵀ *ᵥ ey + (s + newtonDs A b μ s + -(Aᵀ *ᵥ ey))
      = Aᵀ *ᵥ (y + newtonDy A b μ s) + (s + newtonDs A b μ s) := by abel
    _ = c := h

lemma inexStep_feasible (hs : StrictDualFeasible A c s)
    (hu : ∀ j, |scaledStep A b μ s j| ≤ 1 / 2) (hv : ∀ j, |vErr A s ey j| < 1 / 2) :
    StrictDualFeasible A c (inexStep A b μ s ey) := by
  obtain ⟨⟨y, hy⟩, hpos⟩ := hs
  exact ⟨⟨_, inexStep_dual hy⟩, inexStep_pos hpos hu hv⟩

/-- `s⁺ ∘ x(s, μ) = μ(e − h)`. -/
lemma step_times_x (hs : EntrywisePos s) (j : Fin n) :
    inexStep A b μ s ey j * xOf A b μ s j = μ * (1 - hVec A b μ s ey j) := by
  have hsj : s j ≠ 0 := (hs j).ne'
  rw [inexStep_entry hs, xOf_apply, hVec]
  simp only [vErr]
  field_simp
  ring

/-- `δ(s⁺, μ') ≤ (1/μ')‖μ'e − μ(e − h)‖` for every `μ' > 0`, by (6.8) at `x(s, μ)`. -/
lemma prox_plus_le (hA : A.rank = m) (hμ : 0 < μ) (hs : EntrywisePos s) {μ' : ℝ} (hμ' : 0 < μ')
    (hpos : EntrywisePos (inexStep A b μ s ey)) :
    proximity A b μ' (inexStep A b μ s ey) ≤
      (1 / μ') * norm2 (fun j => μ' - μ * (1 - hVec A b μ s ey j)) := by
  rw [proximity_eq_proximityInf hA hμ' hpos]
  have h := proximityInf_le (A := A) (b := b) (s' := inexStep A b μ s ey) hμ'
    (A_mulVec_xOf hA hμ.ne' hs)
  simp_rw [step_times_x hs] at h
  exact h

lemma abs_scaled_le (j : Fin n) : |scaledStep A b μ s j| ≤ proximity A b μ s :=
  abs_le_norm2 _ j

lemma abs_v_le (j : Fin n) : |vErr A s ey j| ≤ relErr A s ey :=
  abs_le_norm2 _ j

/-- `‖h‖ ≤ δ² + (3/2)‖v‖` when `δ ≤ 1/2`. -/
lemma norm_h_le (hδ : proximity A b μ s ≤ 1 / 2) :
    norm2 (hVec A b μ s ey) ≤ proximity A b μ s ^ 2 + 3 / 2 * relErr A s ey := by
  have h1 : norm2 (fun j => scaledStep A b μ s j ^ 2) ≤ proximity A b μ s ^ 2 :=
    norm2_sq_entry_le _
  have h2 : norm2 (fun j => (scaledStep A b μ s j - 1) * vErr A s ey j) ≤
      3 / 2 * relErr A s ey := by
    refine norm2_mul_le _ _ (by norm_num) fun j => ?_
    have := abs_scaled_le (A := A) (b := b) (μ := μ) (s := s) j
    calc |scaledStep A b μ s j - 1| ≤ |scaledStep A b μ s j| + 1 := by
          have := abs_sub (scaledStep A b μ s j) 1; simpa using this
      _ ≤ 3 / 2 := by linarith
  calc norm2 (hVec A b μ s ey)
      = norm2 (fun j => scaledStep A b μ s j ^ 2 +
          (scaledStep A b μ s j - 1) * vErr A s ey j) := rfl
    _ ≤ _ := (norm2_add_le _ _).trans (add_le_add h1 h2)

lemma prox_nonneg : 0 ≤ proximity A b μ s := norm2_nonneg _

/-! ## Theorem 3.1 -/

/-- **The claim `Thm31`.** -/
theorem thm31 : Thm31 := by
  intro m n A b c μ s ey hA hμ hs hδ
  have hδ1 : proximity A b μ s ≤ 1 := by linarith
  refine ⟨(quadraticConvergence A b c μ s hA hμ hs hδ1).1, fun hE => ?_⟩
  have hδ0 := prox_nonneg (A := A) (b := b) (μ := μ) (s := s)
  have hu : ∀ j, |scaledStep A b μ s j| ≤ 1 / 2 := fun j => (abs_scaled_le j).trans hδ
  have hE' : relErr A s ey ≤ 1 / 12 := by nlinarith
  have hv : ∀ j, |vErr A s ey j| < 1 / 2 := fun j => by
    have := abs_v_le (A := A) (s := s) (ey := ey) j; linarith
  have hfeas := inexStep_feasible hs hu hv
  refine ⟨hfeas, ?_⟩
  have hle := prox_plus_le (A := A) (b := b) (ey := ey) hA hμ hs.2 hμ hfeas.2
  have heq : (1 / μ) * norm2 (fun j => μ - μ * (1 - hVec A b μ s ey j)) =
      norm2 (hVec A b μ s ey) := by
    rw [show (fun j => μ - μ * (1 - hVec A b μ s ey j)) = fun j => μ * hVec A b μ s ey j by
      funext j; ring, norm2_const_mul, abs_of_pos hμ]
    field_simp
  rw [heq] at hle
  have hh := norm_h_le (ey := ey) hδ
  linarith

/-! ## The steps of Lemma 3.2 -/

/-- `δ(s⁺, (1 − θ)μ) ≤ ‖h − ρ(e − h)‖`, `ρ = θ/(1 − θ)`. -/
lemma prox_update_le (hA : A.rank = m) (hμ : 0 < μ) (hs : EntrywisePos s) {θ : ℝ} (hθ1 : θ < 1)
    (hpos : EntrywisePos (inexStep A b μ s ey)) :
    proximity A b ((1 - θ) * μ) (inexStep A b μ s ey) ≤
      norm2 (fun j => hVec A b μ s ey j - θ / (1 - θ) * (1 - hVec A b μ s ey j)) := by
  have h1θ : 0 < 1 - θ := by linarith
  have hle := prox_plus_le (A := A) (b := b) (ey := ey) hA hμ hs (mul_pos h1θ hμ) hpos
  have heq : (1 / ((1 - θ) * μ)) * norm2 (fun j => (1 - θ) * μ - μ * (1 - hVec A b μ s ey j)) =
      norm2 (fun j => hVec A b μ s ey j - θ / (1 - θ) * (1 - hVec A b μ s ey j)) := by
    rw [show (fun j => (1 - θ) * μ - μ * (1 - hVec A b μ s ey j)) =
      fun j => ((1 - θ) * μ) * (hVec A b μ s ey j - θ / (1 - θ) * (1 - hVec A b μ s ey j)) by
        funext j; field_simp; ring, norm2_const_mul, abs_of_pos (mul_pos h1θ hμ)]
    field_simp
  linarith

lemma sq_expand (h : Fin n → ℝ) (ρ : ℝ) :
    norm2 (fun j => h j - ρ * (1 - h j)) ^ 2 =
      norm2 h ^ 2 - 2 * ρ * (h ⬝ᵥ fun j => 1 - h j) + ρ ^ 2 * norm2 (fun j => 1 - h j) ^ 2 := by
  rw [norm2_sq, norm2_sq, norm2_sq, dotProduct, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The claim `Lemma32Steps`.** -/
theorem lemma32Steps : Lemma32Steps := by
  intro m n A b c μ θ s ey hA hμ hs hδ hE hθ0 hθ1
  have hδ0 := prox_nonneg (A := A) (b := b) (μ := μ) (s := s)
  have hu : ∀ j, |scaledStep A b μ s j| ≤ 1 / 2 := fun j => (abs_scaled_le j).trans hδ
  have hv : ∀ j, |vErr A s ey j| < 1 / 2 := fun j => by
    have := abs_v_le (A := A) (s := s) (ey := ey) j; linarith
  have hfeas := inexStep_feasible hs hu hv
  refine ⟨hfeas, ?_, ?_⟩
  · have hle := prox_update_le (ey := ey) hA hμ hs.2 hθ1 hfeas.2
    rw [← sq_expand]
    exact pow_le_pow_left₀ (prox_nonneg) hle 2
  · have hh := norm_h_le (ey := ey) hδ
    have hE0 : 0 ≤ relErr A s ey := norm2_nonneg _
    have hb : norm2 (hVec A b μ s ey) ≤ proximity A b μ s ^ 2 + 3 / 20 * proximity A b μ s := by
      linarith
    have hsq := pow_le_pow_left₀ (norm2_nonneg _) hb 2
    nlinarith [hsq]

end

end QCertBench.DLBMINEXACT
