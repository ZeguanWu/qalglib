import QCertBench.DISCADIAB.Wave

/-!
# DISCADIAB: the expansion (86)–(91) and the diagonal bound (94) under `Hyp15`
-/

namespace QCertBench.DISCADIAB

open Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Hyp

variable {T : ℕ} {W : ℕ → Matrix ι ι ℂ} {σP : ℕ → Set ℂ} {c₁ c₂ : ℕ → ℝ} {Δ : ℕ → ℕ → ℝ}
  (H : Hyp15 T W σP c₁ c₂ Δ)
include H

theorem Hyp15.U_unitary {m : ℕ} (hm : m ≤ T) : evolution W m ∈ _root_.unitary (Matrix ι ι ℂ) := by
  induction m with
  | zero => exact one_mem _
  | succ m ih => exact mul_mem (H.unitary m (by omega)) (ih (by omega))

theorem Hyp15.UA_unitary {m : ℕ} (hm : m ≤ T) :
    adiabaticEvolution W σP m ∈ _root_.unitary (Matrix ι ι ℂ) := (H.prop4 hm).1

theorem Hyp15.wave_unitary {m : ℕ} (hm : m ≤ T) : wave W σP m ∈ _root_.unitary (Matrix ι ι ℂ) :=
  mul_mem (Unitary.star_mem (H.UA_unitary hm)) (H.U_unitary hm)

theorem Hyp15.norm_wave_le {m : ℕ} (hm : m ≤ T) : ‖wave W σP m‖ ≤ 1 :=
  norm_unitary_le (H.wave_unitary hm)

/-- Proposition 5 (one step): `Ω(m+1) − Ω(m) = t(m+1)Ω(m)`. -/
theorem Hyp15.wave_succ_sub {m : ℕ} (hm : m + 1 ≤ T) :
    wave W σP (m + 1) - wave W σP m = tterm W σP (m + 1) * wave W σP m := by
  have hA := H.UA_unitary (m := m) (by omega)
  have hV := H.V_unitary hm
  have hWA := H.WA_unitary hm
  set A := adiabaticEvolution W σP m
  set B := WA W σP m
  set V := Vop W σP m
  set U := evolution W m
  have hA' : adiabaticEvolution W σP (m + 1) = B * A := rfl
  have hU' : evolution W (m + 1) = W m * U := rfl
  have e1 : A * star A = 1 := Unitary.mul_star_self_of_mem hA
  have e2 : star V * V = 1 := Unitary.star_mul_self_of_mem hV
  have e3 : star B * B = 1 := Unitary.star_mul_self_of_mem hWA
  have k1 : star A = star (B * A) * B := by rw [star_mul, mul_assoc, e3, mul_one]
  have k2 : (B * A) * star A = B := by rw [mul_assoc, e1, mul_one]
  have k4 : star V * B = W m := by
    show star V * (V * W m) = W m
    rw [← mul_assoc, e2, one_mul]
  have k3 : star (B * A) * (star V - 1) * (B * A) * (star A * U) =
      star (B * A) * (star V * B - B) * U := by
    rw [show star (B * A) * (star V - 1) * (B * A) * (star A * U) =
      star (B * A) * (star V - 1) * ((B * A) * star A) * U by noncomm_ring, k2]
    noncomm_ring
  unfold wave tterm
  rw [show m + 1 - 1 = m by omega, hA', hU', k3, k4, k1]
  noncomm_ring

/-- Proposition 5 summed, CAS22 (86): `Ω(m) − I = ∑_{n=1}^m t(n)Ω(n−1)`. -/
theorem Hyp15.wave_sub_one {m : ℕ} (hm : m ≤ T) :
    wave W σP m - 1 = ∑ n ∈ Ico 1 (m + 1), tterm W σP n * wave W σP (n - 1) := by
  induction m with
  | zero => simp [wave, adiabaticEvolution, evolution]
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ← ih (by omega), show m + 1 - 1 = m by omega,
      ← H.wave_succ_sub hm]
    abel

/-- CAS22 (17): `‖U(m) − U^A(m)‖ = ‖Ω(m) − I‖`. -/
theorem Hyp15.norm_sub_eq {m : ℕ} (hm : m ≤ T) :
    ‖evolution W m - adiabaticEvolution W σP m‖ = ‖wave W σP m - 1‖ := by
  have hA := H.UA_unitary hm
  rw [← norm_unitary_mul hA (wave W σP m - 1)]
  congr 1
  unfold wave
  rw [mul_sub, ← mul_assoc, Unitary.mul_star_self_of_mem hA, one_mul, mul_one]

theorem Hyp15.proj0_star_UA {n : ℕ} (hn : n ≤ T) :
    proj W σP 0 * star (adiabaticEvolution W σP n) =
      star (adiabaticEvolution W σP n) * proj W σP n := by
  have h := congrArg star (H.prop4 hn).2
  simp only [star_mul, (H.isStarProj (n := 0) (by omega)).isSelfAdjoint.star_eq,
    (H.isStarProj hn).isSelfAdjoint.star_eq] at h
  exact h

theorem Hyp15.UA_proj0 {n : ℕ} (hn : n ≤ T) :
    adiabaticEvolution W σP n * proj W σP 0 = proj W σP n * adiabaticEvolution W σP n :=
  (H.prop4 hn).2

theorem Hyp15.q0_star_UA {n : ℕ} (hn : n ≤ T) :
    (1 - proj W σP 0) * star (adiabaticEvolution W σP n) =
      star (adiabaticEvolution W σP n) * (1 - proj W σP n) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, H.proj0_star_UA hn]

theorem Hyp15.UA_q0 {n : ℕ} (hn : n ≤ T) :
    adiabaticEvolution W σP n * (1 - proj W σP 0) =
      (1 - proj W σP n) * adiabaticEvolution W σP n := by
  rw [sub_mul, mul_sub, one_mul, mul_one, H.UA_proj0 hn]

/-- `‖t(n)‖ = ‖V(n−1) − I‖ ≤ 𝒟₂(z(n−1))`. -/
theorem Hyp15.norm_tterm_le {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ T) :
    ‖tterm W σP n‖ ≤ D₂ (zArg T c₁ Δ (n - 1)) := by
  have hA := H.UA_unitary hn
  unfold tterm
  rw [norm_mul_unitary hA, norm_unitary_mul (Unitary.star_mem hA),
    show star (Vop W σP (n - 1)) - 1 = star (Vop W σP (n - 1) - 1) by simp, norm_star]
  exact H.norm_V_sub_one_le (by omega)

/-! ### The diagonal terms (88), (89) -/

/-- One diagonal summand: `‖L t(n) L‖ ≤ (𝒟₁(z) − 1)(1 + z) + 3z²` with `z = z(n−1)`, for
`L = P₀` and `L = Q₀`. -/
theorem Hyp15.norm_diag_term_le {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ T) (L : Matrix ι ι ℂ)
    (hL : L = proj W σP 0 ∨ L = 1 - proj W σP 0) :
    ‖L * tterm W σP n * L‖ ≤
      (D₁ (zArg T c₁ Δ (n - 1)) - 1) * (1 + zArg T c₁ Δ (n - 1)) +
        3 * zArg T c₁ Δ (n - 1) ^ 2 := by
  have hA := H.UA_unitary hn
  have pn := H.isStarProj hn
  have pm := H.isStarProj (n := n - 1) (by omega)
  have hz := H.norm_DP_le (n := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hz
  have hz1 := H.zArg_lt_one (n := n - 1) (by omega)
  set A := adiabaticEvolution W σP n
  set Y := star (Vop W σP (n - 1)) - 1
  have expand : ∀ L' L'' : Matrix ι ι ℂ, L * (star A * Y * A) * L =
      (L * star A) * Y * (A * L) := fun _ _ => by noncomm_ring
  have shrink : ∀ M : Matrix ι ι ℂ, ‖star A * M * A‖ = ‖M‖ := fun M => by
    rw [norm_mul_unitary hA, norm_unitary_mul (Unitary.star_mem hA)]
  unfold tterm
  rcases hL with rfl | rfl
  · rw [expand 0 0, H.proj0_star_UA hn, H.UA_proj0 hn,
      show star A * proj W σP n * Y * (proj W σP n * A) =
        star A * (proj W σP n * Y * proj W σP n) * A by noncomm_ring, shrink]
    unfold Y Vop
    rw [show n - 1 + 1 = n by omega]
    exact norm_diag_le pm pn hz hz1
  · rw [expand 0 0, H.q0_star_UA hn, H.UA_q0 hn,
      show star A * (1 - proj W σP n) * Y * ((1 - proj W σP n) * A) =
        star A * ((1 - proj W σP n) * Y * (1 - proj W σP n)) * A by noncomm_ring, shrink]
    unfold Y Vop
    rw [show n - 1 + 1 = n by omega, ← katoRot_one_sub]
    have hzq : ‖(1 - proj W σP n) - (1 - proj W σP (n - 1))‖ ≤ zArg T c₁ Δ (n - 1) := by
      rw [show (1 - proj W σP n) - (1 - proj W σP (n - 1)) = -(proj W σP n - proj W σP (n - 1)) by
        abel, norm_neg]
      exact hz
    exact norm_diag_le pm.one_sub pn.one_sub hzq hz1

/-- The diagonal sum `∑_{n=0}^{m−1} [12c₁²/(T²Δ₁²) + 2c₁²/(T²Δ₁²)(1 − z)⁻¹]` of (94). -/
noncomputable def diagBound (T : ℕ) (c₁ : ℕ → ℝ) (Δ : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ range m, (12 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ 1 n ^ 2) +
    2 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ 1 n ^ 2) * (1 - zArg T c₁ Δ n)⁻¹)

/-- CAS22 (94): `‖∑_{n=1}^m L t(n) L Ω(n−1)‖ ≤ diagBound` for `L = P₀, Q₀`. -/
theorem Hyp15.norm_diag_sum_le {m : ℕ} (hm : m ≤ T) (L : Matrix ι ι ℂ)
    (hL : L = proj W σP 0 ∨ L = 1 - proj W σP 0) :
    ‖∑ n ∈ Ico 1 (m + 1), L * tterm W σP n * L * wave W σP (n - 1)‖ ≤ diagBound T c₁ Δ m := by
  refine (norm_sum_le _ _).trans ?_
  unfold diagBound
  rw [Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [show 1 + j - 1 = j by omega]
  have hz0 := H.zArg_nonneg (n := j) (by omega)
  have hz1 := H.zArg_lt_one (n := j) (by omega)
  have hT := H.T_pos'
  have hΔ := H.Δ_pos (k := 1) (by norm_num) (n := j) (by omega)
  have t1 := H.norm_diag_term_le (n := 1 + j) (by omega) (by omega) L hL
  rw [show 1 + j - 1 = j by omega] at t1
  have hw := H.norm_wave_le (m := j) (by omega)
  have e : 3 * zArg T c₁ Δ j ^ 2 = 12 * c₁ j ^ 2 / ((T : ℝ) ^ 2 * Δ 1 j ^ 2) := by
    unfold zArg; field_simp; ring
  have e' : zArg T c₁ Δ j ^ 2 / (2 * (1 - zArg T c₁ Δ j)) =
      2 * c₁ j ^ 2 / ((T : ℝ) ^ 2 * Δ 1 j ^ 2) * (1 - zArg T c₁ Δ j)⁻¹ := by
    have h1z : (1 - zArg T c₁ Δ j) ≠ 0 := by linarith
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
    congr 1
    unfold zArg; field_simp
  calc ‖L * tterm W σP (1 + j) * L * wave W σP j‖ ≤ ‖L * tterm W σP (1 + j) * L‖ * 1 :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    _ ≤ (D₁ (zArg T c₁ Δ j) - 1) * (1 + zArg T c₁ Δ j) + 3 * zArg T c₁ Δ j ^ 2 := by
        rw [mul_one]; exact t1
    _ ≤ zArg T c₁ Δ j ^ 2 / (2 * (1 - zArg T c₁ Δ j)) + 3 * zArg T c₁ Δ j ^ 2 := by
        gcongr; exact D₁_sub_one_mul_le hz0 hz1
    _ = _ := by rw [e, e']; ring

end Hyp

end QCertBench.DISCADIAB
