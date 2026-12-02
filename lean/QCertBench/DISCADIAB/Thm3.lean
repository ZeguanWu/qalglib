import QCertBench.DISCADIAB.Thm3G

/-!
# DISCADIAB: CAS22 Theorem 3 from Theorem 15 (§III.F, App. D3, (107)–(108))
-/

namespace QCertBench.DISCADIAB

open Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Hyp

variable {T : ℕ} {W : ℕ → Matrix ι ι ℂ} {σP : ℕ → Set ℂ} {c₁ c₂ : ℕ → ℝ} {Δ : ℕ → ℝ}
  (H : Hyp3 T W σP c₁ c₂ Δ)
include H

/-- One summand of the four `n ≥ 1` sums of (80), bounded as in (107)–(108):
`≤ 305 ĉ²/(T²Δ̌³) + 32 ĉ₂/(T²Δ̌²) + 8ξ₂ ĉ²/(T²Δ̌²)`. -/
theorem Hyp3.sum_term_le {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ T) :
    4 * (1 / Δ (n + 1) + 2 / Δ n) * D₂ (zArg T c₁ (fun _ n => Δ n) n) *
        D₂ (zArg T c₁ (fun _ n => Δ n) (n - 1)) +
      4 * G₃ T c₁ c₂ (fun _ n => Δ n) (n - 1) / ((T : ℝ) ^ 2 * Δ n) +
      4 * c₁ n / (Real.pi * T * (1 - Real.cos (Δ n / 2))) *
        D₂ (zArg T c₁ (fun _ n => Δ n) (n - 1)) +
      4 * G₄ T c₁ c₂ (fun _ n => Δ n) (n - 1) / (T * Δ n) *
        D₂ (zArg T c₁ (fun _ n => Δ n) (n - 1)) ≤
    305 * (hatc T 1 c₁ n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 3)) +
      32 * (hatc T 2 c₂ n / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 2)) +
      8 * ξ₂ * (hatc T 1 c₁ n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 2)) := by
  have H15 := H.toHyp15
  obtain ⟨hd, -, hc, he, hL, hT⟩ := H.basic h1 hn
  obtain ⟨z0, z0', z1, z1', zw⟩ := H.zs h1 hn
  obtain ⟨hG3', hG3, hG4⟩ := H.G_le h1 hn
  set ĉ := hatc T 1 c₁ n
  set e := hatc T 2 c₂ n
  set d := checkΔ T Δ n
  set w2 := 2 * ĉ / (T * d)
  set X := ĉ ^ 2 / ((T : ℝ) ^ 2 * d ^ 3)
  set Y := e / ((T : ℝ) ^ 2 * d ^ 2)
  set Z := ĉ ^ 2 / ((T : ℝ) ^ 2 * d ^ 2)
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have hξ2 := ξ₂_pos
  have hπ := Real.pi_pos
  set z0v := zArg T c₁ (fun _ n => Δ n) (n - 1)
  set z1v := zArg T c₁ (fun _ n => Δ n) n
  have dz0 : D₂ z0v ≤ ξ₂ * w2 := (D₂_le_ξ₂ z0 (z0'.trans zw)).trans (by gcongr)
  have dz1 : D₂ z1v ≤ ξ₂ * w2 := (D₂_le_ξ₂ z1 (z1'.trans zw)).trans (by gcongr)
  have dz0' : 0 ≤ D₂ z0v := D₂_nonneg z0 (by linarith)
  have dz1' : 0 ≤ D₂ z1v := D₂_nonneg z1 (by linarith)
  have hΔn : d ≤ Δ n := checkΔ_le (by omega) (by omega) (by omega)
  have hΔn1 : d ≤ Δ (n + 1) := checkΔ_le (by omega) (by omega) (by omega)
  have hw2 : w2 ≤ 1 / 2 := zw
  have hw0 : 0 ≤ w2 := by positivity
  -- `g₃/(T²d)` in the atoms `X, Y`
  set q := g₃b T c₁ c₂ Δ n / ((T : ℝ) ^ 2 * d)
  have hd0 : d ≠ 0 := hd.ne'
  have hT0 : (T : ℝ) ≠ 0 := hT.ne'
  have hq : q = (3 * Real.pi * ξ₃ / 2 + (2 * Real.pi + 8) * ξ₁) * X + (3 * ξ₃ / 2 + 2 * ξ₁) * Y := by
    have hd0' : checkΔ T Δ n ≠ 0 := hd0
    simp only [q, X, Y, g₃b, g₁b, d, ĉ, e]
    field_simp
    ring
  have hg3 : 0 ≤ g₃b T c₁ c₂ Δ n := hG3'.trans hG3
  have hq0 : 0 ≤ q := by positivity
  -- the four bounds
  have h1d : 1 / Δ (n + 1) ≤ 1 / d := one_div_le_one_div_of_le hd hΔn1
  have h2d : 2 / Δ n ≤ 2 / d := div_le_div_of_nonneg_left (by norm_num) hd hΔn
  have hxw : 0 ≤ ξ₂ * w2 := by positivity
  have hS1 : 4 * (1 / Δ (n + 1) + 2 / Δ n) * D₂ z1v * D₂ z0v ≤ 48 * ξ₂ ^ 2 * X := by
    calc 4 * (1 / Δ (n + 1) + 2 / Δ n) * D₂ z1v * D₂ z0v
        ≤ 4 * (1 / d + 2 / d) * (ξ₂ * w2) * (ξ₂ * w2) := by gcongr
      _ = 48 * ξ₂ ^ 2 * X := by simp only [w2, X]; field_simp; ring
  have hS2 : 4 * G₃ T c₁ c₂ (fun _ n => Δ n) (n - 1) / ((T : ℝ) ^ 2 * Δ n) ≤ 4 * q := by
    calc _ ≤ 4 * g₃b T c₁ c₂ Δ n / ((T : ℝ) ^ 2 * d) := by gcongr
      _ = 4 * q := by simp only [q]; ring
  have hcos := one_sub_cos_ge (θ := Δ n) (H.Δ_pos (by omega)).le (H.Δ_le_pi (by omega))
  have hden : d ^ 2 / Real.pi ≤ Real.pi * (1 - Real.cos (Δ n / 2)) := by
    rw [div_le_iff₀ hπ]
    have : d ^ 2 ≤ Δ n ^ 2 := by gcongr
    have e2 : Real.pi * (Real.pi * (Δ n ^ 2 / Real.pi ^ 2)) = Δ n ^ 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hcos (le_of_lt (mul_pos hπ hπ))]
  have hS3 : 4 * c₁ n / (Real.pi * T * (1 - Real.cos (Δ n / 2))) * D₂ z0v ≤
      8 * Real.pi * ξ₂ * X := by
    have hcn := H.c₁_le (n := n) (j := n) (by omega) (by omega) hn
    have hc0 := H15.c₁_nonneg hn
    have hpos : 0 < (T : ℝ) * (d ^ 2 / Real.pi) := by positivity
    have hden' : (T : ℝ) * (d ^ 2 / Real.pi) ≤ T * (Real.pi * (1 - Real.cos (Δ n / 2))) :=
      mul_le_mul_of_nonneg_left hden hT.le
    calc 4 * c₁ n / (Real.pi * T * (1 - Real.cos (Δ n / 2))) * D₂ z0v
        ≤ 4 * ĉ / (T * (d ^ 2 / Real.pi)) * (ξ₂ * w2) := by
          rw [show Real.pi * T * (1 - Real.cos (Δ n / 2)) =
            T * (Real.pi * (1 - Real.cos (Δ n / 2))) by ring]
          gcongr
      _ = 8 * Real.pi * ξ₂ * X := by simp only [w2, X]; field_simp; ring
  have hS4 : 4 * G₄ T c₁ c₂ (fun _ n => Δ n) (n - 1) / (T * Δ n) * D₂ z0v ≤
      2 * ξ₂ * q + 8 * ξ₂ * Z := by
    have hG4' : 0 ≤ G₄ T c₁ c₂ (fun _ n => Δ n) (n - 1) := by
      unfold G₄
      have := H15.c₁_nonneg (n := n - 1) (by omega)
      positivity
    calc 4 * G₄ T c₁ c₂ (fun _ n => Δ n) (n - 1) / (T * Δ n) * D₂ z0v
        ≤ 4 * (g₃b T c₁ c₂ Δ n / T + ĉ) / (T * d) * (ξ₂ * w2) := by gcongr
      _ = 4 * ξ₂ * w2 * q + 8 * ξ₂ * Z := by simp only [w2, q, Z]; field_simp; ring
      _ ≤ 2 * ξ₂ * q + 8 * ξ₂ * Z := by
          have : 4 * ξ₂ * w2 * q ≤ 4 * ξ₂ * (1 / 2) * q := by gcongr
          linarith
  have c305 := const_305
  have c32 := const_32
  calc _ ≤ 48 * ξ₂ ^ 2 * X + 4 * q + 8 * Real.pi * ξ₂ * X + (2 * ξ₂ * q + 8 * ξ₂ * Z) := by
        linarith
    _ = (48 * ξ₂ ^ 2 + 6 * Real.pi * ξ₃ + (8 * Real.pi + 32) * ξ₁ + 8 * Real.pi * ξ₂ +
          3 * Real.pi * ξ₂ * ξ₃ + (4 * Real.pi + 16) * ξ₁ * ξ₂) * X +
        (6 * ξ₃ + 8 * ξ₁ + 3 * ξ₂ * ξ₃ + 4 * ξ₁ * ξ₂) * Y + 8 * ξ₂ * Z := by
        rw [hq]; ring
    _ ≤ 305 * X + 32 * Y + 8 * ξ₂ * Z := by
        rw [c32]
        have := mul_le_mul_of_nonneg_right c305 hX
        linarith

/-- The two `n ≥ 0` sums of (80), one summand: `≤ 32 ĉ²/(T²Δ̌²)`. -/
theorem Hyp3.range_term_le {n : ℕ} (hn : n + 1 ≤ T) :
    24 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ n ^ 2) +
        4 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ n ^ 2) * (1 - zArg T c₁ (fun _ n => Δ n) n)⁻¹ ≤
      32 * (hatc T 1 c₁ n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 2)) := by
  have H15 := H.toHyp15
  have hT := H15.T_pos'
  have hd := H.checkΔ_pos (n := n) (by omega)
  have hΔ := H.Δ_pos (n := n) (by omega)
  have hdΔ : checkΔ T Δ n ≤ Δ n := checkΔ_le (by omega) (by omega) (by omega)
  have hc0 := H15.c₁_nonneg hn
  have hcl := H.c₁_le (n := n) (j := n) (by omega) (by omega) hn
  obtain ⟨hz, hzw⟩ := H.zArg_le (n := n) (j := n) (by omega) (by omega) (by omega) hn
  have hz0 := H15.zArg_nonneg hn
  have hinv : (1 - zArg T c₁ (fun _ n => Δ n) n)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have key : c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ n ^ 2) ≤
      hatc T 1 c₁ n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 2) :=
    div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
  have k0 : 0 ≤ c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ n ^ 2) := by positivity
  have k1 : 0 ≤ (1 - zArg T c₁ (fun _ n => Δ n) n)⁻¹ := inv_nonneg.mpr (by linarith)
  calc _ = 24 * (c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ n ^ 2)) +
        4 * (c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ n ^ 2)) * (1 - zArg T c₁ (fun _ n => Δ n) n)⁻¹ := by ring
    _ ≤ 24 * (hatc T 1 c₁ n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 2)) +
        4 * (hatc T 1 c₁ n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 2)) * 2 := by gcongr
    _ = _ := by ring

/-- `bound15 ≤ bound3` (CAS22 (107)–(108)). -/
theorem Hyp3.bound15_le_bound3 {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ T) :
    bound15 T c₁ c₂ (fun _ n => Δ n) m ≤ bound3 T c₁ c₂ Δ m := by
  have H15 := H.toHyp15
  have hT := H15.T_pos'
  have hξ2 := ξ₂_pos
  -- boundary terms
  have hA1 : 4 / Δ 1 * D₂ (zArg T c₁ (fun _ n => Δ n) 0) ≤
      12 * hatc T 1 c₁ 0 / (T * checkΔ T Δ 0 ^ 2) := by
    have hd := H.checkΔ_pos (n := 0) (by omega)
    have hc := (H15.c₁_nonneg (n := 0) (by omega)).trans
      (H.c₁_le (n := 0) (j := 0) (by omega) (by omega) (by omega))
    obtain ⟨hz, hzw⟩ := H.zArg_le (n := 0) (j := 0) (by omega) (by omega) (by omega) (by omega)
    have hz0 := H15.zArg_nonneg (n := 0) (by omega)
    have hd1 : checkΔ T Δ 0 ≤ Δ 1 := checkΔ_le (by omega) (by omega) (by omega)
    calc 4 / Δ 1 * D₂ (zArg T c₁ (fun _ n => Δ n) 0)
        ≤ 4 / checkΔ T Δ 0 * (ξ₂ * (2 * hatc T 1 c₁ 0 / (T * checkΔ T Δ 0))) := by
          have hD := D₂_le_ξ₂ hz0 (hz.trans hzw)
          have hD' := D₂_nonneg hz0 (by linarith : zArg T c₁ (fun _ n => Δ n) 0 < 1)
          have hD'' : D₂ (zArg T c₁ (fun _ n => Δ n) 0) ≤
              ξ₂ * (2 * hatc T 1 c₁ 0 / (T * checkΔ T Δ 0)) :=
            hD.trans (mul_le_mul_of_nonneg_left hz hξ2.le)
          have h1d : 4 / Δ 1 ≤ 4 / checkΔ T Δ 0 := div_le_div_of_nonneg_left (by norm_num) hd hd1
          gcongr
      _ = 8 * ξ₂ * hatc T 1 c₁ 0 / (T * checkΔ T Δ 0 ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr; exact const_12
  have hdm := H.checkΔ_pos (n := m) hm
  have hcm := (H15.c₁_nonneg (n := m - 1) (by omega)).trans
    (H.c₁_le (n := m) (j := m - 1) (by omega) (by omega) (by omega))
  obtain ⟨hzm, hzmw⟩ := H.zArg_le (n := m) (j := m - 1) hm (by omega) (by omega) (by omega)
  have hzm0 := H15.zArg_nonneg (n := m - 1) (by omega)
  have hDm := D₂_le_ξ₂ hzm0 (hzm.trans hzmw)
  have hDm' := D₂_nonneg hzm0 (by linarith : zArg T c₁ (fun _ n => Δ n) (m - 1) < 1)
  have hD2m : D₂ (zArg T c₁ (fun _ n => Δ n) (m - 1)) ≤
      ξ₂ * (2 * hatc T 1 c₁ m / (T * checkΔ T Δ m)) := hDm.trans (by gcongr)
  have hA2 : 4 / Δ m * D₂ (zArg T c₁ (fun _ n => Δ n) (m - 1)) ≤
      12 * hatc T 1 c₁ m / (T * checkΔ T Δ m ^ 2) := by
    have hdmm : checkΔ T Δ m ≤ Δ m := checkΔ_le (by omega) (by omega) hm
    have h4d : 4 / Δ m ≤ 4 / checkΔ T Δ m := div_le_div_of_nonneg_left (by norm_num) hdm hdmm
    calc 4 / Δ m * D₂ (zArg T c₁ (fun _ n => Δ n) (m - 1))
        ≤ 4 / checkΔ T Δ m * (ξ₂ * (2 * hatc T 1 c₁ m / (T * checkΔ T Δ m))) := by gcongr
      _ = 8 * ξ₂ * hatc T 1 c₁ m / (T * checkΔ T Δ m ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr; exact const_12
  have hA3 : 2 * D₂ (zArg T c₁ (fun _ n => Δ n) (m - 1)) ≤
      6 * hatc T 1 c₁ m / (T * checkΔ T Δ m) := by
    calc 2 * D₂ (zArg T c₁ (fun _ n => Δ n) (m - 1))
        ≤ 2 * (ξ₂ * (2 * hatc T 1 c₁ m / (T * checkΔ T Δ m))) := by gcongr
      _ = 4 * ξ₂ * hatc T 1 c₁ m / (T * checkΔ T Δ m) := by ring
      _ ≤ _ := by gcongr; exact const_6
  -- the sums
  set X := fun n => hatc T 1 c₁ n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 3)
  set Y := fun n => hatc T 2 c₂ n / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 2)
  set Z := fun n => hatc T 1 c₁ n ^ 2 / ((T : ℝ) ^ 2 * checkΔ T Δ n ^ 2)
  have hZ0 : ∀ n ∈ range m, 0 ≤ Z n := fun n _ => by simp only [Z]; positivity
  have hS : ∑ n ∈ Ico 1 m, (4 * (1 / Δ (n + 1) + 2 / Δ n) * D₂ (zArg T c₁ (fun _ n => Δ n) n) *
        D₂ (zArg T c₁ (fun _ n => Δ n) (n - 1)) +
      4 * G₃ T c₁ c₂ (fun _ n => Δ n) (n - 1) / ((T : ℝ) ^ 2 * Δ n) +
      4 * c₁ n / (Real.pi * T * (1 - Real.cos (Δ n / 2))) *
        D₂ (zArg T c₁ (fun _ n => Δ n) (n - 1)) +
      4 * G₄ T c₁ c₂ (fun _ n => Δ n) (n - 1) / (T * Δ n) *
        D₂ (zArg T c₁ (fun _ n => Δ n) (n - 1))) ≤
      ∑ n ∈ Ico 1 m, (305 * X n + 32 * Y n + 8 * ξ₂ * Z n) :=
    Finset.sum_le_sum fun n hn => by
      have := Finset.mem_Ico.mp hn
      exact H.sum_term_le this.1 (by omega)
  have hR : ∑ n ∈ range m, (24 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ n ^ 2) +
        4 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ n ^ 2) * (1 - zArg T c₁ (fun _ n => Δ n) n)⁻¹) ≤
      ∑ n ∈ range m, 32 * Z n :=
    Finset.sum_le_sum fun n hn => H.range_term_le (by have := Finset.mem_range.mp hn; omega)
  have hsub : ∑ n ∈ Ico 1 m, 8 * ξ₂ * Z n ≤ ∑ n ∈ range m, 8 * ξ₂ * Z n :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
      have := Finset.mem_Ico.mp hn; exact Finset.mem_range.mpr this.2)
      (fun n hn _ => mul_nonneg (by positivity) (hZ0 n hn))
  have h44 : ∑ n ∈ range m, 32 * Z n + ∑ n ∈ range m, 8 * ξ₂ * Z n ≤ 44 * ∑ n ∈ range m, Z n := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn => by
      have := hZ0 n hn
      have := const_44
      nlinarith
  -- assemble
  have e15 : bound15 T c₁ c₂ (fun _ n => Δ n) m =
      4 / Δ 1 * D₂ (zArg T c₁ (fun _ n => Δ n) 0) +
        4 / Δ m * D₂ (zArg T c₁ (fun _ n => Δ n) (m - 1)) +
        2 * D₂ (zArg T c₁ (fun _ n => Δ n) (m - 1)) +
      ∑ n ∈ Ico 1 m, (4 * (1 / Δ (n + 1) + 2 / Δ n) * D₂ (zArg T c₁ (fun _ n => Δ n) n) *
          D₂ (zArg T c₁ (fun _ n => Δ n) (n - 1)) +
        4 * G₃ T c₁ c₂ (fun _ n => Δ n) (n - 1) / ((T : ℝ) ^ 2 * Δ n) +
        4 * c₁ n / (Real.pi * T * (1 - Real.cos (Δ n / 2))) *
          D₂ (zArg T c₁ (fun _ n => Δ n) (n - 1)) +
        4 * G₄ T c₁ c₂ (fun _ n => Δ n) (n - 1) / (T * Δ n) *
          D₂ (zArg T c₁ (fun _ n => Δ n) (n - 1))) +
      ∑ n ∈ range m, (24 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ n ^ 2) +
        4 * c₁ n ^ 2 / ((T : ℝ) ^ 2 * Δ n ^ 2) * (1 - zArg T c₁ (fun _ n => Δ n) n)⁻¹) := by
    unfold bound15
    simp only [Finset.sum_add_distrib]
    ring
  have e3 : bound3 T c₁ c₂ Δ m =
      12 * hatc T 1 c₁ 0 / (T * checkΔ T Δ 0 ^ 2) + 12 * hatc T 1 c₁ m / (T * checkΔ T Δ m ^ 2) +
        6 * hatc T 1 c₁ m / (T * checkΔ T Δ m) +
      (∑ n ∈ Ico 1 m, (305 * X n + 32 * Y n + 8 * ξ₂ * Z n) - ∑ n ∈ Ico 1 m, 8 * ξ₂ * Z n) +
      44 * ∑ n ∈ range m, Z n := by
    unfold bound3
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, X, Y, Z]
    ring
  rw [e15, e3]
  linarith

/-- **CAS22 Theorem 3** under `Hyp3`. -/
theorem Hyp3.theorem3 {m : ℕ} (hm : m ≤ T) :
    ‖evolution W m - adiabaticEvolution W σP m‖ ≤ bound3 T c₁ c₂ Δ m := by
  rcases Nat.eq_zero_or_pos m with rfl | h1
  · -- `U(0) = U^A(0) = I`; every term of (15) is nonnegative
    have H15 := H.toHyp15
    have hTp := H.T_pos
    have hT := H15.T_pos'
    simp only [evolution, adiabaticEvolution, sub_self, norm_zero]
    have hd0 := H.checkΔ_pos (n := 0) (by omega)
    have hc0 := (H15.c₁_nonneg (n := 0) (by omega)).trans
      (H.c₁_le (n := 0) (j := 0) (by omega) (by omega) (by omega))
    unfold bound3
    simp
    positivity
  · exact (H.toHyp15.theorem15 h1 hm).trans (H.bound15_le_bound3 h1 hm)

end Hyp

/-- **CAS22 Theorem 3.** -/
theorem theorem3 : Theorem3 ι := fun _ _ _ _ _ _ H _ hm => H.theorem3 hm

end QCertBench.DISCADIAB
