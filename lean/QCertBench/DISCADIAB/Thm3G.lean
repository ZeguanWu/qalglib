import QCertBench.DISCADIAB.Thm3Pre

/-!
# DISCADIAB: the bounds (103)–(106) on `𝒢_{T,k}(n₋/T)` (CAS22 App. D3, (D22)–(D25))

For `1 ≤ n ≤ T − 1`, with `ĉ = ĉ₁(n)`, `e = ĉ₂(n)`, `d = Δ̌(n)`, `w = ĉ/(Td) ≤ 1/4`:
`𝒢_{T,1}(n−1) ≤ g₁ = 2πĉ²/d² + 2e/d`, `𝒢_{T,2}(n−1) ≤ 2ξ₃ w g₁`,
`𝒢_{T,3}(n−1) ≤ g₃ = (3ξ₃/4) g₁ + ξ₁(g₁ + 8ĉ²/d²)`, `𝒢_{T,4}(n−1) ≤ g₃/T + ĉ`.
-/

namespace QCertBench.DISCADIAB

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Hyp

variable {T : ℕ} {W : ℕ → Matrix ι ι ℂ} {σP : ℕ → Set ℂ} {c₁ c₂ : ℕ → ℝ} {Δ : ℕ → ℝ}
  (H : Hyp3 T W σP c₁ c₂ Δ)
include H

/-- `g₁ = 2πĉ²/d² + 2e/d`, CAS22 (103). -/
noncomputable def g₁b (T : ℕ) (c₁ c₂ Δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * Real.pi * hatc T 1 c₁ n ^ 2 / checkΔ T Δ n ^ 2 + 2 * hatc T 2 c₂ n / checkΔ T Δ n

/-- `g₃ = (3ξ₃/4) g₁ + ξ₁(g₁ + 8ĉ²/d²)`, CAS22 (105). -/
noncomputable def g₃b (T : ℕ) (c₁ c₂ Δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  3 * ξ₃ / 4 * g₁b T c₁ c₂ Δ n + ξ₁ * (g₁b T c₁ c₂ Δ n + 8 * hatc T 1 c₁ n ^ 2 / checkΔ T Δ n ^ 2)

theorem Hyp3.basic {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ T) :
    0 < checkΔ T Δ n ∧ checkΔ T Δ n ≤ Real.pi ∧ 0 ≤ hatc T 1 c₁ n ∧ 0 ≤ hatc T 2 c₂ n ∧
      4 * hatc T 1 c₁ n ≤ T * checkΔ T Δ n ∧ (0 : ℝ) < T := by
  have H15 := H.toHyp15
  refine ⟨H.checkΔ_pos (by omega), ?_, ?_, ?_, H.large n (by omega), H15.T_pos'⟩
  · exact (checkΔ_le (by omega) (by omega) (by omega : n ≤ T)).trans (H.Δ_le_pi (by omega))
  · exact (H15.c₁_nonneg hn).trans (H.c₁_le (j := n) (by omega) (by omega) hn)
  · exact (H15.c₂_nonneg (n := n - 1) (by omega)).trans
      (H.c₂_le (j := n - 1) (by omega) (by omega) (by omega))

/-- CAS22 (103), (D22). -/
theorem Hyp3.G₁_le {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ T) :
    G₁ c₁ c₂ (fun _ n => Δ n) (n - 1) ≤ g₁b T c₁ c₂ Δ n ∧
      0 ≤ G₁ c₁ c₂ (fun _ n => Δ n) (n - 1) := by
  have H15 := H.toHyp15
  obtain ⟨hd, -, hc, he, -, -⟩ := H.basic h1 hn
  set ĉ := hatc T 1 c₁ n
  set e := hatc T 2 c₂ n
  set d := checkΔ T Δ n
  have hπ := Real.pi_pos
  have a0 := H15.c₁_nonneg (n := n - 1) (by omega)
  have a1 := H15.c₁_nonneg (n := n) hn
  have b0 := H15.c₂_nonneg (n := n - 1) (by omega)
  have la0 := H.c₁_le (n := n) (j := n - 1) (by omega) (by omega) (by omega)
  have la1 := H.c₁_le (n := n) (j := n) (by omega) (by omega) hn
  have lb0 := H.c₂_le (n := n) (j := n - 1) (by omega) (by omega) (by omega)
  have hΔ := H.Δ_pos (n := n - 1) (by omega)
  have hdΔ := checkΔ_le (Δ := Δ) (T := T) (n := n) (j := n - 1) (by omega) (by omega) (by omega)
  have hcos := one_sub_cos_ge (θ := Δ (n - 1)) hΔ.le (H.Δ_le_pi (by omega))
  have hcp : 0 < 1 - Real.cos (Δ (n - 1) / 2) :=
    lt_of_lt_of_le (by positivity) hcos
  have k1 : (c₁ (n - 1) ^ 2 + c₁ (n - 1) * c₁ (n - 1 + 1)) /
      (Real.pi * (1 - Real.cos (Δ (n - 1) / 2))) ≤ 2 * Real.pi * ĉ ^ 2 / d ^ 2 := by
    rw [show n - 1 + 1 = n by omega]
    have num : c₁ (n - 1) ^ 2 + c₁ (n - 1) * c₁ n ≤ 2 * ĉ ^ 2 := by nlinarith
    have den : d ^ 2 / Real.pi ≤ Real.pi * (1 - Real.cos (Δ (n - 1) / 2)) := by
      rw [div_le_iff₀ hπ]
      have : d ^ 2 ≤ Δ (n - 1) ^ 2 := by gcongr
      have : Δ (n - 1) ^ 2 / Real.pi ^ 2 * Real.pi ^ 2 = Δ (n - 1) ^ 2 := by field_simp
      nlinarith [hcos, mul_le_mul_of_nonneg_left hcos (le_of_lt (pow_pos hπ 2))]
    calc _ ≤ 2 * ĉ ^ 2 / (d ^ 2 / Real.pi) :=
          div_le_div₀ (by positivity) num (by positivity) den
      _ = _ := by field_simp
  have k2 : 2 * c₂ (n - 1) / Δ (n - 1) ≤ 2 * e / d :=
    div_le_div₀ (by positivity) (by linarith) hd hdΔ
  refine ⟨?_, ?_⟩
  · unfold G₁ g₁b
    exact add_le_add k1 k2
  · unfold G₁
    have : 0 ≤ c₁ (n - 1) ^ 2 + c₁ (n - 1) * c₁ (n - 1 + 1) := by
      have := H15.c₁_nonneg (n := n - 1 + 1) (by omega); positivity
    positivity

/-- `0 ≤ z(n−1), z(n) ≤ 2w ≤ 1/2` with `w = ĉ/(Td)`. -/
theorem Hyp3.zs {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ T) :
    0 ≤ zArg T c₁ (fun _ n => Δ n) (n - 1) ∧
      zArg T c₁ (fun _ n => Δ n) (n - 1) ≤ 2 * hatc T 1 c₁ n / (T * checkΔ T Δ n) ∧
      0 ≤ zArg T c₁ (fun _ n => Δ n) n ∧
      zArg T c₁ (fun _ n => Δ n) n ≤ 2 * hatc T 1 c₁ n / (T * checkΔ T Δ n) ∧
      2 * hatc T 1 c₁ n / (T * checkΔ T Δ n) ≤ 1 / 2 := by
  have H15 := H.toHyp15
  obtain ⟨a, b⟩ := H.zArg_le (n := n) (j := n - 1) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨c, -⟩ := H.zArg_le (n := n) (j := n) (by omega) (by omega) (by omega) hn
  exact ⟨H15.zArg_nonneg (by omega), a, H15.zArg_nonneg hn, c, b⟩

/-- CAS22 (104)–(106), (D23)–(D25). -/
theorem Hyp3.G_le {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ T) :
    0 ≤ G₃ T c₁ c₂ (fun _ n => Δ n) (n - 1) ∧
      G₃ T c₁ c₂ (fun _ n => Δ n) (n - 1) ≤ g₃b T c₁ c₂ Δ n ∧
      G₄ T c₁ c₂ (fun _ n => Δ n) (n - 1) ≤ g₃b T c₁ c₂ Δ n / T + hatc T 1 c₁ n := by
  have H15 := H.toHyp15
  obtain ⟨hd, -, hc, he, hL, hT⟩ := H.basic h1 hn
  obtain ⟨hG1, hG1'⟩ := H.G₁_le h1 hn
  obtain ⟨z0, z0', z1, z1', zw⟩ := H.zs h1 hn
  set ĉ := hatc T 1 c₁ n
  set d := checkΔ T Δ n
  set g1 := g₁b T c₁ c₂ Δ n
  set w2 := 2 * ĉ / (T * d)
  have hw2 : 0 ≤ w2 := by positivity
  have hw4 : w2 * (3 / 2) ≤ 3 / 4 := by linarith
  -- `𝒢_{T,2}(n−1) ≤ g₁ ξ₃ (2w)`
  have hmax0 : 0 ≤ max (zArg T c₁ (fun _ n => Δ n) (n - 1 + 1)) (zArg T c₁ (fun _ n => Δ n) (n - 1)) := by
    rw [show n - 1 + 1 = n by omega]; exact le_max_of_le_right z0
  have hmax : max (zArg T c₁ (fun _ n => Δ n) (n - 1 + 1)) (zArg T c₁ (fun _ n => Δ n) (n - 1)) ≤ w2 := by
    rw [show n - 1 + 1 = n by omega]; exact max_le z1' z0'
  have hD3 := D₃_le_ξ₃ hmax0 (hmax.trans zw)
  have hD3' : 0 ≤ D₃ (max (zArg T c₁ (fun _ n => Δ n) (n - 1 + 1)) (zArg T c₁ (fun _ n => Δ n) (n - 1))) := by
    unfold D₃
    have hm1 := hmax.trans zw
    have : 0 < 1 - (max (zArg T c₁ (fun _ n => Δ n) (n - 1 + 1)) (zArg T c₁ (fun _ n => Δ n) (n - 1))) ^ 2 := by
      nlinarith
    positivity
  have hξ3 := ξ₃_pos
  have hξ1 := ξ₁_pos
  have hG2 : G₂ T c₁ c₂ (fun _ n => Δ n) (n - 1) ≤ g1 * (ξ₃ * w2) := by
    unfold G₂
    calc _ ≤ g1 * D₃ (max (zArg T c₁ (fun _ n => Δ n) (n - 1 + 1)) (zArg T c₁ (fun _ n => Δ n) (n - 1))) :=
          mul_le_mul_of_nonneg_right hG1 hD3'
      _ ≤ g1 * (ξ₃ * w2) := by
          have : 0 ≤ g1 := hG1'.trans hG1
          gcongr
          exact hD3.trans (by gcongr)
  have hG2' : 0 ≤ G₂ T c₁ c₂ (fun _ n => Δ n) (n - 1) := by unfold G₂; positivity
  have hD1 := D₁_le_ξ₁ z0 (z0'.trans zw)
  have hD1' := D₁_nonneg (zArg T c₁ (fun _ n => Δ n) (n - 1))
  -- `8c₁(n−1)²/Δ(n−1)² ≤ 8ĉ²/d²`
  have h8 : 8 * c₁ (n - 1) ^ 2 / Δ (n - 1) ^ 2 ≤ 8 * ĉ ^ 2 / d ^ 2 := by
    have a0 := H15.c₁_nonneg (n := n - 1) (by omega)
    have la0 := H.c₁_le (n := n) (j := n - 1) (by omega) (by omega) (by omega)
    have hdΔ := checkΔ_le (Δ := Δ) (T := T) (n := n) (j := n - 1) (by omega) (by omega) (by omega)
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
  have hG3 : G₃ T c₁ c₂ (fun _ n => Δ n) (n - 1) ≤ g₃b T c₁ c₂ Δ n := by
    unfold G₃ g₃b
    have hg1 : 0 ≤ g1 := hG1'.trans hG1
    calc G₂ T c₁ c₂ (fun _ n => Δ n) (n - 1) * (1 + zArg T c₁ (fun _ n => Δ n) (n - 1)) +
          D₁ (zArg T c₁ (fun _ n => Δ n) (n - 1)) *
            (G₁ c₁ c₂ (fun _ n => Δ n) (n - 1) + 8 * c₁ (n - 1) ^ 2 / (fun _ n => Δ n) 1 (n - 1) ^ 2)
        ≤ g1 * (ξ₃ * w2) * (3 / 2) + ξ₁ * (g1 + 8 * ĉ ^ 2 / d ^ 2) := by
          have hz : 1 + zArg T c₁ (fun _ n => Δ n) (n - 1) ≤ 3 / 2 := by linarith
          have hG2t := hG2'.trans hG2
          gcongr
      _ ≤ 3 * ξ₃ / 4 * g1 + ξ₁ * (g1 + 8 * ĉ ^ 2 / d ^ 2) := by
          have : g1 * (ξ₃ * w2) * (3 / 2) = g1 * ξ₃ * (w2 * (3 / 2)) := by ring
          rw [this]
          have : g1 * ξ₃ * (w2 * (3 / 2)) ≤ g1 * ξ₃ * (3 / 4) :=
            mul_le_mul_of_nonneg_left hw4 (by positivity)
          linarith
  have hG3' : 0 ≤ G₃ T c₁ c₂ (fun _ n => Δ n) (n - 1) := by
    unfold G₃
    have : 0 ≤ G₁ c₁ c₂ (fun _ n => Δ n) (n - 1) + 8 * c₁ (n - 1) ^ 2 / (fun _ n => Δ n) 1 (n - 1) ^ 2 := by
      positivity
    positivity
  refine ⟨hG3', hG3, ?_⟩
  unfold G₄
  have la0 := H.c₁_le (n := n) (j := n - 1) (by omega) (by omega) (by omega)
  have : G₃ T c₁ c₂ (fun _ n => Δ n) (n - 1) / T ≤ g₃b T c₁ c₂ Δ n / T :=
    div_le_div_of_nonneg_right hG3 hT.le
  linarith

end Hyp

end QCertBench.DISCADIAB
