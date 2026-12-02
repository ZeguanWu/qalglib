import QCertBench.DISCADIAB.OffDiag

/-!
# DISCADIAB: the off-diagonal bound (100) through Lemma 14
-/

namespace QCertBench.DISCADIAB

open Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Hyp

variable {T : ℕ} {W : ℕ → Matrix ι ι ℂ} {σP : ℕ → Set ℂ} {c₁ c₂ : ℕ → ℝ} {Δ : ℕ → ℕ → ℝ}
  (H : Hyp15 T W σP c₁ c₂ Δ)
include H

theorem Hyp15.LR_norms {L R : Matrix ι ι ℂ} {ε : ℂ}
    (hLR : (L = 1 - proj W σP 0 ∧ R = proj W σP 0 ∧ ε = -1) ∨
      (L = proj W σP 0 ∧ R = 1 - proj W σP 0 ∧ ε = 1)) :
    ‖L‖ ≤ 1 ∧ ‖R‖ ≤ 1 ∧ ‖ε‖ = 1 := by
  have p0 := H.isStarProj (n := 0) (by omega)
  rcases hLR with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨norm_starProj_le p0.one_sub, norm_starProj_le p0, by simp⟩
  · exact ⟨norm_starProj_le p0, norm_starProj_le p0.one_sub, by simp⟩

/-- One summand of `𝓢`: `‖C(n)Y(n) + f(n)DY(n)‖ ≤ offTerm(n)`, CAS22 (98)–(99) with (D17)–(D21). -/
theorem Hyp15.norm_S_term_le {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ T) {L R : Matrix ι ι ℂ} {ε : ℂ}
    (hLR : (L = 1 - proj W σP 0 ∧ R = proj W σP 0 ∧ ε = -1) ∨
      (L = proj W σP 0 ∧ R = 1 - proj W σP 0 ∧ ε = 1)) :
    ‖Cop (adiabaticEvolution W σP) (WA W σP) (Vop W σP) (Xtn W σP) L R n * Yn W σP n +
        fop (adiabaticEvolution W σP) (Xtn W σP) L R n * (Yn W σP (n + 1) - Yn W σP n)‖ ≤
      offTerm T c₁ c₂ Δ n := by
  obtain ⟨hL, hR, -⟩ := H.LR_norms hLR
  have hUA := H.UA_unitary (m := n) (by omega)
  have hUA' := H.UA_unitary (m := n + 1) hn
  have hWA := H.WA_unitary hn
  have hT := H.T_pos'
  have hΔ0 := H.Δ_pos (k := 0) (by norm_num) (n := n) (by omega)
  have hΔ0' := H.Δ_pos (k := 0) (by norm_num) (n := n + 1) (by omega)
  have hΔ1 := H.Δ_pos (k := 1) (by norm_num) (n := n) hn
  have d0 := H.D₂_nonneg' (n := n - 1) (by omega)
  have d1 := H.D₂_nonneg' (n := n) hn
  have g3 := H.G₃_nonneg (n := n - 1) (by omega)
  have hc1 := H.c₁_nonneg hn
  -- the pieces
  have hX := H.norm_Xtn_le (n := n) h1 (by omega)
  have hX' := H.norm_Xtn_le (n := n + 1) (by omega) hn
  rw [show n + 1 - 1 = n by omega] at hX'
  have hDX := H.norm_DXtn_le h1 hn
  have hDWA := H.norm_DWA_le' h1 hn
  have hA : ‖Aop (WA W σP) (Vop W σP) n‖ ≤ D₂ (zArg T c₁ Δ n) := by
    unfold Aop
    rw [norm_mul_unitary hWA, show star (Vop W σP n) - 1 = star (Vop W σP n - 1) by simp,
      norm_star]
    exact H.norm_V_sub_one_le hn
  have hB : ‖Bop (WA W σP) (Xtn W σP) n‖ ≤
      ‖Xtn W σP (n + 1) - Xtn W σP n‖ + ‖WA W σP n - WA W σP (n - 1)‖ * ‖Xtn W σP n‖ := by
    unfold Bop
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
    rw [norm_mul_unitary hWA]
  have hC : ‖Cop (adiabaticEvolution W σP) (WA W σP) (Vop W σP) (Xtn W σP) L R n‖ ≤
      2 * (‖Aop (WA W σP) (Vop W σP) n‖ * ‖Xtn W σP n‖) + ‖Bop (WA W σP) (Xtn W σP) n‖ := by
    unfold Cop
    refine (norm_sandwich_le hL hR hUA hUA).trans ?_
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans ?_
    have := norm_mul_le (Aop (WA W σP) (Vop W σP) n) (Xtn W σP n)
    have := norm_mul_le (Xtn W σP n) (Aop (WA W σP) (Vop W σP) n)
    linarith [mul_comm ‖Aop (WA W σP) (Vop W σP) n‖ ‖Xtn W σP n‖]
  have hf : ‖fop (adiabaticEvolution W σP) (Xtn W σP) L R n‖ ≤ ‖Xtn W σP (n + 1)‖ := by
    unfold fop
    exact norm_sandwich_le hL hR hUA hUA'
  have hY : ‖Yn W σP n‖ ≤ 1 := H.norm_wave_le (by omega)
  have hDY : ‖Yn W σP (n + 1) - Yn W σP n‖ ≤ D₂ (zArg T c₁ Δ (n - 1)) := by
    unfold Yn
    have hw := H.wave_succ_sub (m := n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at hw
    rw [show n + 1 - 1 = n by omega, hw]
    refine (norm_mul_le _ _).trans ?_
    have := H.norm_tterm_le (n := n) h1 (by omega)
    have := H.norm_wave_le (m := n - 1) (by omega)
    nlinarith [norm_nonneg (tterm W σP n)]
  -- combine
  set a := ‖Aop (WA W σP) (Vop W σP) n‖
  set x := ‖Xtn W σP n‖
  set x' := ‖Xtn W σP (n + 1)‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hx0 : 0 ≤ x := norm_nonneg _
  calc _ ≤ ‖Cop (adiabaticEvolution W σP) (WA W σP) (Vop W σP) (Xtn W σP) L R n‖ * 1 +
        x' * D₂ (zArg T c₁ Δ (n - 1)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
        · exact (norm_mul_le _ _).trans (mul_le_mul hf hDY (norm_nonneg _) (norm_nonneg _))
    _ ≤ (2 * (a * x) + (‖Xtn W σP (n + 1) - Xtn W σP n‖ +
          ‖WA W σP n - WA W σP (n - 1)‖ * x)) * 1 + x' * D₂ (zArg T c₁ Δ (n - 1)) := by
        gcongr; exact hC.trans (by linarith)
    _ ≤ (2 * (D₂ (zArg T c₁ Δ n) * (2 / Δ 0 n * D₂ (zArg T c₁ Δ (n - 1)))) +
          ((2 * G₃ T c₁ c₂ Δ (n - 1) / ((T : ℝ) ^ 2 * Δ 1 n) +
            2 * c₁ n / (Real.pi * T * (1 - Real.cos (Δ 1 n / 2))) * D₂ (zArg T c₁ Δ (n - 1))) +
          G₄ T c₁ c₂ Δ (n - 1) / T * (2 / Δ 0 n * D₂ (zArg T c₁ Δ (n - 1))))) * 1 +
        2 / Δ 0 (n + 1) * D₂ (zArg T c₁ Δ n) * D₂ (zArg T c₁ Δ (n - 1)) := by
        have hG4 : 0 ≤ G₄ T c₁ c₂ Δ (n - 1) / T := (norm_nonneg _).trans hDWA
        gcongr
    _ = offTerm T c₁ c₂ Δ n := by
        unfold offTerm
        field_simp
        ring

/-- **CAS22 (95)–(100)**: one off-diagonal sum is bounded by `offBound`. -/
theorem Hyp15.norm_off_sum_le {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ T) {L R : Matrix ι ι ℂ} {ε : ℂ}
    (hLR : (L = 1 - proj W σP 0 ∧ R = proj W σP 0 ∧ ε = -1) ∨
      (L = proj W σP 0 ∧ R = 1 - proj W σP 0 ∧ ε = 1)) :
    ‖∑ n ∈ Ico 1 (m + 1), L * tterm W σP n * R * wave W σP (n - 1)‖ ≤
      offBound T c₁ c₂ Δ m := by
  obtain ⟨hL, hR, hε⟩ := H.LR_norms hLR
  rw [Finset.sum_Ico_succ_top h1]
  -- the sum up to `m − 1` by Lemma 14
  have hsum : ∑ n ∈ Ico 1 m, L * tterm W σP n * R * wave W σP (n - 1) =
      ∑ n ∈ Ico 1 (m - 1 + 1), L * star (adiabaticEvolution W σP n) * Xn W σP n *
        adiabaticEvolution W σP n * R * Yn W σP n := by
    rw [show m - 1 + 1 = m by omega]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold tterm Xn Yn
    noncomm_ring
  rw [hsum, sum_by_parts (adiabaticEvolution W σP) (WA W σP) W (Vop W σP) (Xn W σP) (Xtn W σP)
    (Yn W σP) L R ε (m - 1) (fun n _ => rfl)
    (fun n hn => Unitary.star_mul_self_of_mem (H.WA_unitary (by omega)))
    (fun n h1 hn => by
      show W n = star (Vop W σP n) * (Vop W σP n * W n)
      rw [← mul_assoc, Unitary.star_mul_self_of_mem (H.V_unitary (by omega)), one_mul])
    (fun n h1 hn => H.hLR (by omega) L R ε hLR)]
  rw [show m - 1 + 1 = m by omega]
  -- the bounds
  have hlast : ‖L * tterm W σP m * R * wave W σP (m - 1)‖ ≤ D₂ (zArg T c₁ Δ (m - 1)) := by
    calc _ ≤ ‖L‖ * ‖tterm W σP m‖ * ‖R‖ * ‖wave W σP (m - 1)‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))
      _ ≤ 1 * D₂ (zArg T c₁ Δ (m - 1)) * 1 * 1 := by
          have := H.norm_tterm_le h1 hm
          have := H.norm_wave_le (m := m - 1) (by omega)
          have := H.D₂_nonneg' (n := m - 1) (by omega)
          gcongr
      _ = _ := by ring
  have hfl : ‖fop (adiabaticEvolution W σP) (Xtn W σP) L R (m - 1) * Yn W σP m‖ ≤
      2 / Δ 0 m * D₂ (zArg T c₁ Δ (m - 1)) := by
    refine (norm_mul_le _ _).trans ?_
    have hf : ‖fop (adiabaticEvolution W σP) (Xtn W σP) L R (m - 1)‖ ≤ ‖Xtn W σP m‖ := by
      unfold fop
      rw [show m - 1 + 1 = m by omega]
      exact norm_sandwich_le hL hR (H.UA_unitary (by omega)) (H.UA_unitary hm)
    have := H.norm_Xtn_le h1 hm
    have := H.norm_wave_le (m := m - 1) (by omega)
    unfold Yn
    nlinarith [norm_nonneg (fop (adiabaticEvolution W σP) (Xtn W σP) L R (m - 1)),
      norm_nonneg (wave W σP (m - 1))]
  have hf0 : ‖fop (adiabaticEvolution W σP) (Xtn W σP) L R 0 * Yn W σP 1‖ ≤
      2 / Δ 0 1 * D₂ (zArg T c₁ Δ 0) := by
    refine (norm_mul_le _ _).trans ?_
    have hf : ‖fop (adiabaticEvolution W σP) (Xtn W σP) L R 0‖ ≤ ‖Xtn W σP 1‖ := by
      unfold fop
      exact norm_sandwich_le hL hR (H.UA_unitary (by omega)) (H.UA_unitary (by omega))
    have := H.norm_Xtn_le (n := 1) le_rfl (by omega)
    have := H.norm_wave_le (m := 0) (by omega)
    unfold Yn
    simp only [Nat.sub_self] at this ⊢
    nlinarith [norm_nonneg (fop (adiabaticEvolution W σP) (Xtn W σP) L R 0),
      norm_nonneg (wave W σP 0)]
  have hS : ‖∑ n ∈ Ico 1 m, (Cop (adiabaticEvolution W σP) (WA W σP) (Vop W σP) (Xtn W σP) L R n *
      Yn W σP n + fop (adiabaticEvolution W σP) (Xtn W σP) L R n * (Yn W σP (n + 1) - Yn W σP n))‖ ≤
      ∑ n ∈ Ico 1 m, offTerm T c₁ c₂ Δ n := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn' := Finset.mem_Ico.mp hn
    exact H.norm_S_term_le hn'.1 (by omega) hLR
  unfold offBound
  calc _ ≤ ‖-ε • (fop (adiabaticEvolution W σP) (Xtn W σP) L R (m - 1) * Yn W σP m -
          fop (adiabaticEvolution W σP) (Xtn W σP) L R 0 * Yn W σP 1 -
          ∑ n ∈ Ico 1 m, (Cop (adiabaticEvolution W σP) (WA W σP) (Vop W σP) (Xtn W σP) L R n *
            Yn W σP n + fop (adiabaticEvolution W σP) (Xtn W σP) L R n *
              (Yn W σP (n + 1) - Yn W σP n)))‖ +
        ‖L * tterm W σP m * R * wave W σP (m - 1)‖ := norm_add_le _ _
    _ ≤ (‖fop (adiabaticEvolution W σP) (Xtn W σP) L R (m - 1) * Yn W σP m‖ +
          ‖fop (adiabaticEvolution W σP) (Xtn W σP) L R 0 * Yn W σP 1‖ +
          ‖∑ n ∈ Ico 1 m, (Cop (adiabaticEvolution W σP) (WA W σP) (Vop W σP) (Xtn W σP) L R n *
            Yn W σP n + fop (adiabaticEvolution W σP) (Xtn W σP) L R n *
              (Yn W σP (n + 1) - Yn W σP n))‖) + D₂ (zArg T c₁ Δ (m - 1)) := by
        refine add_le_add ?_ hlast
        rw [norm_smul, norm_neg, hε, one_mul]
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (2 / Δ 0 m * D₂ (zArg T c₁ Δ (m - 1)) + 2 / Δ 0 1 * D₂ (zArg T c₁ Δ 0) +
          ∑ n ∈ Ico 1 m, offTerm T c₁ c₂ Δ n) + D₂ (zArg T c₁ Δ (m - 1)) := by
        gcongr
    _ = _ := by ring

end Hyp

end QCertBench.DISCADIAB
