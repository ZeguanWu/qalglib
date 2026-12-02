import QCertBench.DISCADIAB.WaveSum

/-!
# DISCADIAB: the off-diagonal terms (90), (91) (CAS22 (95)–(100), App. D2)

With `X(n) = V(n−1)† − I` (CAS22's `X = T(I − V†(s − 1/T))` up to the factor `−T`),
`X̃(n) = twiddle`, `Y(n) = Ω(n−1)`, Lemma 14 and Lemmas 6, 8–13 give
`‖∑_{n=1}^m L t(n) R Ω(n−1)‖ ≤ offBound m` for `(L, R) = (Q₀, P₀), (P₀, Q₀)`.
-/

namespace QCertBench.DISCADIAB

open Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `X(n) = V(n−1)† − I`. -/
noncomputable def Xn (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  star (Vop W σP (n - 1)) - 1

/-- `X̃(n)`, CAS22 (38). -/
noncomputable def Xtn (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  twiddle (σP n) (W n) (Xn W σP n)

/-- `Y(n) = Ω(n−1)`. -/
noncomputable def Yn (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  wave W σP (n - 1)

/-- One summand of the off-diagonal bound: half of the `n`-th summands of the first four sums
of (80). -/
noncomputable def offTerm (T : ℕ) (c₁ c₂ : ℕ → ℝ) (Δ : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * (1 / Δ 0 (n + 1) + 2 / Δ 0 n) * D₂ (zArg T c₁ Δ n) * D₂ (zArg T c₁ Δ (n - 1)) +
    2 * G₃ T c₁ c₂ Δ (n - 1) / ((T : ℝ) ^ 2 * Δ 1 n) +
    2 * c₁ n / (Real.pi * T * (1 - Real.cos (Δ 1 n / 2))) * D₂ (zArg T c₁ Δ (n - 1)) +
    2 * G₄ T c₁ c₂ Δ (n - 1) / (T * Δ 0 n) * D₂ (zArg T c₁ Δ (n - 1))

/-- CAS22 (100), the bound on one off-diagonal sum. -/
noncomputable def offBound (T : ℕ) (c₁ c₂ : ℕ → ℝ) (Δ : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  2 / Δ 0 1 * D₂ (zArg T c₁ Δ 0) + 2 / Δ 0 m * D₂ (zArg T c₁ Δ (m - 1)) +
    D₂ (zArg T c₁ Δ (m - 1)) + ∑ n ∈ Ico 1 m, offTerm T c₁ c₂ Δ n

/-- `‖L U† M U' R‖ ≤ ‖M‖` for contractions `L, R` and unitaries `U, U'`. -/
theorem norm_sandwich_le {L R U U' M : Matrix ι ι ℂ} (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1)
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (hU' : U' ∈ unitary (Matrix ι ι ℂ)) :
    ‖L * star U * M * U' * R‖ ≤ ‖M‖ := by
  have a := norm_unitary_le (Unitary.star_mem hU)
  have b := norm_unitary_le hU'
  calc ‖L * star U * M * U' * R‖ ≤ ‖L‖ * ‖star U‖ * ‖M‖ * ‖U'‖ * ‖R‖ := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _))
    _ ≤ 1 * 1 * ‖M‖ * 1 * 1 := by gcongr
    _ = ‖M‖ := by ring

section Hyp

variable {T : ℕ} {W : ℕ → Matrix ι ι ℂ} {σP : ℕ → Set ℂ} {c₁ c₂ : ℕ → ℝ} {Δ : ℕ → ℕ → ℝ}
  (H : Hyp15 T W σP c₁ c₂ Δ)
include H

theorem Hyp15.norm_Xn_le {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ T) :
    ‖Xn W σP n‖ ≤ D₂ (zArg T c₁ Δ (n - 1)) := by
  unfold Xn
  rw [show star (Vop W σP (n - 1)) - 1 = star (Vop W σP (n - 1) - 1) by simp, norm_star]
  exact H.norm_V_sub_one_le (by omega)

theorem Hyp15.D₂_nonneg' {n : ℕ} (hn : n + 1 ≤ T) : 0 ≤ D₂ (zArg T c₁ Δ n) :=
  D₂_nonneg (H.zArg_nonneg hn) (H.zArg_lt_one hn)

/-- CAS22 (97): `‖X̃(n)‖ ≤ 2𝒟₂(z(n−1))/Δ₀(n)`. -/
theorem Hyp15.norm_Xtn_le {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ T) :
    ‖Xtn W σP n‖ ≤ 2 / Δ 0 n * D₂ (zArg T c₁ Δ (n - 1)) := by
  obtain ⟨hΔ, θ₁, θ₂, hs⟩ := H.gap 0 (by norm_num) n (by omega)
  have h0 := hs 0 le_rfl
  simp only [add_zero] at h0
  haveI := H.normal hn
  have hδ : 0 < Δ 0 n / 2 := by positivity
  calc ‖Xtn W σP n‖ ≤ ‖Xn W σP n‖ / (Δ 0 n / 2) := norm_twiddle_le hδ h0 _
    _ = 2 / Δ 0 n * ‖Xn W σP n‖ := by field_simp
    _ ≤ 2 / Δ 0 n * D₂ (zArg T c₁ Δ (n - 1)) := by
        gcongr; exact H.norm_Xn_le h1 hn

theorem Hyp15.G₃_nonneg {n : ℕ} (hn : n + 2 ≤ T) : 0 ≤ G₃ T c₁ c₂ Δ n := by
  have h := (norm_nonneg _).trans (H.norm_DV_le hn)
  have hT : (0 : ℝ) < (T : ℝ) ^ 2 := by have := H.T_pos'; positivity
  exact (div_nonneg_iff.mp h).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hT)

/-- CAS22 (63) with (D16): `‖X̃(n+1) − X̃(n)‖ ≤ 2𝒢_{T,3}(n−1)/(T²Δ₁(n)) +
2c₁(n)𝒟₂(z(n−1))/(πT(1 − cos(Δ₁(n)/2)))`. -/
theorem Hyp15.norm_DXtn_le {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ T) :
    ‖Xtn W σP (n + 1) - Xtn W σP n‖ ≤
      2 * G₃ T c₁ c₂ Δ (n - 1) / ((T : ℝ) ^ 2 * Δ 1 n) +
        2 * c₁ n / (Real.pi * T * (1 - Real.cos (Δ 1 n / 2))) * D₂ (zArg T c₁ Δ (n - 1)) := by
  obtain ⟨hΔ, θ₁, θ₂, hs⟩ := H.gap 1 (by norm_num) n hn
  have h0 := hs 0 (by norm_num)
  have h1' := hs 1 le_rfl
  simp only [add_zero] at h0
  haveI := H.normal (n := n) (by omega)
  haveI := H.normal hn
  have hδ : 0 < Δ 1 n / 2 := by positivity
  have hb := norm_twiddle_sub_le hδ h0 h1' (Xn W σP n) (Xn W σP (n + 1))
  unfold Xtn
  refine hb.trans ?_
  have hT := H.T_pos'
  have hπ := Real.pi_pos
  have hc : 0 < 1 - Real.cos (Δ 1 n / 2) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (h0.delta_le.trans (by linarith [Real.pi_pos])) hδ
    simp at this; linarith
  -- `‖X(n+1) − X(n)‖ = ‖V(n) − V(n−1)‖ ≤ 𝒢_{T,3}(n−1)/T²`
  have hDX : ‖Xn W σP (n + 1) - Xn W σP n‖ ≤ G₃ T c₁ c₂ Δ (n - 1) / (T : ℝ) ^ 2 := by
    unfold Xn
    rw [show star (Vop W σP (n + 1 - 1)) - 1 - (star (Vop W σP (n - 1)) - 1) =
      star (Vop W σP (n - 1 + 1) - Vop W σP (n - 1)) by
        rw [show n + 1 - 1 = n - 1 + 1 by omega]; simp, norm_star]
    exact H.norm_DV_le (n := n - 1) (by omega)
  have hX := H.norm_Xn_le h1 (by omega)
  have hW := H.diff₁ n hn
  have hD2 := H.D₂_nonneg' (n := n - 1) (by omega)
  have hc1 := H.c₁_nonneg hn
  have hc1T : 0 ≤ c₁ n / T := div_nonneg hc1 hT.le
  calc ‖Xn W σP (n + 1) - Xn W σP n‖ / (Δ 1 n / 2) +
        2 * ‖W (n + 1) - W n‖ * ‖Xn W σP n‖ / (Real.pi * (1 - Real.cos (Δ 1 n / 2)))
      ≤ (G₃ T c₁ c₂ Δ (n - 1) / (T : ℝ) ^ 2) / (Δ 1 n / 2) +
        2 * (c₁ n / T) * D₂ (zArg T c₁ Δ (n - 1)) /
          (Real.pi * (1 - Real.cos (Δ 1 n / 2))) := by
        gcongr
    _ = _ := by field_simp

/-- CAS22 Lemma 10 with (D16): `‖DW^A(n−1)‖ ≤ 𝒢_{T,4}(n−1)/T`. -/
theorem Hyp15.norm_DWA_le' {n : ℕ} (h1 : 1 ≤ n) (hn : n + 1 ≤ T) :
    ‖WA W σP n - WA W σP (n - 1)‖ ≤ G₄ T c₁ c₂ Δ (n - 1) / T := by
  have h := H.norm_DWA_le (n := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at h
  have h2 := H.norm_DV_le (n := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at h2
  have hT := H.T_pos'
  unfold G₄
  calc _ ≤ c₁ (n - 1) / T + G₃ T c₁ c₂ Δ (n - 1) / (T : ℝ) ^ 2 := by linarith
    _ = (G₃ T c₁ c₂ Δ (n - 1) / T + c₁ (n - 1)) / T := by field_simp; ring

/-- The commutator relation (C1)–(C3) in the form of `sum_by_parts`. -/
theorem Hyp15.hLR {n : ℕ} (hn : n + 1 ≤ T) (L R : Matrix ι ι ℂ) (ε : ℂ)
    (hLR : (L = 1 - proj W σP 0 ∧ R = proj W σP 0 ∧ ε = -1) ∨
      (L = proj W σP 0 ∧ R = 1 - proj W σP 0 ∧ ε = 1)) :
    L * star (adiabaticEvolution W σP n) * Xn W σP n * adiabaticEvolution W σP n * R =
      ε • (L * star (adiabaticEvolution W σP n) *
        (W n * Xtn W σP n - Xtn W σP n * W n) * adiabaticEvolution W σP n * R) := by
  haveI := H.normal (n := n) (by omega)
  have hc := twiddle_comm (σP n) (W n) (Xn W σP n)
  unfold Xtn
  rw [hc]
  have pn := H.isStarProj (n := n) (by omega)
  have hP := pn.isIdempotentElem.eq
  set P := proj W σP n
  have hP' : specProj (σP n) (W n) = P := rfl
  rw [hP']
  set A := adiabaticEvolution W σP n
  set X := Xn W σP n
  rcases hLR with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [show (1 - proj W σP 0) * star A * X * A * proj W σP 0 =
        ((1 - proj W σP 0) * star A) * X * (A * proj W σP 0) by noncomm_ring,
      show (1 - proj W σP 0) * star A * (P * X - X * P) * A * proj W σP 0 =
        ((1 - proj W σP 0) * star A) * (P * X - X * P) * (A * proj W σP 0) by noncomm_ring,
      H.q0_star_UA (by omega), H.UA_proj0 (by omega)]
    rw [neg_smul, one_smul]
    have : (1 - P) * (P * X - X * P) * P = -((1 - P) * X * P) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, hP, idem_word hP]
      noncomm_ring
    rw [show star A * (1 - P) * (P * X - X * P) * (P * A) =
      star A * ((1 - P) * (P * X - X * P) * P) * A by noncomm_ring, this]
    noncomm_ring
  · rw [show proj W σP 0 * star A * X * A * (1 - proj W σP 0) =
        (proj W σP 0 * star A) * X * (A * (1 - proj W σP 0)) by noncomm_ring,
      show proj W σP 0 * star A * (P * X - X * P) * A * (1 - proj W σP 0) =
        (proj W σP 0 * star A) * (P * X - X * P) * (A * (1 - proj W σP 0)) by noncomm_ring,
      H.proj0_star_UA (by omega), H.UA_q0 (by omega)]
    rw [one_smul]
    have : P * (P * X - X * P) * (1 - P) = P * X * (1 - P) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, hP, idem_word hP]
      noncomm_ring
    rw [show star A * P * (P * X - X * P) * ((1 - P) * A) =
      star A * (P * (P * X - X * P) * (1 - P)) * A by noncomm_ring, this]
    noncomm_ring

end Hyp

end QCertBench.DISCADIAB
