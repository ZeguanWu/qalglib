import QCertBench.DISCADIAB.Window

/-!
# DISCADIAB: the walk under the hypotheses of Theorem 15 (Lemmas 6, 8–10, Proposition 4)

Under `Hyp15`: every `W n` is normal, every `P n` an orthogonal projection, and
* Lemma 6: `‖DP(n)‖ ≤ z(n) := 2c₁(n)/(TΔ₁(n)) < 1` and `‖D⁽²⁾P(n)‖ ≤ 𝒢_{T,1}(n)/T²`;
* Lemma 8: `‖V(n) − I‖ ≤ 𝒟₂(z(n))`, `V(n)` unitary, `V(n)P(n) = P(n+1)V(n)`;
* Lemma 9 (with `‖S‖ ≤ 1`, see `ITEM.md`, DISCADIAB-8): `‖DV(n)‖ ≤ 𝒢_{T,3}(n)/T²`;
* Lemma 10: `‖DW^A(n)‖ ≤ c₁(n)/T + ‖DV(n)‖`;
* Proposition 4: `U^A(m)` unitary and `U^A(m)P(0) = P(m)U^A(m)`.
-/

namespace QCertBench.DISCADIAB

open Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `V_T(n/T) = V_T((n+1)/T, n/T)`. -/
noncomputable def Vop (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  katoRot (proj W σP n) (proj W σP (n + 1))

/-- `W_T^A(n/T) = V_T(n/T) W_T(n/T)`. -/
noncomputable def WA (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  Vop W σP n * W n

theorem adiabaticEvolution_succ (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (m : ℕ) :
    adiabaticEvolution W σP (m + 1) = WA W σP m * adiabaticEvolution W σP m := rfl

theorem evolution_succ (W : ℕ → Matrix ι ι ℂ) (m : ℕ) :
    evolution W (m + 1) = W m * evolution W m := rfl

theorem isStarNormal_of_unitary {U : Matrix ι ι ℂ} (h : U ∈ _root_.unitary (Matrix ι ι ℂ)) :
    IsStarNormal U :=
  ⟨by rw [Commute, SemiconjBy, Unitary.star_mul_self_of_mem h, Unitary.mul_star_self_of_mem h]⟩

/-- `‖U M‖ = ‖M‖` and `‖M U‖ = ‖M‖` for unitary `U`. -/
theorem norm_unitary_mul {U : Matrix ι ι ℂ} (h : U ∈ _root_.unitary (Matrix ι ι ℂ)) (M : Matrix ι ι ℂ) :
    ‖U * M‖ = ‖M‖ := by
  refine le_antisymm ((norm_mul_le _ _).trans ?_) ?_
  · have := norm_unitary_le h; nlinarith [norm_nonneg M]
  · calc ‖M‖ = ‖star U * (U * M)‖ := by rw [← mul_assoc, Unitary.star_mul_self_of_mem h, one_mul]
      _ ≤ ‖star U‖ * ‖U * M‖ := norm_mul_le _ _
      _ ≤ 1 * ‖U * M‖ := by
          gcongr; exact norm_unitary_le (Unitary.star_mem h)
      _ = ‖U * M‖ := one_mul _

theorem norm_mul_unitary {U : Matrix ι ι ℂ} (h : U ∈ _root_.unitary (Matrix ι ι ℂ)) (M : Matrix ι ι ℂ) :
    ‖M * U‖ = ‖M‖ := by
  refine le_antisymm ((norm_mul_le _ _).trans ?_) ?_
  · have := norm_unitary_le h; nlinarith [norm_nonneg M]
  · calc ‖M‖ = ‖(M * U) * star U‖ := by rw [mul_assoc, Unitary.mul_star_self_of_mem h, mul_one]
      _ ≤ ‖M * U‖ * ‖star U‖ := norm_mul_le _ _
      _ ≤ ‖M * U‖ * 1 := by
          gcongr; exact norm_unitary_le (Unitary.star_mem h)
      _ = ‖M * U‖ := mul_one _

/-- `‖S‖ ≤ 1` for the overlap of two orthogonal projections (`SS† = I − D²`, `0 ≤ D² ≤ I`). -/
theorem norm_overlap_le {P P' : Matrix ι ι ℂ} (hP : IsStarProjection P)
    (hP' : IsStarProjection P') (h1 : ‖P' - P‖ ≤ 1) : ‖overlap P P'‖ ≤ 1 := by
  have hD := sub_isSelfAdjoint hP hP'
  have e : overlap P P' * star (overlap P P') =
      cfc (fun t : ℝ => 1 - t ^ 2) (P' - P) := by
    rw [overlap_mul_star hP hP', cfc_sub (hf := by fun_prop) (hg := by fun_prop),
      cfc_const_one ℝ (P' - P), cfc_pow_id (P' - P) 2 hD, sq]
  have hn : ‖overlap P P' * star (overlap P P')‖ ≤ 1 := by
    rw [e]
    refine norm_cfc_le zero_le_one fun t ht => ?_
    have := (spectrum_abs_le hD ht).trans h1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [abs_nonneg t, sq_abs t]
  rw [CStarRing.norm_self_mul_star] at hn
  nlinarith [norm_nonneg (overlap P P')]

section Hyp

variable {T : ℕ} {W : ℕ → Matrix ι ι ℂ} {σP : ℕ → Set ℂ} {c₁ c₂ : ℕ → ℝ} {Δ : ℕ → ℕ → ℝ}
  (H : Hyp15 T W σP c₁ c₂ Δ)
include H

theorem Hyp15.normal {n : ℕ} (hn : n ≤ T) : IsStarNormal (W n) :=
  isStarNormal_of_unitary (H.unitary n hn)

theorem Hyp15.isStarProj {n : ℕ} (hn : n ≤ T) : IsStarProjection (proj W σP n) :=
  haveI := H.normal hn
  specProj_isStarProjection _ _

theorem Hyp15.T_pos' : (0 : ℝ) < T := by exact_mod_cast H.T_pos

theorem Hyp15.c₁_nonneg {n : ℕ} (hn : n + 1 ≤ T) : 0 ≤ c₁ n := by
  have h := (norm_nonneg _).trans (H.diff₁ n hn)
  have hT := H.T_pos'
  exact (div_nonneg_iff.mp h).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hT)

theorem Hyp15.c₂_nonneg {n : ℕ} (hn : n + 2 ≤ T) : 0 ≤ c₂ n := by
  have h := (norm_nonneg _).trans (H.diff₂ n hn)
  have hT : (0 : ℝ) < (T : ℝ) ^ 2 := by have := H.T_pos'; positivity
  exact (div_nonneg_iff.mp h).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hT)

theorem Hyp15.Δ_pos {k n : ℕ} (hk : k ≤ 2) (hn : n + k ≤ T) : 0 < Δ k n :=
  (H.gap k hk n hn).1

theorem Hyp15.zArg_nonneg {n : ℕ} (hn : n + 1 ≤ T) : 0 ≤ zArg T c₁ Δ n := by
  unfold zArg
  have := H.c₁_nonneg hn
  have := H.Δ_pos (le_of_lt (by norm_num : 1 < 2)) hn
  have := H.T_pos'
  positivity

theorem Hyp15.zArg_lt_one {n : ℕ} (hn : n + 1 ≤ T) : zArg T c₁ Δ n < 1 := by
  unfold zArg
  have := H.Δ_pos (le_of_lt (by norm_num : 1 < 2)) hn
  have := H.T_pos'
  rw [div_lt_one (by positivity)]
  exact H.large n hn

/-- **CAS22 Lemma 6 (42)**: `‖DP(n)‖ ≤ 2c₁(n)/(TΔ₁(n))`. -/
theorem Hyp15.norm_DP_le {n : ℕ} (hn : n + 1 ≤ T) :
    ‖proj W σP (n + 1) - proj W σP n‖ ≤ zArg T c₁ Δ n := by
  obtain ⟨hΔ, θ₁, θ₂, hs⟩ := H.gap 1 (by norm_num) n hn
  have h0 := hs 0 (by norm_num)
  have h1 := hs 1 le_rfl
  simp only [add_zero] at h0
  haveI := H.normal (n := n) (by omega)
  haveI := H.normal hn
  have hδ : 0 < Δ 1 n / 2 := by positivity
  have := norm_specProj_sub_le hδ h0 h1
  refine this.trans ?_
  unfold zArg
  have hT := H.T_pos'
  rw [div_le_div_iff₀ hδ (by positivity)]
  have := H.diff₁ n hn
  rw [le_div_iff₀ hT] at this
  nlinarith [norm_nonneg (W (n + 1) - W n)]

theorem Hyp15.norm_DP_lt_one {n : ℕ} (hn : n + 1 ≤ T) :
    ‖proj W σP (n + 1) - proj W σP n‖ < 1 :=
  (H.norm_DP_le hn).trans_lt (H.zArg_lt_one hn)

/-- **CAS22 Lemma 6 (43)**: `‖D⁽²⁾P(n)‖ ≤ 𝒢_{T,1}(n)/T²`. -/
theorem Hyp15.norm_D2P_le {n : ℕ} (hn : n + 2 ≤ T) :
    ‖(proj W σP (n + 2) - proj W σP (n + 1)) - (proj W σP (n + 1) - proj W σP n)‖ ≤
      G₁ c₁ c₂ Δ n / (T : ℝ) ^ 2 := by
  obtain ⟨hΔ, θ₁, θ₂, hs⟩ := H.gap 2 le_rfl n hn
  have h0 := hs 0 (by norm_num)
  have h1 := hs 1 (by norm_num)
  have h2 := hs 2 le_rfl
  simp only [add_zero] at h0
  haveI := H.normal (n := n) (by omega)
  haveI := H.normal (n := n + 1) (by omega)
  haveI := H.normal hn
  have hδ : 0 < Δ 2 n / 2 := by positivity
  have hb := norm_specProj_second_le hδ h0 h1 h2
  unfold proj
  rw [show n + 1 + 1 = n + 2 by ring] at hb
  refine hb.trans ?_
  have hT := H.T_pos'
  have hπ := Real.pi_pos
  have hc : 0 < 1 - Real.cos (Δ 2 n / 2) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (h0.delta_le.trans (by linarith [Real.pi_pos])) hδ
    simp at this; linarith
  have d0 := H.diff₁ n (by omega)
  have d1 := H.diff₁ (n + 1) (by omega)
  have d2 := H.diff₂ n hn
  rw [show n + 1 + 1 = n + 2 by ring] at d1
  have c0 := H.c₁_nonneg (n := n) (by omega)
  have c1 := H.c₁_nonneg (n := n + 1) (by omega)
  set a := ‖W (n + 1) - W n‖
  set b := ‖W (n + 2) - W (n + 1)‖
  set e := ‖(W (n + 2) - W (n + 1)) - (W (n + 1) - W n)‖
  have ha : a ≤ c₁ n / T := d0
  have hb' : b ≤ c₁ (n + 1) / T := d1
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  unfold G₁
  -- the three pieces
  have p1 : e / (Δ 2 n / 2) ≤ 2 * c₂ n / Δ 2 n / (T : ℝ) ^ 2 :=
    calc e / (Δ 2 n / 2) = 2 * e / Δ 2 n := by field_simp
      _ ≤ 2 * (c₂ n / (T : ℝ) ^ 2) / Δ 2 n := by gcongr
      _ = 2 * c₂ n / Δ 2 n / (T : ℝ) ^ 2 := by ring
  have hab : a * a + b * a ≤ (c₁ n ^ 2 + c₁ n * c₁ (n + 1)) / (T : ℝ) ^ 2 := by
    have k1 : a * a ≤ (c₁ n / T) * (c₁ n / T) := mul_le_mul ha ha ha0 (by positivity)
    have k2 : b * a ≤ (c₁ (n + 1) / T) * (c₁ n / T) := mul_le_mul hb' ha ha0 (by positivity)
    calc a * a + b * a ≤ (c₁ n / T) * (c₁ n / T) + (c₁ (n + 1) / T) * (c₁ n / T) := by linarith
      _ = (c₁ n ^ 2 + c₁ n * c₁ (n + 1)) / (T : ℝ) ^ 2 := by field_simp
  have p2 : (a * a + b * a) / (Real.pi * (1 - Real.cos (Δ 2 n / 2))) ≤
      (c₁ n ^ 2 + c₁ n * c₁ (n + 1)) / (Real.pi * (1 - Real.cos (Δ 2 n / 2))) / (T : ℝ) ^ 2 :=
    calc (a * a + b * a) / (Real.pi * (1 - Real.cos (Δ 2 n / 2)))
        ≤ ((c₁ n ^ 2 + c₁ n * c₁ (n + 1)) / (T : ℝ) ^ 2) /
          (Real.pi * (1 - Real.cos (Δ 2 n / 2))) := by gcongr
      _ = _ := by ring
  calc e / (Δ 2 n / 2) + (a * a + b * a) / (Real.pi * (1 - Real.cos (Δ 2 n / 2)))
      ≤ 2 * c₂ n / Δ 2 n / (T : ℝ) ^ 2 +
        (c₁ n ^ 2 + c₁ n * c₁ (n + 1)) / (Real.pi * (1 - Real.cos (Δ 2 n / 2))) / (T : ℝ) ^ 2 :=
        add_le_add p1 p2
    _ = _ := by ring

/-! ### `V`, Lemma 8 -/

theorem Hyp15.V_unitary {n : ℕ} (hn : n + 1 ≤ T) : Vop W σP n ∈ _root_.unitary (Matrix ι ι ℂ) :=
  katoRot_mem_unitary (H.isStarProj (by omega)) (H.isStarProj hn) (H.norm_DP_lt_one hn)

theorem Hyp15.V_mul_proj {n : ℕ} (hn : n + 1 ≤ T) :
    Vop W σP n * proj W σP n = proj W σP (n + 1) * Vop W σP n :=
  katoRot_mul_proj (H.isStarProj (by omega)) (H.isStarProj hn) (H.norm_DP_lt_one hn)

/-- **CAS22 Lemma 8** with (D11): `‖V(n) − I‖ ≤ 𝒟₂(z(n))`. -/
theorem Hyp15.norm_V_sub_one_le {n : ℕ} (hn : n + 1 ≤ T) :
    ‖Vop W σP n - 1‖ ≤ D₂ (zArg T c₁ Δ n) :=
  norm_katoRot_sub_one_le (H.isStarProj (by omega)) (H.isStarProj hn) (H.norm_DP_le hn)
    (H.zArg_lt_one hn)

theorem Hyp15.WA_unitary {n : ℕ} (hn : n + 1 ≤ T) : WA W σP n ∈ _root_.unitary (Matrix ι ι ℂ) :=
  mul_mem (H.V_unitary hn) (H.unitary n (by omega))

theorem Hyp15.commute_W_proj {n : ℕ} (hn : n ≤ T) : Commute (W n) (proj W σP n) := by
  haveI := H.normal hn
  have := cfc_commute_cfc (fun x : ℂ => x) (σP n |>.indicator fun _ => (1 : ℂ)) (W n)
  rwa [cfc_id' ℂ (W n)] at this

/-- CAS22 (31): `P(n+1) W^A(n) = W^A(n) P(n)`. -/
theorem Hyp15.WA_mul_proj {n : ℕ} (hn : n + 1 ≤ T) :
    WA W σP n * proj W σP n = proj W σP (n + 1) * WA W σP n := by
  unfold WA
  rw [mul_assoc, (H.commute_W_proj (by omega)).eq, ← mul_assoc, H.V_mul_proj hn, mul_assoc]

/-- **CAS22 Proposition 4**, (30) and unitarity. -/
theorem Hyp15.prop4 {m : ℕ} (hm : m ≤ T) :
    adiabaticEvolution W σP m ∈ _root_.unitary (Matrix ι ι ℂ) ∧
      adiabaticEvolution W σP m * proj W σP 0 = proj W σP m * adiabaticEvolution W σP m := by
  induction m with
  | zero => exact ⟨one_mem _, by simp [adiabaticEvolution]⟩
  | succ m ih =>
    obtain ⟨hu, hc⟩ := ih (by omega)
    refine ⟨mul_mem (H.WA_unitary hm) hu, ?_⟩
    rw [adiabaticEvolution_succ, mul_assoc, hc, ← mul_assoc, H.WA_mul_proj hm, mul_assoc]

/-! ### Lemmas 9 and 10 -/

/-- **CAS22 Lemma 9** in the form used for (D14)–(D16), with the local estimate `‖S‖ ≤ 1`
(DISCADIAB-8): `‖DV(n)‖ ≤ 𝒢_{T,3}(n)/T²`. -/
theorem Hyp15.norm_DV_le {n : ℕ} (hn : n + 2 ≤ T) :
    ‖Vop W σP (n + 1) - Vop W σP n‖ ≤ G₃ T c₁ c₂ Δ n / (T : ℝ) ^ 2 := by
  have p0 := H.isStarProj (n := n) (by omega)
  have p1 := H.isStarProj (n := n + 1) (by omega)
  have p2 := H.isStarProj (n := n + 2) hn
  set P₀ := proj W σP n
  set P₁ := proj W σP (n + 1)
  set P₂ := proj W σP (n + 2)
  have hd0 := H.norm_DP_le (n := n) (by omega)
  have hd1 := H.norm_DP_le (n := n + 1) (by omega)
  rw [show n + 1 + 1 = n + 2 by ring] at hd1
  have z0 := H.zArg_lt_one (n := n) (by omega)
  have z1 := H.zArg_lt_one (n := n + 1) (by omega)
  have z0' := H.zArg_nonneg (n := n) (by omega)
  have z1' := H.zArg_nonneg (n := n + 1) (by omega)
  set r := max (zArg T c₁ Δ (n + 1)) (zArg T c₁ Δ n)
  have hr1 : r < 1 := max_lt z1 z0
  have hr0 : 0 ≤ r := le_max_of_le_right z0'
  -- `V = 𝓕 S` at both steps
  have e0 := katoRot_eq p0 p1 (hd0.trans_lt z0)
  have e1 := katoRot_eq p1 p2 (hd1.trans_lt z1)
  set F₀ := Fop ((P₁ - P₀) * (P₁ - P₀))
  set F₁ := Fop ((P₂ - P₁) * (P₂ - P₁))
  have hS1 : ‖overlap P₁ P₂‖ ≤ 1 := norm_overlap_le p1 p2 (hd1.trans z1.le)
  have hDF : ‖F₁ - F₀‖ ≤ ‖(P₂ - P₁) - (P₁ - P₀)‖ * D₃ r :=
    norm_Fop_sub_le (sub_isSelfAdjoint p0 p1) (sub_isSelfAdjoint p1 p2)
      (hd0.trans (le_max_right _ _)) (hd1.trans (le_max_left _ _)) hr1
  obtain ⟨-, hF0⟩ := norm_Fop_bounds p0 p1 hd0 z0
  have hD2 := H.norm_D2P_le hn
  -- `DV = DF·S(n+1) + F(n)·DS`, `DS = D²P(2P₁ − I) + 2(DP)²`
  have eDV : Vop W σP (n + 1) - Vop W σP n =
      (F₁ - F₀) * overlap P₁ P₂ +
        F₀ * (((P₂ - P₁) - (P₁ - P₀)) * (2 * P₁ - 1) + 2 * ((P₁ - P₀) * (P₁ - P₀))) := by
    unfold Vop
    rw [e0, e1, overlap_eq p0 p1, overlap_eq p1 p2]
    noncomm_ring
  rw [eDV]
  have hR := norm_two_mul_sub_one_le p1
  have hD2' : ‖(P₂ - P₁) - (P₁ - P₀)‖ ≤ G₁ c₁ c₂ Δ n / (T : ℝ) ^ 2 := hD2
  have hT := H.T_pos'
  have hG1 : 0 ≤ G₁ c₁ c₂ Δ n / (T : ℝ) ^ 2 := (norm_nonneg _).trans hD2'
  have hD30 : 0 ≤ D₃ r := by
    unfold D₃
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  calc ‖(F₁ - F₀) * overlap P₁ P₂ +
        F₀ * (((P₂ - P₁) - (P₁ - P₀)) * (2 * P₁ - 1) + 2 * ((P₁ - P₀) * (P₁ - P₀)))‖
      ≤ ‖F₁ - F₀‖ * ‖overlap P₁ P₂‖ +
          ‖F₀‖ * (‖(P₂ - P₁) - (P₁ - P₀)‖ * ‖2 * P₁ - 1‖ + 2 * (‖P₁ - P₀‖ * ‖P₁ - P₀‖)) := by
        refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
        calc ‖(2 : Matrix ι ι ℂ) * ((P₁ - P₀) * (P₁ - P₀))‖
            = ‖(2 : ℂ) • ((P₁ - P₀) * (P₁ - P₀))‖ := by rw [two_smul, two_mul]
          _ ≤ 2 * (‖P₁ - P₀‖ * ‖P₁ - P₀‖) := by
              rw [norm_smul, Complex.norm_ofNat]
              exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) zero_le_two
    _ ≤ (G₁ c₁ c₂ Δ n / (T : ℝ) ^ 2 * D₃ r) * 1 +
          D₁ (zArg T c₁ Δ n) * (G₁ c₁ c₂ Δ n / (T : ℝ) ^ 2 * 1 +
            2 * (zArg T c₁ Δ n * zArg T c₁ Δ n)) := by
        gcongr
        · exact hDF.trans (mul_le_mul_of_nonneg_right hD2' hD30)
        · exact (norm_nonneg _).trans hF0
    _ ≤ G₃ T c₁ c₂ Δ n / (T : ℝ) ^ 2 := by
        unfold G₃ G₂
        have hz : zArg T c₁ Δ n = 2 * c₁ n / (T * Δ 1 n) := rfl
        have hΔ := H.Δ_pos (k := 1) (by norm_num) (n := n) (by omega)
        have hD1 := D₁_nonneg (zArg T c₁ Δ n)
        rw [mul_one, mul_one]
        have e8 : 2 * (zArg T c₁ Δ n * zArg T c₁ Δ n) = 8 * c₁ n ^ 2 / Δ 1 n ^ 2 / (T : ℝ) ^ 2 := by
          rw [hz]; field_simp; ring
        rw [e8]
        have hG1' : 0 ≤ G₁ c₁ c₂ Δ n := by
          have h := mul_nonneg hG1 (le_of_lt (pow_pos hT 2))
          rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hT.ne')] at h
        have : G₁ c₁ c₂ Δ n / (T : ℝ) ^ 2 * D₃ r ≤
            G₁ c₁ c₂ Δ n * D₃ r * (1 + zArg T c₁ Δ n) / (T : ℝ) ^ 2 := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hG1' hD30, z0'])
            (by positivity)
        calc G₁ c₁ c₂ Δ n / (T : ℝ) ^ 2 * D₃ r +
              D₁ (zArg T c₁ Δ n) * (G₁ c₁ c₂ Δ n / (T : ℝ) ^ 2 + 8 * c₁ n ^ 2 / Δ 1 n ^ 2 / (T : ℝ) ^ 2)
            ≤ G₁ c₁ c₂ Δ n * D₃ r * (1 + zArg T c₁ Δ n) / (T : ℝ) ^ 2 +
              D₁ (zArg T c₁ Δ n) * (G₁ c₁ c₂ Δ n / (T : ℝ) ^ 2 + 8 * c₁ n ^ 2 / Δ 1 n ^ 2 / (T : ℝ) ^ 2) := by
              linarith
          _ = _ := by ring

/-- **CAS22 Lemma 10**: `‖DW^A(n)‖ ≤ c₁(n)/T + ‖DV(n)‖`. -/
theorem Hyp15.norm_DWA_le {n : ℕ} (hn : n + 2 ≤ T) :
    ‖WA W σP (n + 1) - WA W σP n‖ ≤ c₁ n / T + ‖Vop W σP (n + 1) - Vop W σP n‖ := by
  have e : WA W σP (n + 1) - WA W σP n =
      (Vop W σP (n + 1) - Vop W σP n) * W (n + 1) + Vop W σP n * (W (n + 1) - W n) := by
    unfold WA; noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul_unitary (H.unitary (n + 1) (by omega)),
    norm_unitary_mul (H.V_unitary (n := n) (by omega))]
  linarith [H.diff₁ n (by omega)]

end Hyp

end QCertBench.DISCADIAB
