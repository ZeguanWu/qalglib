import QCertBench.VTQLSA.Bounds

/-!
# VTQLSA: the four cost lines

* `corW_uses_le`, `cost12`: (12), from MATPOWER's Lemma 9 use count (`C = 8 C₉`).
* `gpeAlg_uses_le`, `costGPE`: GPE's line, from GAPPEDPE's exact count and MATPOWER's Theorem 7 use count
  (`C = 7 · 2^{12} C₇`).
* `stage_uses_le`, `costStages`: `A_k` and `t_k`.
* `cost14`: both forms of (14).
-/

namespace QCertBench.VTQLSA

noncomputable section

theorem corW_uses_le (a s : ℕ) {α αmax lam ε : ℝ} (hα : 0 < α) (hl : 0 < lam) (hl2 : lam ≤ 1 / 2)
    (hε : 0 < ε) (hε1 : ε < 1) :
    ((corW a s α αmax lam ε).2.uses : ℝ) ≤ 8 * C9 * α * lam⁻¹ * Real.log (1 / (lam * ε)) ^ 2 := by
  have hC := C9_pos
  have hκ : 2 ≤ lam⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hl]
    linarith
  rw [uses_corW]
  have h := invPair_uses a s hκ hα hε hε1
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at h
  have hli : 0 < lam⁻¹ := inv_pos.2 hl
  have hge : 1 ≤ lam⁻¹ ^ 2 / ε := by
    rw [le_div_iff₀ hε, one_mul]
    nlinarith
  have hle : lam⁻¹ ^ 2 / ε ≤ (1 / (lam * ε)) ^ 2 := by
    have he2 : ε ^ 2 ≤ ε := by nlinarith
    rw [show (1 / (lam * ε)) ^ 2 = lam⁻¹ ^ 2 / ε ^ 2 by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) he2
  have hlog : Real.log (lam⁻¹ ^ 2 / ε) ≤ 2 * Real.log (1 / (lam * ε)) := by
    calc Real.log (lam⁻¹ ^ 2 / ε) ≤ Real.log ((1 / (lam * ε)) ^ 2) :=
          Real.log_le_log (by linarith) hle
      _ = 2 * Real.log (1 / (lam * ε)) := by rw [Real.log_pow]; push_cast; ring
  have hlog0 : 0 ≤ Real.log (lam⁻¹ ^ 2 / ε) := Real.log_nonneg hge
  have hsq : Real.log (lam⁻¹ ^ 2 / ε) ^ 2 ≤ 4 * Real.log (1 / (lam * ε)) ^ 2 := by nlinarith
  calc ((invPair a s lam⁻¹ α ε).2.uses : ℝ)
      ≤ C9 * α * lam⁻¹ * 2 * Real.log (lam⁻¹ ^ 2 / ε) ^ 2 := h
    _ ≤ C9 * α * lam⁻¹ * 2 * (4 * Real.log (1 / (lam * ε)) ^ 2) := by gcongr
    _ = 8 * C9 * α * lam⁻¹ * Real.log (1 / (lam * ε)) ^ 2 := by ring

theorem cost12 : Cost12 :=
  ⟨8 * C9, by have := C9_pos; positivity, fun a s _ _ _ _ hα hl hl2 hε hε1 =>
    corW_uses_le a s hα hl hl2 hε hε1⟩

/-- `log(2^k/ε′) = k log 2 + log(1/ε′)`, at least `log(1/ε′)`. -/
theorem log_two_pow_div {e : ℝ} (he : 0 < e) (k : ℕ) :
    Real.log (2 ^ k / e) = k * Real.log 2 + Real.log (1 / e) := by
  rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity), Real.log_pow]

theorem gpeAlg_uses_le (a s : ℕ) {κ α ε : ℝ} (hκ : 2 ≤ κ) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε < 1)
    (j : Fin (numStages κ)) :
    ((gpeAlg a s κ α ε (j.val + 1)).uses : ℝ) ≤
      7 * 2 ^ 12 * C7 * 2 ^ (j.val + 1) * Real.log (1 / epsPrime κ ε) *
        (α + Real.log (2 ^ (j.val + 1) / epsPrime κ ε)) := by
  have hC := C7_pos
  obtain ⟨he0, he1, hη0, hη1, -⟩ := stage_params hκ hε hε1 j
  obtain ⟨-, he16⟩ := epsPrime_le hκ hε hε1
  set e := epsPrime κ ε with he
  set k := j.val + 1 with hk
  set Q := gpeCalls (prec k) e with hQ
  have hL := two_le_logInv hκ hε hε1
  rw [← he] at hL
  set L := Real.log (1 / e) with hLdef
  have hM : Real.log (2 ^ k / e) = k * Real.log 2 + L := log_two_pow_div he0 k
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hLM : L ≤ Real.log (2 ^ k / e) := by rw [hM]; nlinarith
  set M := Real.log (2 ^ k / e) with hMdef
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast gpeCalls_pos _ _
  have hQle : (Q : ℝ) ≤ 2 ^ 12 * 2 ^ k * L := gpeCalls_le he0 (by linarith) k
  -- `log Q ≤ 12 log 2 + M`, since `L ≤ 1/e`
  have hLe : L ≤ 1 / e := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / e by positivity)
    linarith
  have hQe : (Q : ℝ) ≤ 2 ^ 12 * (2 ^ k / e) := by
    calc (Q : ℝ) ≤ 2 ^ 12 * 2 ^ k * L := hQle
      _ ≤ 2 ^ 12 * 2 ^ k * (1 / e) := by gcongr
      _ = 2 ^ 12 * (2 ^ k / e) := by ring
  have hlogQ : Real.log Q ≤ 12 * Real.log 2 + M := by
    calc Real.log Q ≤ Real.log (2 ^ 12 * (2 ^ k / e)) := Real.log_le_log (by linarith) hQe
      _ = 12 * Real.log 2 + M := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast
          ring
  -- `log(1/η) = log Q + L`
  have hη : Real.log (1 / simPrec κ ε k) = Real.log Q + L := by
    unfold simPrec
    rw [← he, ← hQ, one_div_div, Real.log_div (by positivity) he0.ne', hLdef, one_div, Real.log_inv]
    ring
  have hsim := simAlg_uses a s hα hη0 hη1
  rw [hη] at hsim
  have hfac : α + (Real.log Q + L) + 1 ≤ 7 * (α + M) := by nlinarith
  rw [uses_gpeAlg, Nat.cast_mul]
  have hsim0 : (0 : ℝ) ≤ (simAlg a s α (simPrec κ ε k)).uses := Nat.cast_nonneg _
  calc ((simAlg a s α (simPrec κ ε k)).uses : ℝ) * (Q : ℝ)
      ≤ (C7 * (7 * (α + M))) * (2 ^ 12 * 2 ^ k * L) := by
        apply mul_le_mul _ hQle (by linarith) (mul_nonneg hC.le (by linarith))
        calc ((simAlg a s α (simPrec κ ε k)).uses : ℝ) ≤ C7 * (α + (Real.log Q + L) + 1) := hsim
          _ ≤ C7 * (7 * (α + M)) := by gcongr
    _ = 7 * 2 ^ 12 * C7 * 2 ^ k * L * (α + M) := by ring

theorem costGPE : CostGPE :=
  ⟨7 * 2 ^ 12 * C7, by have := C7_pos; positivity, fun a s _ _ _ hκ hα hε hε1 j =>
    gpeAlg_uses_le a s hκ hα hε hε1 j⟩

/-- `A_k`: at most `K (α + 1) 2^k log²(2^k/ε′)` uses, `K = 7 · 2^{12} C₇ + 8 C₉`. -/
theorem stage_uses_le (a s : ℕ) {κ α ε : ℝ} (hκ : 2 ≤ κ) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε < 1)
    (j : Fin (numStages κ)) :
    ((stageAlg a s κ α ε j).uses : ℝ) ≤
      (7 * 2 ^ 12 * C7 + 8 * C9) * (α + 1) * 2 ^ (j.val + 1) *
        Real.log (2 ^ (j.val + 1) / epsPrime κ ε) ^ 2 := by
  have hC7 := C7_pos
  have hC9 := C9_pos
  obtain ⟨he0, he1, -, -, hp2⟩ := stage_params hκ hε hε1 j
  have hL := two_le_logInv hκ hε hε1
  have hM : Real.log (2 ^ (j.val + 1) / epsPrime κ ε) =
      (j.val + 1 : ℕ) * Real.log 2 + Real.log (1 / epsPrime κ ε) := log_two_pow_div he0 _
  have hl2 := Real.log_two_gt_d9
  have hLM : Real.log (1 / epsPrime κ ε) ≤ Real.log (2 ^ (j.val + 1) / epsPrime κ ε) := by
    rw [hM]
    have : (0 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  set L := Real.log (1 / epsPrime κ ε)
  set M := Real.log (2 ^ (j.val + 1) / epsPrime κ ε)
  have hg := gpeAlg_uses_le a s hκ hα hε hε1 j
  have hp : 0 < prec (j.val + 1) := by unfold prec; positivity
  have hp12 : prec (j.val + 1) ≤ 1 / 2 := by
    rw [← inv_inv (prec (j.val + 1)), ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp2
  have hw := corW_uses_le a s (αmax := alphaMax κ) hα hp hp12 he0 he1
  have hpinv : (prec (j.val + 1))⁻¹ = 2 ^ (j.val + 1) := by unfold prec; rw [one_div, inv_inv]
  have hpe : 1 / (prec (j.val + 1) * epsPrime κ ε) = 2 ^ (j.val + 1) / epsPrime κ ε := by
    unfold prec; field_simp
  rw [hpinv, hpe] at hw
  rw [uses_stageAlg, Nat.cast_add]
  have h2k : (0 : ℝ) < 2 ^ (j.val + 1) := by positivity
  have hg' : (7 * 2 ^ 12 * C7 * 2 ^ (j.val + 1) * L * (α + M) : ℝ) ≤
      7 * 2 ^ 12 * C7 * (α + 1) * 2 ^ (j.val + 1) * M ^ 2 := by
    have h1 : L * (α + M) ≤ (α + 1) * M ^ 2 := by
      have hM1 : 1 ≤ M := by linarith
      have e1 : L * α ≤ M * α := mul_le_mul_of_nonneg_right hLM hα.le
      have e2 : L * M ≤ M ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hLM (by linarith)
      have e3 : M * α ≤ M ^ 2 * α := mul_le_mul_of_nonneg_right (by nlinarith) hα.le
      calc L * (α + M) = L * α + L * M := by ring
        _ ≤ M ^ 2 * α + M ^ 2 := by linarith
        _ = (α + 1) * M ^ 2 := by ring
    have h2 : (0 : ℝ) ≤ 7 * 2 ^ 12 * C7 * 2 ^ (j.val + 1) := by positivity
    nlinarith
  have hw' : (8 * C9 * α * 2 ^ (j.val + 1) * M ^ 2 : ℝ) ≤ 8 * C9 * (α + 1) * 2 ^ (j.val + 1) * M ^ 2 := by
    have : (0 : ℝ) ≤ 8 * C9 * 2 ^ (j.val + 1) * M ^ 2 := by positivity
    nlinarith
  show ((gpeAlg a s κ α ε (j.val + 1)).uses : ℝ) + ((corW a s α (alphaMax κ) (prec (j.val + 1))
    (epsPrime κ ε)).2.uses : ℝ) ≤ _
  nlinarith

/-- The `log(2^k/ε′)` of every stage is at most `2 log(κ/ε′)`. -/
theorem log_stage_le {κ ε : ℝ} (hκ : 2 ≤ κ) (hε : 0 < ε) (hε1 : ε < 1) (j : Fin (numStages κ)) :
    0 ≤ Real.log (2 ^ (j.val + 1) / epsPrime κ ε) ∧
      Real.log (2 ^ (j.val + 1) / epsPrime κ ε) ≤ 2 * Real.log (κ / epsPrime κ ε) := by
  obtain ⟨he0, he16⟩ := epsPrime_le hκ hε hε1
  obtain ⟨-, h2m⟩ := numStages_bounds hκ
  have hj : (2 : ℝ) ^ (j.val + 1) ≤ 2 ^ numStages κ := pow_le_pow_right₀ (by norm_num) j.isLt
  have h1 : 1 ≤ (2 : ℝ) ^ (j.val + 1) / epsPrime κ ε := by
    rw [le_div_iff₀ he0, one_mul]
    have : (1 : ℝ) ≤ 2 ^ (j.val + 1) := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨Real.log_nonneg h1, ?_⟩
  have h2 : (2 : ℝ) ^ (j.val + 1) / epsPrime κ ε ≤ (κ / epsPrime κ ε) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ he0 (by positivity)]
    have h4 : 4 * epsPrime κ ε ≤ κ := by linarith
    have hκ0 : 0 ≤ κ := by linarith
    calc (2 : ℝ) ^ (j.val + 1) * epsPrime κ ε ^ 2 ≤ (4 * κ) * epsPrime κ ε ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = κ * (4 * epsPrime κ ε) * epsPrime κ ε := by ring
      _ ≤ κ * κ * epsPrime κ ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hκ0) he0.le
      _ = κ ^ 2 * epsPrime κ ε := by ring
  calc Real.log (2 ^ (j.val + 1) / epsPrime κ ε) ≤ Real.log ((κ / epsPrime κ ε) ^ 2) :=
        Real.log_le_log (by linarith) h2
    _ = 2 * Real.log (κ / epsPrime κ ε) := by rw [Real.log_pow]; push_cast; ring

/-- `t_n ≤ 4K (α + 1) log²(κ/ε′) 2^{n+1}` for every `n`. -/
theorem cumUses_le (a s : ℕ) {κ α ε : ℝ} (hκ : 2 ≤ κ) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    (cumUses a s κ α ε n : ℝ) ≤
      4 * (7 * 2 ^ 12 * C7 + 8 * C9) * (α + 1) * Real.log (κ / epsPrime κ ε) ^ 2 * 2 ^ (n + 1) := by
  have hC7 := C7_pos
  have hC9 := C9_pos
  set K := 7 * 2 ^ 12 * C7 + 8 * C9 with hK
  have hK0 : 0 < K := by positivity
  set N := Real.log (κ / epsPrime κ ε)
  have hterm : ∀ j : Fin (numStages κ),
      ((stageAlg a s κ α ε j).uses : ℝ) ≤ 4 * K * (α + 1) * N ^ 2 * 2 ^ (j.val + 1) := by
    intro j
    have h := stage_uses_le a s hκ hα hε hε1 j
    obtain ⟨h0, h2⟩ := log_stage_le hκ hε hε1 j
    have hsq : Real.log (2 ^ (j.val + 1) / epsPrime κ ε) ^ 2 ≤ 4 * N ^ 2 := by nlinarith
    have : (0 : ℝ) ≤ K * (α + 1) * 2 ^ (j.val + 1) := by positivity
    nlinarith
  unfold cumUses
  push_cast
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin (numStages κ) => j.val < n), ((stageAlg a s κ α ε j).uses : ℝ)
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (numStages κ) => j.val < n),
          4 * K * (α + 1) * N ^ 2 * (2 : ℝ) ^ (j.val + 1) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = 4 * K * (α + 1) * N ^ 2 *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (numStages κ) => j.val < n), (2 : ℝ) ^ (j.val + 1) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * K * (α + 1) * N ^ 2 * 2 ^ (n + 1) := by
        gcongr
        exact sum_two_pow_le _ n

theorem costStages : CostStages := by
  have hC7 := C7_pos
  have hC9 := C9_pos
  refine ⟨8 * (7 * 2 ^ 12 * C7 + 8 * C9), by positivity, ?_⟩
  intro a s κ α ε hκ hα hε hε1 j
  have hK0 : 0 < 7 * 2 ^ 12 * C7 + 8 * C9 := by positivity
  refine ⟨?_, ?_⟩
  · have h := stage_uses_le a s hκ hα hε hε1 j
    have : (0 : ℝ) ≤ (7 * 2 ^ 12 * C7 + 8 * C9) * (α + 1) * 2 ^ (j.val + 1) *
        Real.log (2 ^ (j.val + 1) / epsPrime κ ε) ^ 2 := by positivity
    nlinarith
  · have h := cumUses_le a s hκ hα hε hε1 (j.val + 1)
    have he : 4 * (7 * 2 ^ 12 * C7 + 8 * C9) * (α + 1) * Real.log (κ / epsPrime κ ε) ^ 2 *
        (2 : ℝ) ^ (j.val + 1 + 1) =
        8 * (7 * 2 ^ 12 * C7 + 8 * C9) * (α + 1) * 2 ^ (j.val + 1) * Real.log (κ / epsPrime κ ε) ^ 2 := by
      ring
    linarith

theorem cost14 : Cost14 := by
  have hC7 := C7_pos
  have hC9 := C9_pos
  refine ⟨484 * 32 * (7 * 2 ^ 12 * C7 + 8 * C9), by positivity, ?_⟩
  intro a s κ α ε hκ hα hε hε1
  set K := 7 * 2 ^ 12 * C7 + 8 * C9
  have hK0 : 0 < K := by positivity
  have h := cumUses_le a s hκ hα hε hε1 (numStages κ)
  obtain ⟨-, h2m⟩ := numStages_bounds hκ
  have h2m' : (2 : ℝ) ^ (numStages κ + 1) ≤ 8 * κ := by rw [pow_succ]; linarith
  obtain ⟨hq, hN⟩ := log_ratio_le hκ hε hε1
  obtain ⟨he0, he16⟩ := epsPrime_le hκ hε hε1
  have hN0 : 0 ≤ Real.log (κ / epsPrime κ ε) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ he0, one_mul]
    linarith
  set N := Real.log (κ / epsPrime κ ε)
  set Y := Real.log (κ * Real.log κ / ε)
  have hA : (0 : ℝ) ≤ 4 * K * (α + 1) * N ^ 2 := by positivity
  have h1 : (cumUses a s κ α ε (numStages κ) : ℝ) ≤ 32 * K * (α + 1) * κ * N ^ 2 := by
    calc (cumUses a s κ α ε (numStages κ) : ℝ) ≤ 4 * K * (α + 1) * N ^ 2 * 2 ^ (numStages κ + 1) := h
      _ ≤ 4 * K * (α + 1) * N ^ 2 * (8 * κ) := by gcongr
      _ = 32 * K * (α + 1) * κ * N ^ 2 := by ring
  have hNY : N ^ 2 ≤ 484 * Y ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · have : (0 : ℝ) ≤ K * (α + 1) * κ * N ^ 2 := by
      have : (0 : ℝ) < κ := by linarith
      positivity
    nlinarith
  · have hk0 : (0 : ℝ) < κ := by linarith
    have : (0 : ℝ) ≤ 32 * K * (α + 1) * κ := by positivity
    calc (cumUses a s κ α ε (numStages κ) : ℝ) ≤ 32 * K * (α + 1) * κ * N ^ 2 := h1
      _ ≤ 32 * K * (α + 1) * κ * (484 * Y ^ 2) := by gcongr
      _ = 484 * 32 * K * (α + 1) * κ * Y ^ 2 := by ring

end

end QCertBench.VTQLSA
