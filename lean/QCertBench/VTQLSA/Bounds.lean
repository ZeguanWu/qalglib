import QCertBench.VTQLSA.Uses

/-!
# VTQLSA: bounds on the parameters

For `κ ≥ 2` and `ε ∈ (0, 1)`:
* `numStages_bounds`: `m ≥ 2` and `2^m ≤ 4κ`; `numStages_le_log`: `m ≤ 5 log κ`;
* `epsPrime_le`: `0 < ε′ ≤ 1/16`, hence `two_le_logInv`: `2 ≤ log(1/ε′)`;
* `stage_params`: the precisions the stages pass to MATPOWER's algorithms are in range;
* `gpeCalls_le`: GPE at precision `2^{-k}` and accuracy `ε′ ≤ 1/2` makes at most `2^{12} 2^k log(1/ε′)` calls;
* `sum_two_pow_le`: `∑_{i < n} 2^{i+1} ≤ 2^{n+1}` over the stages;
* `log_ratio_le`: `log(κ/ε′) ≤ 22 log(κ log κ/ε)`.
-/

namespace QCertBench.VTQLSA

noncomputable section

theorem numStages_bounds {κ : ℝ} (hκ : 2 ≤ κ) :
    2 ≤ numStages κ ∧ (2 : ℝ) ^ numStages κ ≤ 4 * κ := by
  have hlog : 0 < Real.logb 2 κ := Real.logb_pos (by norm_num) (by linarith)
  refine ⟨?_, ?_⟩
  · have := Nat.ceil_pos.2 hlog
    unfold numStages
    omega
  · have hc : (⌈Real.logb 2 κ⌉₊ : ℝ) < Real.logb 2 κ + 1 := Nat.ceil_lt_add_one hlog.le
    have h1 : (2 : ℝ) ^ (⌈Real.logb 2 κ⌉₊ : ℕ) ≤ 2 * κ := by
      rw [← Real.rpow_natCast]
      calc (2 : ℝ) ^ ((⌈Real.logb 2 κ⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 κ + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hc.le
        _ = 2 * κ := by
            rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
              Real.rpow_one, mul_comm]
    unfold numStages
    rw [pow_succ]
    linarith

theorem numStages_le_log {κ : ℝ} (hκ : 2 ≤ κ) : (numStages κ : ℝ) ≤ 5 * Real.log κ := by
  have hl2 := Real.log_two_gt_d9
  have hlk : Real.log 2 ≤ Real.log κ := Real.log_le_log (by norm_num) hκ
  have hlog : 1 ≤ Real.logb 2 κ := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact hκ
  have hc : (⌈Real.logb 2 κ⌉₊ : ℝ) < Real.logb 2 κ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb : Real.logb 2 κ = Real.log κ / Real.log 2 := rfl
  have hb' : Real.logb 2 κ ≤ Real.log κ / 0.69 := by
    rw [hb]
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hm : (numStages κ : ℝ) < Real.logb 2 κ + 2 := by
    unfold numStages
    push_cast
    linarith
  have : Real.log κ / 0.69 ≤ 1.45 * Real.log κ := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  nlinarith

theorem alphaMax_eq (κ : ℝ) : alphaMax κ = 2 * 2 ^ numStages κ := by
  unfold alphaMax
  rw [pow_succ, mul_comm]

theorem epsPrime_le {κ ε : ℝ} (hκ : 2 ≤ κ) (hε : 0 < ε) (hε1 : ε < 1) :
    0 < epsPrime κ ε ∧ epsPrime κ ε ≤ 1 / 16 := by
  obtain ⟨hm, -⟩ := numStages_bounds hκ
  have hm' : (2 : ℝ) ≤ numStages κ := by exact_mod_cast hm
  have ha : (8 : ℝ) ≤ alphaMax κ := by
    rw [alphaMax_eq]
    have : (4 : ℝ) ≤ 2 ^ numStages κ := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ numStages κ := pow_le_pow_right₀ (by norm_num) hm
    linarith
  have h16 : (16 : ℝ) ≤ numStages κ * alphaMax κ := by nlinarith
  refine ⟨div_pos hε (by linarith), ?_⟩
  unfold epsPrime
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem two_le_logInv {κ ε : ℝ} (hκ : 2 ≤ κ) (hε : 0 < ε) (hε1 : ε < 1) :
    2 ≤ Real.log (1 / epsPrime κ ε) := by
  obtain ⟨h0, h1⟩ := epsPrime_le hκ hε hε1
  have h16 : (16 : ℝ) ≤ 1 / epsPrime κ ε := by
    rw [le_div_iff₀ h0]
    linarith
  have hl : Real.log 16 ≤ Real.log (1 / epsPrime κ ε) := Real.log_le_log (by norm_num) h16
  have h4 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_gt_d9
  linarith

theorem gpeCalls_pos (φ ε : ℝ) : 1 ≤ gpeCalls φ ε := by
  unfold gpeCalls
  have h1 : 1 ≤ GAPPEDPE.reps ε := by unfold GAPPEDPE.reps; omega
  have h2 : 2 ≤ 2 ^ GAPPEDPE.estBits φ := by
    rw [GAPPEDPE.estBits_eq]
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (GAPPEDPE.precBits φ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 1 ≤ 2 ^ GAPPEDPE.estBits φ - 1 := by omega
  calc 1 = 1 * 1 := rfl
    _ ≤ _ := Nat.mul_le_mul h1 h3

theorem stage_params {κ ε : ℝ} (hκ : 2 ≤ κ) (hε : 0 < ε) (hε1 : ε < 1) (j : Fin (numStages κ)) :
    0 < epsPrime κ ε ∧ epsPrime κ ε < 1 ∧ 0 < simPrec κ ε (j.val + 1) ∧ simPrec κ ε (j.val + 1) < 1 ∧
      2 ≤ (prec (j.val + 1))⁻¹ := by
  obtain ⟨he0, he⟩ := epsPrime_le hκ hε hε1
  have he1 : epsPrime κ ε < 1 := by linarith
  have hc : (1 : ℝ) ≤ gpeCalls (prec (j.val + 1)) (epsPrime κ ε) := by
    exact_mod_cast gpeCalls_pos _ _
  refine ⟨he0, he1, div_pos he0 (by linarith), ?_, ?_⟩
  · unfold simPrec
    rw [div_lt_one (by linarith)]
    linarith
  · unfold prec
    rw [one_div, inv_inv]
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (j.val + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- Item GAPPEDPE's `two_pow_precBits_le` for every `φ ∈ (0, 1]` (stage 1 has `φ = 1/2`). -/
theorem two_pow_precBits_le' {φ : ℝ} (hφ : 0 < φ) (hφ1 : φ ≤ 1) :
    (2 : ℝ) ^ GAPPEDPE.precBits φ ≤ 16 * Real.pi / φ := by
  have hpi := Real.pi_pos
  have hx : 0 < 8 * Real.pi / φ := by positivity
  have h0 : 0 ≤ Real.logb 2 (8 * Real.pi / φ) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hφ]
    nlinarith [Real.pi_gt_three]
  have hc : (GAPPEDPE.precBits φ : ℝ) ≤ Real.logb 2 (8 * Real.pi / φ) + 1 :=
    (Nat.ceil_lt_add_one h0).le
  calc (2 : ℝ) ^ GAPPEDPE.precBits φ = (2 : ℝ) ^ (GAPPEDPE.precBits φ : ℝ) := (Real.rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ (Real.logb 2 (8 * Real.pi / φ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hc
    _ = 2 * (8 * Real.pi / φ) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx, Real.rpow_one]
      ring
    _ = 16 * Real.pi / φ := by ring

theorem gpeCalls_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (k : ℕ) :
    (gpeCalls (prec k) ε : ℝ) ≤ 2 ^ 12 * 2 ^ k * Real.log (1 / ε) := by
  have hp : 0 < prec k := by unfold prec; positivity
  have hp1 : prec k ≤ 1 := by
    unfold prec
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hpow := two_pow_precBits_le' hp hp1
  have hr := GAPPEDPE.reps_le hε hε2
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have he : (2 : ℝ) ^ GAPPEDPE.estBits (prec k) = 4 * 2 ^ GAPPEDPE.precBits (prec k) := by
    rw [GAPPEDPE.estBits_eq, pow_add]
    ring
  have hsub : ((2 ^ GAPPEDPE.estBits (prec k) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ GAPPEDPE.estBits (prec k) := by
    have h1 : 1 ≤ 2 ^ GAPPEDPE.estBits (prec k) := Nat.one_le_two_pow
    rw [Nat.cast_sub h1]
    push_cast
    linarith
  have h16 : 16 * Real.pi / prec k = 16 * Real.pi * 2 ^ k := by
    unfold prec
    field_simp
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hpi := Real.pi_lt_d2
  unfold gpeCalls
  rw [Nat.cast_mul]
  calc (GAPPEDPE.reps ε : ℝ) * ((2 ^ GAPPEDPE.estBits (prec k) - 1 : ℕ) : ℝ)
      ≤ (19 * Real.log (1 / ε)) * (4 * (16 * Real.pi * 2 ^ k)) := by
        apply mul_le_mul hr _ (Nat.cast_nonneg _) (by positivity)
        calc ((2 ^ GAPPEDPE.estBits (prec k) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ GAPPEDPE.estBits (prec k) := hsub
          _ = 4 * 2 ^ GAPPEDPE.precBits (prec k) := he
          _ ≤ 4 * (16 * Real.pi / prec k) := by linarith
          _ = 4 * (16 * Real.pi * 2 ^ k) := by rw [h16]
    _ = 1216 * Real.pi * (2 ^ k * Real.log (1 / ε)) := by ring
    _ ≤ 4096 * (2 ^ k * Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 ^ 12 * 2 ^ k * Real.log (1 / ε) := by ring

theorem sum_two_pow_le (m n : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < n), (2 : ℝ) ^ (i.val + 1) ≤ 2 ^ (n + 1) := by
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < n), (2 : ℝ) ^ (i.val + 1) =
      ∑ x ∈ (Finset.univ.filter (fun i : Fin m => i.val < n)).map Fin.valEmbedding, (2 : ℝ) ^ (x + 1) := by
    rw [Finset.sum_map]
    rfl
  have h2 : (Finset.univ.filter (fun i : Fin m => i.val < n)).map Fin.valEmbedding ⊆ Finset.range n := by
    intro x hx
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact Finset.mem_range.2 hi
  have h3 : ∀ n : ℕ, ∑ x ∈ Finset.range n, (2 : ℝ) ^ (x + 1) ≤ 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ (2 : ℝ) (n + 1)]
      linarith
  rw [h1]
  calc _ ≤ ∑ x ∈ Finset.range n, (2 : ℝ) ^ (x + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg h2 (fun _ _ _ => by positivity)
    _ ≤ 2 ^ (n + 1) := h3 n

theorem exp_quarter_lt : Real.exp (1 / 4) < 1.3 := by
  have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he := Real.exp_one_lt_d9
  by_contra h
  push Not at h
  have : (1.3 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
  rw [h4] at this
  norm_num at this
  linarith

theorem log_ratio_le {κ ε : ℝ} (hκ : 2 ≤ κ) (hε : 0 < ε) (hε1 : ε < 1) :
    1 / 4 ≤ Real.log (κ * Real.log κ / ε) ∧
      Real.log (κ / epsPrime κ ε) ≤ 22 * Real.log (κ * Real.log κ / ε) := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlk : Real.log 2 ≤ Real.log κ := Real.log_le_log (by norm_num) hκ
  have hκ0 : 0 < κ := by linarith
  have hlk0 : 0 < Real.log κ := by linarith
  set X := κ * Real.log κ / ε with hX
  have hX0 : 0 < X := by positivity
  have hXk : κ * Real.log κ ≤ X := by
    rw [hX, le_div_iff₀ hε]
    nlinarith [mul_pos hκ0 hlk0]
  have hX1 : 1.3 ≤ X := by nlinarith
  have hq : 1 / 4 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := exp_quarter_lt
    linarith
  refine ⟨hq, ?_⟩
  obtain ⟨hm2, h2m⟩ := numStages_bounds hκ
  have hml := numStages_le_log hκ
  have hm0 : (0 : ℝ) < numStages κ := by exact_mod_cast (show 0 < numStages κ by omega)
  obtain ⟨he0, -⟩ := epsPrime_le hκ hε hε1
  -- `κ/ε′ = κ m α_max/ε ≤ 40 κ² log κ/ε ≤ 128 X²`
  have hma : (numStages κ : ℝ) * alphaMax κ ≤ 40 * κ * Real.log κ := by
    rw [alphaMax_eq]
    have := mul_le_mul hml (show 2 * (2 : ℝ) ^ numStages κ ≤ 8 * κ by linarith) (by positivity)
      (by positivity)
    nlinarith
  have hratio : κ / epsPrime κ ε = κ * (numStages κ * alphaMax κ) / ε := by
    unfold epsPrime
    field_simp
  have hkX : κ ≤ 2 * X := by
    have : κ * 0.69 ≤ κ * Real.log κ := by nlinarith
    nlinarith
  have hbound : κ / epsPrime κ ε ≤ 128 * X ^ 2 := by
    rw [hratio, div_le_iff₀ hε]
    have h1 : κ * (numStages κ * alphaMax κ) ≤ κ * (40 * κ * Real.log κ) :=
      mul_le_mul_of_nonneg_left hma hκ0.le
    have h2 : κ * (40 * κ * Real.log κ) = 40 * κ * (κ * Real.log κ) := by ring
    have h3 : κ * Real.log κ = X * ε := by rw [hX]; field_simp
    have h4 : 40 * κ * (X * ε) ≤ 40 * (2 * X) * (X * ε) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    nlinarith
  have hpos : 0 < κ / epsPrime κ ε := div_pos hκ0 he0
  have hlog : Real.log (κ / epsPrime κ ε) ≤ Real.log (128 * X ^ 2) := Real.log_le_log hpos hbound
  have h128 : Real.log (128 * X ^ 2) = 7 * Real.log 2 + 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, show (128 : ℝ) = 2 ^ 7 by norm_num,
      Real.log_pow]
    push_cast
    ring
  linarith

end

end QCertBench.VTQLSA
