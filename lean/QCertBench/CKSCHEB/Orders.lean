import QCertBench.CKSCHEB.Approx

/-!
# CKSCHEB: the orders of `α` and of the highest walk power

* `normOne_coeffs_le`: (92) with its `⌊j₀⌋ + 1` terms, `α ≤ 4(⌊j₀⌋ + 1)/d`: each bracket is a probability, at most `1`
  (item APPROXINV's `coeffCKS_le_half` gives `1/2`).
* `orders`: one `C₀ ≥ 0` with `α ≤ C₀κL` and `2⌊j₀⌋ + 1 ≤ C₀dκL`, `L = log(dκ/ε)`: item APPROXINV's GSLW Lemma 40 at
  `2κd > 1` and `ε/8` bounds `4⌈j₀⌉ ≤ C·2κd log(16κd/ε)`, and `log(16κd/ε) ≤ 5L` since `L ≥ log 2`.
-/

namespace QCertBench.CKSCHEB

open QCertBench.LCUEXACT

noncomputable section

/-- `L = log(dκ/ε) > 1/2` for `κ, d ≥ 1` and `0 < ε < 1/2` (`dκ/ε ≥ 2`). -/
lemma logL_gt {κ ε : ℝ} {d : ℕ} (hκ : 1 ≤ κ) (hd : 0 < d) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    Real.log 2 ≤ Real.log (d * κ / ε) ∧ 1 / 2 < Real.log (d * κ / ε) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 2 ≤ d * κ / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hl := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  exact ⟨hl, by linarith⟩

/-- **(92)**: `α ≤ 4(⌊j₀⌋ + 1)/d`. -/
lemma normOne_coeffs_le {κ ε : ℝ} {d : ℕ} (hd : 0 < d) :
    normOne (coeffs κ d ε) ≤ 4 * ((jPar κ d ε : ℝ) + 1) / d := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hterm : ∀ j : Fin (numTerms κ d ε), |coeffs κ d ε j| ≤ 4 / d := by
    intro j
    have h0 := APPROXINV.coeffCKS_nonneg (bPar κ d ε) j
    have h1 := APPROXINV.coeffCKS_le_half (bPar κ d ε) j
    unfold coeffs
    rw [abs_of_nonneg (by positivity), div_le_div_iff_of_pos_right hdpos]
    linarith
  have hK : numTerms κ d ε ≤ jPar κ d ε + 1 := min_le_left _ _
  have hK' : (numTerms κ d ε : ℝ) ≤ (jPar κ d ε : ℝ) + 1 := by exact_mod_cast hK
  calc normOne (coeffs κ d ε) = ∑ j, |coeffs κ d ε j| := rfl
    _ ≤ ∑ _j : Fin (numTerms κ d ε), 4 / (d : ℝ) := Finset.sum_le_sum fun j _ => hterm j
    _ = (numTerms κ d ε : ℝ) * (4 / d) := by simp
    _ ≤ ((jPar κ d ε : ℝ) + 1) * (4 / d) := by gcongr
    _ = 4 * ((jPar κ d ε : ℝ) + 1) / d := by ring

/-- **The orders**: one `C₀ ≥ 0` with `α ≤ C₀κL` and `2⌊j₀⌋ + 1 ≤ C₀dκL`. -/
theorem orders : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (κ ε : ℝ) (d : ℕ), 1 ≤ κ → 0 < d → 0 < ε → ε < 1 / 2 →
    normOne (coeffs κ d ε) ≤ C₀ * (κ * Real.log (d * κ / ε)) ∧
      2 * (jPar κ d ε : ℝ) + 1 ≤ C₀ * (d * κ * Real.log (d * κ / ε)) := by
  obtain ⟨C, hC⟩ := APPROXINV.lemma40
  have key : ∀ (κ ε : ℝ) (d : ℕ), 1 ≤ κ → 0 < d → 0 < ε → ε < 1 / 2 →
      4 * (jPar κ d ε : ℝ) ≤ C * (2 * κ * d * Real.log (2 * κ * d / (ε / 8))) := by
    intro κ ε d hκ hd hε hε2
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h40 := (hC (2 * κ * d) (ε / 8) (by nlinarith) (by positivity) (by linarith)).2.2.2.2.2.2
    have hJ : jPar κ d ε ≤ APPROXINV.JOf (2 * κ * d) (ε / 8) := Nat.floor_le_ceil _
    have hJ' : (jPar κ d ε : ℝ) ≤ APPROXINV.JOf (2 * κ * d) (ε / 8) := by exact_mod_cast hJ
    linarith
  have hC0 : 0 ≤ C := by
    have h := key 1 (1 / 4) 1 le_rfl one_pos (by norm_num) (by norm_num)
    have hlog : 0 < Real.log (2 * 1 * ((1 : ℕ) : ℝ) / ((1 / 4) / 8)) := Real.log_pos (by norm_num)
    by_contra hneg0
    have hneg : C < 0 := lt_of_not_ge hneg0
    have hlt : C * (2 * 1 * ((1 : ℕ) : ℝ) * Real.log (2 * 1 * ((1 : ℕ) : ℝ) / ((1 / 4) / 8))) < 0 :=
      mul_neg_of_neg_of_pos hneg (by positivity)
    have : (0 : ℝ) ≤ 4 * (jPar 1 1 (1 / 4) : ℝ) := by positivity
    linarith
  refine ⟨10 * C + 8, by linarith, fun κ ε d hκ hd hε hε2 => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  obtain ⟨hl2, hL⟩ := logL_gt hκ hd hε hε2
  set L := Real.log (d * κ / ε) with hLdef
  have hlog16 : Real.log (2 * κ * d / (ε / 8)) ≤ 5 * L := by
    have h16 : 2 * κ * d / (ε / 8) = 16 * (d * κ / ε) := by
      field_simp
      ring
    rw [h16, Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hk := key κ ε d hκ hd hε hε2
  have hkd : 0 ≤ 2 * κ * d := by positivity
  have h4j : 4 * (jPar κ d ε : ℝ) ≤ 10 * C * (κ * d * L) := by
    calc 4 * (jPar κ d ε : ℝ) ≤ C * (2 * κ * d * Real.log (2 * κ * d / (ε / 8))) := hk
      _ ≤ C * (2 * κ * d * (5 * L)) := by gcongr
      _ = 10 * C * (κ * d * L) := by ring
  have h1 : (1 / 2 : ℝ) ≤ κ * d * L := by nlinarith
  have hα := normOne_coeffs_le (κ := κ) (ε := ε) hd
  constructor
  · refine hα.trans ?_
    rw [div_le_iff₀ hdpos]
    nlinarith
  · nlinarith

end

end QCertBench.CKSCHEB
