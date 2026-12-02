import QCertBench.INTPICSIM.Statement
import QCertBench.DYSONSIM.Params

/-!
# INTPICSIM: the `O(·)` claims

`SegmentBound` (Corollary 4's `L = ⌈2α_B t⌉`), `QueryBound` (Lemma 6, item 2), `MBoundScale` ((21)) and
`QubitBound` (item 3). The constants come from item DYSONSIM's `queryBound` and `qubitBound`; the rest is
elementary: `2α_B t ≤ L ≤ 4α_B t`, `log(L/ε) ≤ (1 + log 4) log(α_B t/ε)`, `log log` monotone, and
`(log x)² ≤ 4x`.
-/

namespace QCertBench.INTPICSIM

open QCertBench.DYSONSIM (stepError order ancillas)

noncomputable section

/-! ## Segments -/

lemma one_le_segments (αB t : ℝ) : 1 ≤ segments αB t :=
  le_max_left _ _

lemma two_mul_le_segments (αB t : ℝ) : 2 * αB * t ≤ (segments αB t : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)

lemma segments_le (αB t : ℝ) (h1 : 1 ≤ 2 * αB * t) : (segments αB t : ℝ) ≤ 4 * αB * t := by
  rw [segments, Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith) ?_
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * αB * t by linarith)
  linarith

/-- **Corollary 4's segments.** -/
theorem segmentBound : SegmentBound := by
  intro αB t _ _
  have hL1 := one_le_segments αB t
  have hLpos : (0 : ℝ) < segments αB t := by exact_mod_cast hL1
  refine ⟨hL1, ?_, segments_le αB t⟩
  have h2 := two_mul_le_segments αB t
  rw [← mul_div_assoc, div_le_iff₀ hLpos]
  linarith

/-! ## The domain `2α_B t ≥ 1`, `α_B t/ε > e` -/

/-- The facts the bounds use: `t > 0`, `log(α_B t/ε) > 1`, and `2x ≤ L/ε ≤ 4x` for `x = α_B t/ε`. -/
lemma domain_facts {αB t ε : ℝ} (hαB : 0 < αB) (hε : 0 < ε) (h1 : 1 ≤ 2 * αB * t)
    (he : Real.exp 1 < αB * t / ε) :
    0 < t ∧ 1 < Real.log (αB * t / ε) ∧ 2 * (αB * t / ε) ≤ (segments αB t : ℝ) / ε ∧
      (segments αB t : ℝ) / ε ≤ 4 * (αB * t / ε) := by
  have ht : 0 < t := by
    by_contra h
    have h' : t ≤ 0 := not_lt.1 h
    nlinarith
  have hx : 0 < αB * t / ε := by positivity
  refine ⟨ht, (Real.lt_log_iff_exp_lt hx).2 he, ?_, ?_⟩
  · rw [mul_div_assoc', ← mul_assoc]
    exact div_le_div_of_nonneg_right (two_mul_le_segments αB t) hε.le
  · rw [mul_div_assoc', ← mul_assoc]
    exact div_le_div_of_nonneg_right (segments_le αB t h1) hε.le

/-- `ε/L < e⁻¹` on the domain, item DYSONSIM's range for its `QueryBound`. -/
lemma eps_div_lt {ε L x : ℝ} (hε : 0 < ε) (hL : 0 < L) (he : Real.exp 1 < x) (h2 : 2 * x ≤ L / ε) :
    ε / L < Real.exp (-1) := by
  have h : Real.exp 1 < L / ε := by linarith [Real.exp_pos 1]
  rw [Real.exp_neg, ← one_div]
  calc ε / L = 1 / (L / ε) := by field_simp
    _ < 1 / Real.exp 1 := one_div_lt_one_div_of_lt (Real.exp_pos 1) h

/-- `log(L/ε) ≤ (1 + log 4) log x` when `L/ε ≤ 4x` and `log x ≥ 1`. -/
lemma log_le_of_le_four {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ 4 * x)
    (hlx : 1 ≤ Real.log x) : Real.log y ≤ (1 + Real.log 4) * Real.log x := by
  have h := Real.log_le_log hy hyx
  rw [Real.log_mul (by norm_num) hx.ne'] at h
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith

/-- **Lemma 6, item 2**, the `O(·)`. -/
theorem queryBound : QueryBound := by
  obtain ⟨C0, hC0, hq⟩ := DYSONSIM.queryBound
  refine ⟨4 * (C0 * (1 + Real.log 4)), by positivity, fun αB t ε hαB hε h1 he => ?_⟩
  obtain ⟨ht, hlx, hL2, hL4⟩ := domain_facts hαB hε h1 he
  have hLpos : (0 : ℝ) < segments αB t := by exact_mod_cast one_le_segments αB t
  have hxpos : 0 < αB * t / ε := by positivity
  have hy : 0 < (segments αB t : ℝ) / ε := by positivity
  have h3K := hq (ε / segments αB t) (by positivity) (eps_div_lt hε hLpos he hL2)
  have hinv : 1 / (ε / segments αB t) = (segments αB t : ℝ) / ε := by field_simp
  rw [hinv] at h3K
  have hlogL := log_le_of_le_four hxpos hy hL4 hlx.le
  have hlogx_le : Real.log (αB * t / ε) ≤ Real.log ((segments αB t : ℝ) / ε) :=
    Real.log_le_log hxpos (by linarith)
  have hll : Real.log (Real.log (αB * t / ε)) ≤ Real.log (Real.log ((segments αB t : ℝ) / ε)) :=
    Real.log_le_log (by linarith) hlogx_le
  have hllpos : 0 < Real.log (Real.log (αB * t / ε)) := Real.log_pos hlx
  have hK : ((3 * order (ε / segments αB t) : ℕ) : ℝ) ≤
      C0 * (1 + Real.log 4) * (Real.log (αB * t / ε) / Real.log (Real.log (αB * t / ε))) := by
    refine h3K.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    rw [mul_div_assoc']
    exact div_le_div₀ (by positivity) hlogL hllpos hll
  rw [Nat.cast_mul, segOrder]
  calc (segments αB t : ℝ) * ((3 * order (ε / segments αB t) : ℕ) : ℝ)
      ≤ (4 * αB * t) * (C0 * (1 + Real.log 4) *
          (Real.log (αB * t / ε) / Real.log (Real.log (αB * t / ε)))) :=
        mul_le_mul (segments_le αB t h1) hK (Nat.cast_nonneg _) (by positivity)
    _ = 4 * (C0 * (1 + Real.log 4)) * (αB * t) *
          (Real.log (αB * t / ε) / Real.log (Real.log (αB * t / ε))) := by ring

/-! ## `M` -/

/-- `2^{1−e} ≥ 1/4`. -/
lemma quarter_le_two_rpow : (1 : ℝ) / 4 ≤ (2 : ℝ) ^ (1 - Real.exp 1) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (1 - Real.exp 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  rw [← h2]
  exact h

/-- `(log x)² ≤ 4x` for `x ≥ 1`. -/
lemma log_sq_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx0.le] at h1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have h2 : Real.log x ≤ 2 * Real.sqrt x := by linarith
  calc Real.log x ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := pow_le_pow_left₀ hl h2 2
    _ = 4 * x := by rw [mul_pow, Real.sq_sqrt hx0.le]; ring

/-- **LW18 (21)**: the lower bound on `M` is `O((t/ε)(α_A + α_B))`. -/
theorem mBoundScale : MBoundScale := by
  obtain ⟨C0, hC0, hq⟩ := DYSONSIM.queryBound
  set c1 := Real.log (Real.log (2 * Real.exp 1)) with hc1
  have hc1pos : 0 < c1 := by
    apply Real.log_pos
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  set C2 := C0 / (3 * c1) * (1 + Real.log 4) with hC2
  have hC2pos : 0 < C2 := by positivity
  refine ⟨48 + 4 * C2 ^ 2, by positivity, fun αA αB t ε hαA hαB hε h1 he => ?_⟩
  obtain ⟨ht, hlx, hL2, hL4⟩ := domain_facts hαB hε h1 he
  set L := segments αB t with hLdef
  have hLpos : (0 : ℝ) < L := by exact_mod_cast one_le_segments αB t
  have hL2' : 2 * αB * t ≤ (L : ℝ) := two_mul_le_segments αB t
  have hxpos : 0 < αB * t / ε := by positivity
  have hy : 0 < (L : ℝ) / ε := by positivity
  have hxy : αB * t / ε ≤ t / ε * (αA + αB) := by
    rw [div_mul_eq_mul_div, mul_comm t]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ht.le) hε.le
  have hyy : 0 ≤ t / ε * (αA + αB) := by positivity
  rw [mLower]
  apply max_le
  · -- the first term: `16τ²/δ (2α_Aα_B + α_B²) ≤ 48 (t/ε)(α_A + α_B)`
    have hδ : stepError (ε / L) = ε / L / 3 := by
      apply min_eq_left
      have h6 : ε / L ≤ 1 / 2 := by
        have : (2 : ℝ) ≤ L / ε := by linarith [Real.add_one_le_exp 1]
        rw [div_le_iff₀ hLpos]
        rw [le_div_iff₀ hε] at this
        linarith
      linarith [quarter_le_two_rpow]
    rw [hδ]
    have key : 16 * (t / L) ^ 2 / (ε / L / 3) * (2 * αA * αB + αB ^ 2) =
        48 * t ^ 2 * αB * (2 * αA + αB) / (L * ε) := by
      field_simp
      ring
    rw [key, div_le_iff₀ (by positivity)]
    have hyL : t / ε * (αA + αB) * (L * ε) = t * (αA + αB) * L := by
      field_simp
    have hmul : t * (αA + αB) * (2 * αB * t) ≤ t * (αA + αB) * L :=
      mul_le_mul_of_nonneg_left hL2' (by positivity)
    have hC : 48 * (t / ε * (αA + αB)) ≤ (48 + 4 * C2 ^ 2) * (t / ε * (αA + αB)) := by
      nlinarith [sq_nonneg C2]
    have hfirst : 48 * t ^ 2 * αB * (2 * αA + αB) ≤ 48 * (t / ε * (αA + αB)) * (L * ε) := by
      have hR : 48 * (t / ε * (αA + αB)) * (L * ε) = 48 * (t * (αA + αB) * L) := by
        rw [mul_assoc, hyL]
      rw [hR]
      nlinarith [sq_nonneg t, mul_pos hαB hαB]
    calc 48 * t ^ 2 * αB * (2 * αA + αB) ≤ 48 * (t / ε * (αA + αB)) * (L * ε) := hfirst
      _ ≤ (48 + 4 * C2 ^ 2) * (t / ε * (αA + αB)) * (L * ε) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
  · -- the second term: `K² ≤ 4C₂²(α_B t/ε) ≤ 4C₂²(t/ε)(α_A + α_B)`
    have hεL := eps_div_lt hε hLpos he hL2
    have h3K := hq (ε / L) (by positivity) hεL
    have hinv : 1 / (ε / L) = (L : ℝ) / ε := by field_simp
    rw [hinv] at h3K
    have hlogLpos : 1 < Real.log ((L : ℝ) / ε) := by
      have : Real.exp 1 < (L : ℝ) / ε := by linarith [Real.exp_pos 1]
      exact (Real.lt_log_iff_exp_lt hy).2 this
    have hll : c1 ≤ Real.log (Real.log ((L : ℝ) / ε)) := by
      have h2e : 2 * Real.exp 1 ≤ (L : ℝ) / ε := by linarith
      have hl2e : 0 < Real.log (2 * Real.exp 1) := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      exact Real.log_le_log hl2e (Real.log_le_log (by positivity) h2e)
    have hlogL := log_le_of_le_four hxpos hy hL4 hlx.le
    have hK : ((segOrder ε L : ℕ) : ℝ) ≤ C2 * Real.log (αB * t / ε) := by
      have h3 : (3 : ℝ) * (order (ε / L) : ℝ) ≤
          C0 * (Real.log ((L : ℝ) / ε) / Real.log (Real.log ((L : ℝ) / ε))) := by
        exact_mod_cast h3K
      have hq1 : Real.log ((L : ℝ) / ε) / Real.log (Real.log ((L : ℝ) / ε)) ≤
          Real.log ((L : ℝ) / ε) / c1 :=
        div_le_div_of_nonneg_left (by linarith) hc1pos hll
      rw [segOrder, hC2]
      have : (order (ε / L) : ℝ) ≤ C0 / 3 * (Real.log ((L : ℝ) / ε) / c1) := by
        have := h3.trans (mul_le_mul_of_nonneg_left hq1 hC0.le)
        linarith
      calc (order (ε / L) : ℝ) ≤ C0 / 3 * (Real.log ((L : ℝ) / ε) / c1) := this
        _ ≤ C0 / 3 * ((1 + Real.log 4) * Real.log (αB * t / ε) / c1) := by
          gcongr
        _ = C0 / (3 * c1) * (1 + Real.log 4) * Real.log (αB * t / ε) := by
          field_simp
    have hK0 : (0 : ℝ) ≤ (segOrder ε L : ℕ) := Nat.cast_nonneg _
    have hsq := log_sq_le (x := αB * t / ε) (by linarith [Real.add_one_le_exp 1])
    calc ((segOrder ε L : ℕ) : ℝ) ^ 2 ≤ (C2 * Real.log (αB * t / ε)) ^ 2 :=
          pow_le_pow_left₀ hK0 hK 2
      _ = C2 ^ 2 * Real.log (αB * t / ε) ^ 2 := by ring
      _ ≤ C2 ^ 2 * (4 * (αB * t / ε)) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ ≤ C2 ^ 2 * (4 * (t / ε * (αA + αB))) := by gcongr
      _ ≤ (48 + 4 * C2 ^ 2) * (t / ε * (αA + αB)) := by nlinarith [sq_nonneg C2]

/-! ## Qubits -/

/-- **Lemma 6, item 3**, the `O(·)`. -/
theorem qubitBound : QubitBound := by
  obtain ⟨C1, hC1, hq⟩ := DYSONSIM.qubitBound
  obtain ⟨Cm, hCm, hm⟩ := mBoundScale
  set B := Real.logb 2 (Cm + 1) with hB
  have hB0 : 0 ≤ B := Real.logb_nonneg (by norm_num) (by linarith)
  refine ⟨C1 * (1 + B), by positivity, fun a αA αB t ε hαA hαB hε h1 he => ?_⟩
  obtain ⟨ht, hlx, _, _⟩ := domain_facts hαB hε h1 he
  set L := segments αB t with hLdef
  have hLpos : (0 : ℝ) < L := by exact_mod_cast one_le_segments αB t
  set y := t / ε * (αA + αB) with hydef
  have hx1 : 1 ≤ αB * t / ε := by linarith [Real.add_one_le_exp 1]
  have hxy : αB * t / ε ≤ y := by
    rw [hydef, div_mul_eq_mul_div, mul_comm t]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ht.le) hε.le
  have hy1 : 1 ≤ y := hx1.trans hxy
  set m := mLower αA αB (t / L) ε L with hmdef
  have hmle : m ≤ Cm * y := hm αA αB t ε hαA hαB hε h1 he
  -- `m > 0`, from its first term
  have hδ : 0 < stepError (ε / L) := lt_min (by positivity) (by positivity)
  have hm0 : 0 < m := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    have : 0 < t / L := by positivity
    positivity
  have hK2 : ((segOrder ε L : ℕ) : ℝ) ^ 2 ≤ m := le_max_right _ _
  have hMpos : 0 < minM αA αB t ε := Nat.ceil_pos.2 hm0
  have hMge : m ≤ (minM αA αB t ε : ℝ) := Nat.le_ceil m
  have hMle : (minM αA αB t ε : ℝ) ≤ Cm * y + 1 := by
    have := Nat.ceil_lt_add_one hm0.le
    rw [minM]
    linarith
  have hK2M : segOrder ε L ^ 2 ≤ minM αA αB t ε := by
    exact_mod_cast hK2.trans hMge
  have hX := hq a (minM αA αB t ε) (segOrder ε L) (Cm * y + 1) hMpos hK2M hMle
  have hlog : Real.logb 2 (Cm * y + 1) ≤ B + Real.logb 2 y := by
    rw [hB, ← Real.logb_mul (by linarith) (by linarith)]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
  have hly : 0 ≤ Real.logb 2 y := Real.logb_nonneg (by norm_num) hy1
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  calc (ancillas a (minM αA αB t ε) (segOrder ε L) : ℝ)
      ≤ C1 * ((a : ℝ) + Real.logb 2 (Cm * y + 1) + 1) := hX
    _ ≤ C1 * ((a : ℝ) + (B + Real.logb 2 y) + 1) := by gcongr
    _ ≤ C1 * (1 + B) * ((a : ℝ) + Real.logb 2 y + 1) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC1.le
      nlinarith

end

end QCertBench.INTPICSIM
