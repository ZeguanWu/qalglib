import QCertBench.MEANSUBG.Test

/-!
# MEANSUBG: Problem 3 (KO Lemma 4.3)

* `pot h ε L = ∑_{k < N(L)} h(ε (4/3)^k)` with `N(L) = ⌈log_{4/3}(L/ε)⌉`: for an antitone `h ≥ 0`,
  a stage at length `L > ε` followed by a stage at length `L' ≤ 3L/4` costs at most `pot h ε L`
  (`pot_step`). This is the log log trick's geometric bound ((71), (72)) along the actual path.
* `stage_bad_le`: a stage's majority vote is wrong (case (i) voted "far", or case (ii) voted
  "near") with probability at most `exp(−t/18) ≤ (1/24) √(ε/L)` (item MEDIAN's tail bound with
  `γ = 1/3`, Problem 2 for one test).
* `search_fail`, `search_cost`: by induction on the stages, failure at most `pot h_f ε L ≤ 1/3` and
  cost at most `pot h_c ε L ≤ C/ε`.
* `problem3`: the claim `Problem3`.
-/

namespace QCertBench.MEANSUBG

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS QCertBench.KODIST
  QCertBench.ADAPTIVE QCertBench.ADAPTIVE.Alg Matrix MeasureTheory

noncomputable section

/-! ## The potential -/

/-- The number of scales `ε (4/3)^k` below `L`. -/
def levels (ε L : ℝ) : ℕ :=
  ⌈Real.logb (4 / 3) (L / ε)⌉₊

/-- The potential `∑_{k < N(L)} h(ε (4/3)^k)`. -/
def pot (h : ℝ → ℝ) (ε L : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (levels ε L), h (ε * (4 / 3) ^ k)

lemma pot_nonneg {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ h x) (ε L : ℝ) : 0 ≤ pot h ε L :=
  Finset.sum_nonneg fun _ _ => hh _

lemma logb_three_quarters : Real.logb (4 / 3) (3 / 4) = -1 := by
  have h : (3 / 4 : ℝ) = (4 / 3)⁻¹ := by norm_num
  have hl : Real.log (4 / 3) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [h, Real.logb, Real.log_inv, neg_div, div_self hl]

lemma levels_pos {ε L : ℝ} (hε : 0 < ε) (hL : ε < L) : 0 < levels ε L := by
  unfold levels
  apply Nat.ceil_pos.2
  apply Real.logb_pos (by norm_num)
  rw [one_lt_div hε]
  exact hL

/-- The top scale `ε (4/3)^{N(L) − 1}` is below `L`. -/
lemma top_scale_lt {ε L : ℝ} (hε : 0 < ε) (hL : ε < L) :
    ε * (4 / 3) ^ (levels ε L - 1) < L := by
  have hpos := levels_pos hε hL
  have hx : 0 < Real.logb (4 / 3) (L / ε) :=
    Real.logb_pos (by norm_num) (by rw [one_lt_div hε]; exact hL)
  have hc : ((levels ε L - 1 : ℕ) : ℝ) < Real.logb (4 / 3) (L / ε) := by
    have h1 := Nat.ceil_lt_add_one hx.le
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    unfold levels
    linarith
  have h2 : (4 / 3 : ℝ) ^ (levels ε L - 1) < L / ε := by
    rw [← Real.rpow_natCast]
    calc (4 / 3 : ℝ) ^ ((levels ε L - 1 : ℕ) : ℝ) < (4 / 3) ^ Real.logb (4 / 3) (L / ε) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc
      _ = L / ε := Real.rpow_logb (by norm_num) (by norm_num) (div_pos (by linarith) hε)
  rw [lt_div_iff₀ hε] at h2
  linarith

/-- One stage lowers the number of scales by at least one. -/
lemma levels_succ_le {ε L L' : ℝ} (hε : 0 < ε) (hL : ε < L) (hL'0 : 0 < L')
    (hL' : L' ≤ 3 / 4 * L) : levels ε L' + 1 ≤ levels ε L := by
  have hpos := levels_pos hε hL
  have h1 : Real.logb (4 / 3) (L' / ε) ≤ Real.logb (4 / 3) (L / ε) - 1 := by
    have h2 : Real.logb (4 / 3) (L' / ε) ≤ Real.logb (4 / 3) (3 / 4 * (L / ε)) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos hL'0 hε) (by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hL' hε.le)
    rw [Real.logb_mul (by norm_num) (div_pos (by linarith) hε).ne', logb_three_quarters] at h2
    linarith
  have h3 : levels ε L' ≤ ⌈Real.logb (4 / 3) (L / ε) - 1⌉₊ := Nat.ceil_mono h1
  rw [Nat.ceil_sub_one] at h3
  change levels ε L' ≤ levels ε L - 1 at h3
  omega

/-- **The potential step.** -/
lemma pot_step {h : ℝ → ℝ} (hh : ∀ x, 0 < x → 0 ≤ h x) (hanti : ∀ x y, 0 < x → x ≤ y → h y ≤ h x)
    {ε L L' : ℝ} (hε : 0 < ε) (hL : ε < L) (hL'0 : 0 < L') (hL' : L' ≤ 3 / 4 * L) :
    h L + pot h ε L' ≤ pot h ε L := by
  have hlev := levels_succ_le hε hL hL'0 hL'
  have htop := top_scale_lt hε hL
  have hpos : 1 ≤ levels ε L := by omega
  unfold pot
  have hsplit : ∑ k ∈ Finset.range (levels ε L), h (ε * (4 / 3) ^ k) =
      ∑ k ∈ Finset.range (levels ε L - 1), h (ε * (4 / 3) ^ k) +
        h (ε * (4 / 3) ^ (levels ε L - 1)) := by
    rw [← Finset.sum_range_succ, Nat.sub_add_cancel hpos]
  rw [hsplit]
  have h1 : h L ≤ h (ε * (4 / 3) ^ (levels ε L - 1)) := hanti _ _ (by positivity) htop.le
  have h2 : ∑ k ∈ Finset.range (levels ε L'), h (ε * (4 / 3) ^ k) ≤
      ∑ k ∈ Finset.range (levels ε L - 1), h (ε * (4 / 3) ^ k) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show levels ε L' ≤ levels ε L - 1 by omega)) fun _ _ _ => hh _ (by positivity)
  linarith


lemma geom_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne]
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 ≤ q ^ N := pow_nonneg hq0 N
  have e : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
    rw [← neg_sub 1 (q ^ N), ← neg_sub 1 q, neg_div_neg_eq]
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) h1.le

/-- `1/√((4/3)^k) ≤ (7/8)^k`. -/
lemma inv_sqrt_scale_le (k : ℕ) : 1 / Real.sqrt ((4 / 3 : ℝ) ^ k) ≤ (7 / 8) ^ k := by
  have h1 : (8 / 7 : ℝ) ^ k ≤ Real.sqrt ((4 / 3) ^ k) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h2 : (0 : ℝ) < (8 / 7) ^ k := by positivity
  calc 1 / Real.sqrt ((4 / 3 : ℝ) ^ k) ≤ 1 / (8 / 7) ^ k :=
        one_div_le_one_div_of_le h2 h1
    _ = (7 / 8) ^ k := by rw [one_div, ← inv_pow]; norm_num

/-! ## One stage -/

variable {a g b c : ℕ}

/-- The wrong votes of a stage on `[lo, hi]` when the mean is `μ`: case (i) voted "far", or
case (ii) voted "near". -/
def badVote (μ lo hi : ℝ) {t : ℕ} (xs : Fin t → ℝ) : Prop :=
  (|μ - (lo + (hi - lo) / 4)| ≤ (hi - lo) / 4 ∧ farVote xs) ∨
    ((hi - lo) / 2 ≤ |μ - (lo + (hi - lo) / 4)| ∧ ¬ farVote xs)

lemma exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hy (by linarith [Real.add_one_lt_exp hy.ne'])

lemma stageReps_ge (ε L : ℝ) : 432 * Real.sqrt (L / ε) ≤ stageReps 24 ε L := by
  unfold stageReps
  have := Nat.le_ceil (18 * 24 * Real.sqrt (L / ε))
  linarith

lemma stageReps_lt (ε L : ℝ) : (stageReps 24 ε L : ℝ) < 432 * Real.sqrt (L / ε) + 1 := by
  unfold stageReps
  have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 18 * 24 * Real.sqrt (L / ε))
  linarith

/-- `exp(−t/18) ≤ (1/24) √(ε/L)` for `t ≥ 432 √(L/ε)`. -/
lemma stage_exp_le {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    Real.exp (-2 * (stageReps 24 ε L : ℝ) * (1 / 2 - 1 / 3) ^ 2) ≤
      1 / 24 * Real.sqrt (ε / L) := by
  have hs : 0 < Real.sqrt (L / ε) := Real.sqrt_pos.2 (by positivity)
  have ht := stageReps_ge ε L
  have h1 : Real.exp (-2 * (stageReps 24 ε L : ℝ) * (1 / 2 - 1 / 3) ^ 2) ≤
      Real.exp (-(24 * Real.sqrt (L / ε))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h2 := exp_neg_le_inv (by positivity : 0 < 24 * Real.sqrt (L / ε))
  have h3 : Real.sqrt (ε / L) = (Real.sqrt (L / ε))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [h3]
  calc _ ≤ _ := h1
    _ ≤ 1 / (24 * Real.sqrt (L / ε)) := h2
    _ = 1 / 24 * (Real.sqrt (L / ε))⁻¹ := by field_simp

/-- **A stage's vote is wrong with probability at most `(1/24) √(ε/L)`.** -/
lemma stage_bad_le {P : Op (a + g)} {Y : Op (a + (b + c))} {p : Qubits a → ℝ}
    {code : Qubits a → Qubits b} (hP : IsSynthesizer a g P p) (hY : IsValueOracle a b c Y code)
    (dec : Qubits b → ℝ) (hs : secondMoment p (value dec code) ≤ 1) {ε lo hi : ℝ}
    (hε : 0 < ε) (hεL : ε < hi - lo) (hlo : -1 ≤ lo) (hhi : hi ≤ 1)
    (hμlo : lo ≤ mean p (value dec code)) (hμhi : mean p (value dec code) ≤ hi) :
    (Measure.pi fun _ : Fin (stageReps 24 ε (hi - lo)) => lawMeasure (boxes a g b c P Y)
        (testAlg a g b c dec (lo + (hi - lo) / 4) ((hi - lo) / 2))).real
      {ω | badVote (mean p (value dec code)) lo hi fun i => (ω i : ℝ)} ≤
      1 / 24 * Real.sqrt (ε / (hi - lo)) := by
  classical
  obtain ⟨C2, hC2⟩ := problem2
  have hU := boxes_unitary hP.choose_spec.1 hY.1
  set L := hi - lo with hLdef
  set μ := mean p (value dec code) with hμdef
  set A := testAlg a g b c dec (lo + L / 4) (L / 2) with hA
  set t := stageReps 24 ε L with htdef
  have hL0 : 0 < L := by linarith
  have hL2 : L ≤ 2 := by linarith
  have hμh : |lo + L / 4| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hcase := hC2 a g b c dec (L / 2) (lo + L / 4) P Y p code (by positivity) (by linarith)
    hμh hP hY hs
  have := lawMeasure_isProb hU A
  have htpos : 0 < t := by
    have h1 := stageReps_ge ε L
    have h2 : 0 < Real.sqrt (L / ε) := Real.sqrt_pos.2 (by positivity)
    have h3 : (0 : ℝ) < t := by rw [htdef]; linarith
    exact_mod_cast h3
  have hexp := stage_exp_le hε hL0
  have hcard : ∀ (ω : Fin t → A.outs) (q : ℝ → Prop) (r : ℝ → Prop) [DecidablePred q]
      [DecidablePred r], (∀ i, q (ω i : ℝ) → r (ω i : ℝ)) →
      (Finset.univ.filter fun i => q (ω i : ℝ)).card ≤
        (Finset.univ.filter fun i => r (ω i : ℝ)).card := by
    intro ω q r _ _ h
    exact Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact h i hi
  by_cases hnear : |μ - (lo + L / 4)| ≤ L / 4
  · -- case (i): the test answers `0` with probability at least `2/3`
    have h0 := hcase.1 (by linarith)
    have hfar : A.probOf (boxes a g b c P Y) (fun x => 1 / 2 < |x - 0|) ≤ 1 / 3 := by
      have hsum := probOf_add_not hU (· = (0 : ℝ)) A
      have hmono := probOf_mono (U := boxes a g b c P Y) (fun x => 1 / 2 < |x - 0|)
        (fun x => ¬ x = 0) (fun x hx h => by rw [h] at hx; norm_num at hx) A
      linarith
    have hbound := repeat_half_far_le hU A htpos (by norm_num : (1 : ℝ) / 3 ≤ 1 / 2) hfar
    refine le_trans (measureReal_mono fun ω hω => ?_) (le_trans hbound hexp)
    simp only [Set.mem_ofPred_eq, badVote] at hω ⊢
    rcases hω with ⟨_, hv⟩ | ⟨hf, _⟩
    · have hc := hcard ω (fun x => 1 / 2 < x) (fun x => 1 / 2 < |x - 0|)
        fun i h => by rw [sub_zero]; exact lt_of_lt_of_le h (le_abs_self _)
      unfold farVote at hv
      beta_reduce at hv
      omega
    · exact absurd hf (by linarith)
  · by_cases hfarc : L / 2 ≤ |μ - (lo + L / 4)|
    · -- case (ii): the test answers `1` with probability at least `2/3`
      have hle : |μ - (lo + L / 4)| ≤ 2 * (L / 2) := abs_le.2 ⟨by linarith, by linarith⟩
      have h1 := hcase.2.1 hfarc hle
      have hfar : A.probOf (boxes a g b c P Y) (fun x => 1 / 2 < |x - 1|) ≤ 1 / 3 := by
        have hsum := probOf_add_not hU (· = (1 : ℝ)) A
        have hmono := probOf_mono (U := boxes a g b c P Y) (fun x => 1 / 2 < |x - 1|)
          (fun x => ¬ x = 1) (fun x hx h => by rw [h] at hx; norm_num at hx) A
        linarith
      have hbound := repeat_half_far_le hU A htpos (by norm_num : (1 : ℝ) / 3 ≤ 1 / 2) hfar
      refine le_trans (measureReal_mono fun ω hω => ?_) (le_trans hbound hexp)
      simp only [Set.mem_ofPred_eq, badVote] at hω ⊢
      rcases hω with ⟨hn, _⟩ | ⟨_, hv⟩
      · exact absurd hn hnear
      · have hc := hcard ω (fun x => ¬ 1 / 2 < x) (fun x => 1 / 2 < |x - 1|) fun i h => by
          rcases outs_testAlg dec _ _ _ (ω i).2 with h0 | h0
          · rw [h0]; norm_num
          · rw [h0] at h; norm_num at h
        have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun i : Fin t => 1 / 2 < (ω i : ℝ))
        rw [Finset.card_univ, Fintype.card_fin] at hsplit
        unfold farVote at hv
        beta_reduce at hv
        omega
    · -- neither case: no vote is wrong
      have hempty : {ω : Fin t → A.outs | badVote μ lo hi fun i => (ω i : ℝ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, badVote, Set.mem_empty_iff_false, iff_false]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hnear h
        · exact hfarc h
      rw [hempty, measureReal_empty]
      positivity

/-! ## The search -/

/-- The failure potential's summand, `(1/24) √(ε/L)`. -/
def failH (ε : ℝ) (L : ℝ) : ℝ :=
  1 / 24 * Real.sqrt (ε / L)

lemma failH_nonneg (ε L : ℝ) : 0 ≤ failH ε L := by
  unfold failH
  positivity

lemma failH_anti {ε : ℝ} (hε : 0 < ε) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    failH ε y ≤ failH ε x := by
  unfold failH
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  exact div_le_div_of_nonneg_left hε.le hx hxy

lemma pot_failH_le {ε : ℝ} (hε : 0 < ε) (L : ℝ) : pot (failH ε) ε L ≤ 1 / 3 := by
  unfold pot
  calc ∑ k ∈ Finset.range (levels ε L), failH ε (ε * (4 / 3) ^ k)
      ≤ ∑ k ∈ Finset.range (levels ε L), 1 / 24 * (7 / 8 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        unfold failH
        have e : ε / (ε * (4 / 3) ^ k) = 1 / (4 / 3 : ℝ) ^ k := by field_simp
        rw [e, Real.sqrt_div' 1 (by positivity), Real.sqrt_one]
        exact mul_le_mul_of_nonneg_left (inv_sqrt_scale_le k) (by norm_num)
    _ = 1 / 24 * ∑ k ∈ Finset.range (levels ε L), (7 / 8 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ 1 / 24 * (1 / (1 - 7 / 8)) :=
        mul_le_mul_of_nonneg_left (geom_le _ (by norm_num) (by norm_num) _) (by norm_num)
    _ = 1 / 3 := by norm_num

/-- **The search fails with probability at most the potential.** -/
theorem search_fail {P : Op (a + g)} {Y : Op (a + (b + c))} {p : Qubits a → ℝ}
    {code : Qubits a → Qubits b} (hP : IsSynthesizer a g P p) (hY : IsValueOracle a b c Y code)
    (dec : Qubits b → ℝ) (hs : secondMoment p (value dec code) ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ (f : ℕ) (lo hi : ℝ), -1 ≤ lo → hi ≤ 1 → lo < hi → lo ≤ mean p (value dec code) →
      mean p (value dec code) ≤ hi → hi - lo ≤ ε * (4 / 3) ^ f →
      (searchAlg a g b c dec 24 ε f lo hi).probOf (boxes a g b c P Y)
        (fun x => ε < |x - mean p (value dec code)|) ≤ pot (failH ε) ε (hi - lo)
  | 0, lo, hi, _, _, _, hμlo, hμhi, hLf => by
    rw [searchAlg, Alg.probOf]
    have hmid : ¬ ε < |(lo + hi) / 2 - mean p (value dec code)| := by
      rw [not_lt, abs_le]
      simp only [pow_zero, mul_one] at hLf
      constructor <;> linarith
    rw [ite_eq_right hmid]
    exact pot_nonneg (failH_nonneg ε) ε _
  | f + 1, lo, hi, hlo, hhi, hlh, hμlo, hμhi, hLf => by
    classical
    have hU := boxes_unitary hP.choose_spec.1 hY.1
    rw [searchAlg]
    split_ifs with hL
    · rw [Alg.probOf]
      have hmid : ¬ ε < |(lo + hi) / 2 - mean p (value dec code)| := by
        rw [not_lt, abs_le]
        constructor <;> linarith
      rw [ite_eq_right hmid]
      exact pot_nonneg (failH_nonneg ε) ε _
    · rw [not_le] at hL
      set L := hi - lo with hLdef
      set μ := mean p (value dec code) with hμdef
      have hL0 : 0 < L := by linarith
      have hLf' : 3 / 4 * L ≤ ε * (4 / 3) ^ f := by
        rw [pow_succ] at hLf
        linarith
      have hstep1 := pot_step (fun x _ => failH_nonneg ε x) (failH_anti hε) hε hL (by positivity : 0 < L / 2)
        (by linarith)
      have hstep2 := pot_step (fun x _ => failH_nonneg ε x) (failH_anti hε) hε hL
        (by positivity : 0 < 3 * L / 4) (by linarith)
      refine le_trans (repeat_le_of_bad hU _ _ _ _ (badVote μ lo hi)
        (max (pot (failH ε) ε (L / 2)) (pot (failH ε) ε (3 * L / 4)))
        (le_max_of_le_left (pot_nonneg (failH_nonneg ε) ε _)) fun xs hxs => ?_) ?_
      · simp only [badVote, not_or, not_and] at hxs
        split_ifs with hv
        · -- "far": `|μ − μ̂| > L/4`, so `μ ≥ lo + L/2`
          have hfar : L / 4 < |μ - (lo + L / 4)| := by
            by_contra h
            exact hxs.1 (not_lt.1 h) hv
          have hμ' : lo + L / 2 ≤ μ := by
            rcases lt_abs.1 hfar with h | h <;> linarith
          have e : hi - (lo + L / 2) = L / 2 := by rw [hLdef]; ring
          have ih := search_fail hP hY dec hs hε f (lo + L / 2) hi (by linarith) hhi
            (by linarith) hμ' hμhi (by rw [e]; linarith)
          rw [e] at ih
          exact le_trans ih (le_max_left _ _)
        · -- "near": `|μ − μ̂| < L/2`, so `μ < lo + 3L/4`
          have hnear : |μ - (lo + L / 4)| < L / 2 := by
            by_contra h
            exact hxs.2 (not_lt.1 h) hv
          have hμ' : μ ≤ lo + 3 * L / 4 := by
            rcases abs_lt.1 hnear with ⟨h1, h2⟩
            linarith
          have e : lo + 3 * L / 4 - lo = 3 * L / 4 := by ring
          have ih := search_fail hP hY dec hs hε f lo (lo + 3 * L / 4) hlo (by linarith)
            (by linarith) hμlo hμ' (by rw [e]; linarith)
          rw [e] at ih
          exact le_trans ih (le_max_right _ _)
      · have hbad := stage_bad_le hP hY dec hs hε hL hlo hhi hμlo hμhi
        rw [← hLdef] at hbad
        have hmax : max (pot (failH ε) ε (L / 2)) (pot (failH ε) ε (3 * L / 4)) ≤
            pot (failH ε) ε L - failH ε L := by
          rw [max_le_iff]
          constructor <;> linarith
        unfold failH at hmax ⊢
        linarith

/-- The cost potential's summand, `C₂ (864/√(εL) + 2/L)`. -/
def costH (C2 ε : ℝ) (L : ℝ) : ℝ :=
  C2 * (864 / Real.sqrt (ε * L) + 2 / L)

lemma costH_nonneg {C2 : ℝ} (hC2 : 0 ≤ C2) (ε L : ℝ) (hL : 0 ≤ L) :
    0 ≤ costH C2 ε L := by
  unfold costH
  positivity

lemma costH_anti {C2 ε : ℝ} (hC2 : 0 ≤ C2) (hε : 0 < ε) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    costH C2 ε y ≤ costH C2 ε x := by
  unfold costH
  refine mul_le_mul_of_nonneg_left ?_ hC2
  have h1 : Real.sqrt (ε * x) ≤ Real.sqrt (ε * y) := Real.sqrt_le_sqrt (by nlinarith)
  have h2 : 0 < Real.sqrt (ε * x) := Real.sqrt_pos.2 (by positivity)
  have h3 : 864 / Real.sqrt (ε * y) ≤ 864 / Real.sqrt (ε * x) :=
    div_le_div_of_nonneg_left (by norm_num) h2 h1
  have h4 : 2 / y ≤ 2 / x := div_le_div_of_nonneg_left (by norm_num) hx hxy
  linarith

lemma pot_costH_le {C2 ε : ℝ} (hC2 : 0 ≤ C2) (hε : 0 < ε) (L : ℝ) :
    pot (costH C2 ε) ε L ≤ C2 * 6920 / ε := by
  unfold pot
  have hterm : ∀ k : ℕ, costH C2 ε (ε * (4 / 3) ^ k) ≤
      C2 / ε * (864 * (7 / 8 : ℝ) ^ k + 2 * (3 / 4 : ℝ) ^ k) := by
    intro k
    unfold costH
    have e1 : 864 / Real.sqrt (ε * (ε * (4 / 3) ^ k)) =
        864 / ε * (1 / Real.sqrt ((4 / 3 : ℝ) ^ k)) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hε.le]
      field_simp
    have e2 : 2 / (ε * (4 / 3 : ℝ) ^ k) = 2 / ε * (3 / 4 : ℝ) ^ k := by
      have : ((4 / 3 : ℝ) ^ k)⁻¹ = (3 / 4) ^ k := by
        rw [← inv_pow]
        norm_num
      rw [← this]
      field_simp
    rw [e1, e2]
    have h1 := inv_sqrt_scale_le k
    have h864 : 864 / ε * (1 / Real.sqrt ((4 / 3 : ℝ) ^ k)) ≤ 864 / ε * (7 / 8) ^ k :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    calc C2 * (864 / ε * (1 / Real.sqrt ((4 / 3 : ℝ) ^ k)) + 2 / ε * (3 / 4) ^ k)
        ≤ C2 * (864 / ε * (7 / 8) ^ k + 2 / ε * (3 / 4) ^ k) := by gcongr
      _ = C2 / ε * (864 * (7 / 8 : ℝ) ^ k + 2 * (3 / 4 : ℝ) ^ k) := by ring
  calc ∑ k ∈ Finset.range (levels ε L), costH C2 ε (ε * (4 / 3) ^ k)
      ≤ ∑ k ∈ Finset.range (levels ε L), C2 / ε * (864 * (7 / 8 : ℝ) ^ k + 2 * (3 / 4 : ℝ) ^ k) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = C2 / ε * (864 * ∑ k ∈ Finset.range (levels ε L), (7 / 8 : ℝ) ^ k +
          2 * ∑ k ∈ Finset.range (levels ε L), (3 / 4 : ℝ) ^ k) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ C2 / ε * (864 * (1 / (1 - 7 / 8)) + 2 * (1 / (1 - 3 / 4))) := by
        have h1 := geom_le (7 / 8 : ℝ) (by norm_num) (by norm_num) (levels ε L)
        have h2 := geom_le (3 / 4 : ℝ) (by norm_num) (by norm_num) (levels ε L)
        have hc : 0 ≤ C2 / ε := by positivity
        gcongr
    _ = C2 * 6920 / ε := by ring

/-- The test's cost: `32C/ε'` calls of the code (item KODIST's `Samples`). -/
lemma testAlg_cost : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (μh ε' : ℝ),
    0 < ε' → ε' ≤ 1 → ((testAlg a g b c dec μh ε').maxQueries : ℝ) ≤ C2 / ε' := by
  obtain ⟨C, hC⟩ := samplesClaim.2
  refine ⟨max (32 * C) 0, le_max_right _ _, fun a g b c dec μh ε' hε' hε'1 => ?_⟩
  rw [maxQueries_testAlg]
  have h := hC a g b c (affineDec dec μh 2) (1 / 16) (ε' / 2) (by norm_num) (by positivity)
    (by nlinarith)
  calc (samples (koProgram a g b c (affineDec dec μh 2) (1 / 16) (ε' / 2)) : ℝ)
      ≤ C / (1 / 16 * (ε' / 2)) := h
    _ = 32 * C / ε' := by field_simp; ring
    _ ≤ max (32 * C) 0 / ε' := div_le_div_of_nonneg_right (le_max_left _ _) hε'.le

lemma pot_costH_nonneg {C2 ε : ℝ} (hC2 : 0 ≤ C2) (hε : 0 < ε) (L : ℝ) :
    0 ≤ pot (costH C2 ε) ε L :=
  Finset.sum_nonneg fun _ _ => costH_nonneg hC2 ε _ (by positivity)

/-- **The search costs at most the potential.** -/
theorem search_cost (dec : Qubits b → ℝ) {ε : ℝ} (hε : 0 < ε) {C2 : ℝ} (hC2 : 0 ≤ C2)
    (hT : ∀ (μh ε' : ℝ), 0 < ε' → ε' ≤ 1 →
      ((testAlg a g b c dec μh ε').maxQueries : ℝ) ≤ C2 / ε') :
    ∀ (f : ℕ) (lo hi : ℝ), lo < hi → hi - lo ≤ 2 →
      ((searchAlg a g b c dec 24 ε f lo hi).maxQueries : ℝ) ≤ pot (costH C2 ε) ε (hi - lo)
  | 0, lo, hi, _, _ => by
    rw [searchAlg, Alg.maxQueries, Nat.cast_zero]
    exact pot_costH_nonneg hC2 hε _
  | f + 1, lo, hi, hlh, hL2 => by
    classical
    rw [searchAlg]
    split_ifs with hL
    · rw [Alg.maxQueries, Nat.cast_zero]
      exact pot_costH_nonneg hC2 hε _
    · rw [not_le] at hL
      set L := hi - lo with hLdef
      have hL0 : 0 < L := by linarith
      have hpos : ∀ x, 0 < x → 0 ≤ costH C2 ε x := fun x hx => costH_nonneg hC2 ε x hx.le
      have hstep1 := pot_step hpos (costH_anti hC2 hε) hε hL (by positivity : 0 < L / 2)
        (by linarith)
      have hstep2 := pot_step hpos (costH_anti hC2 hε) hε hL (by positivity : 0 < 3 * L / 4)
        (by linarith)
      have hA := hT (lo + L / 4) (L / 2) (by positivity) (by linarith)
      set M := max (pot (costH C2 ε) ε (L / 2)) (pot (costH C2 ε) ε (3 * L / 4)) with hMdef
      have hM0 : 0 ≤ M := le_max_of_le_left (pot_costH_nonneg hC2 hε _)
      have hcont : ∀ xs : Fin (stageReps 24 ε L) → ℝ,
          (if farVote xs then searchAlg a g b c dec 24 ε f (lo + L / 2) hi
            else searchAlg a g b c dec 24 ε f lo (lo + 3 * L / 4)).maxQueries ≤ ⌊M⌋₊ := by
        intro xs
        apply Nat.le_floor
        split_ifs
        · have e : hi - (lo + L / 2) = L / 2 := by rw [hLdef]; ring
          have ih := search_cost dec hε hC2 hT f (lo + L / 2) hi (by linarith) (by linarith)
          rw [e] at ih
          exact le_trans ih (le_max_left _ _)
        · have e : lo + 3 * L / 4 - lo = 3 * L / 4 := by ring
          have ih := search_cost dec hε hC2 hT f lo (lo + 3 * L / 4) (by linarith) (by linarith)
          rw [e] at ih
          exact le_trans ih (le_max_right _ _)
      have hrep := maxQueries_repeat_le (testAlg a g b c dec (lo + L / 4) (L / 2))
        (stageReps 24 ε L) _ ⌊M⌋₊ hcont
      have ht := stageReps_lt ε L
      have hsq : Real.sqrt (L / ε) * Real.sqrt (ε * L) = L := by
        rw [← Real.sqrt_mul (by positivity), show L / ε * (ε * L) = L ^ 2 by field_simp,
          Real.sqrt_sq hL0.le]
      have hsqpos : 0 < Real.sqrt (ε * L) := Real.sqrt_pos.2 (by positivity)
      have hmA : (0 : ℝ) ≤ (testAlg a g b c dec (lo + L / 4) (L / 2)).maxQueries := by positivity
      have hcost : (stageReps 24 ε L : ℝ) * (testAlg a g b c dec (lo + L / 4) (L / 2)).maxQueries ≤
          costH C2 ε L := by
        calc (stageReps 24 ε L : ℝ) * (testAlg a g b c dec (lo + L / 4) (L / 2)).maxQueries
            ≤ (432 * Real.sqrt (L / ε) + 1) * (C2 / (L / 2)) :=
              mul_le_mul ht.le hA hmA (by positivity)
          _ = costH C2 ε L := by
              have hs' : Real.sqrt (L / ε) = L / Real.sqrt (ε * L) := by
                rw [eq_div_iff hsqpos.ne']
                exact hsq
              unfold costH
              rw [hs']
              field_simp
              ring
      have hfl : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM0
      calc ((Alg.repeat (testAlg a g b c dec (lo + L / 4) (L / 2)) (stageReps 24 ε L) fun xs =>
            if farVote xs then searchAlg a g b c dec 24 ε f (lo + L / 2) hi
            else searchAlg a g b c dec 24 ε f lo (lo + 3 * L / 4)).maxQueries : ℝ)
          ≤ ((stageReps 24 ε L * (testAlg a g b c dec (lo + L / 4) (L / 2)).maxQueries +
              ⌊M⌋₊ : ℕ) : ℝ) := by exact_mod_cast hrep
        _ = (stageReps 24 ε L : ℝ) * (testAlg a g b c dec (lo + L / 4) (L / 2)).maxQueries +
              (⌊M⌋₊ : ℝ) := by push_cast; ring
        _ ≤ costH C2 ε L + M := add_le_add hcost hfl
        _ ≤ pot (costH C2 ε) ε L := by
            rw [hMdef, max_def]
            split_ifs <;> linarith

/-! ## Problem 3 -/

/-- `σ² = s² − μ²`, so `μ² ≤ s²` (KO (75)). -/
lemma variance_eq {p y : Qubits a → ℝ} (hp1 : ∑ ℓ, p ℓ = 1) :
    variance p y = secondMoment p y - mean p y ^ 2 := by
  have e : ∑ ℓ, p ℓ * (y ℓ - mean p y) ^ 2 =
      ∑ ℓ, p ℓ * y ℓ ^ 2 - 2 * mean p y * ∑ ℓ, p ℓ * y ℓ + mean p y ^ 2 * ∑ ℓ, p ℓ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  rw [variance, e, hp1, secondMoment, mean]
  ring

lemma variance_nonneg {p y : Qubits a → ℝ} (hp : ∀ ℓ, 0 ≤ p ℓ) : 0 ≤ variance p y :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg (hp ℓ) (sq_nonneg _)

lemma searchStages_spec {ε : ℝ} (hε : 0 < ε) :
    1 - (-1 : ℝ) ≤ ε * (4 / 3) ^ searchStages ε := by
  have hx : 0 < 2 / ε := by positivity
  have h1 : (2 / ε : ℝ) ≤ (4 / 3) ^ searchStages ε := by
    rw [← Real.rpow_natCast]
    calc (2 / ε : ℝ) = (4 / 3) ^ Real.logb (4 / 3) (2 / ε) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
      _ ≤ (4 / 3) ^ (searchStages ε : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [div_le_iff₀ hε] at h1
  linarith

/-- **KO Lemma 4.3 (Problem 3).** -/
theorem problem3 : Problem3 := by
  obtain ⟨C2, hC2, hT⟩ := testAlg_cost
  refine ⟨C2 * 6920, fun a g b c dec ε P Y p code hε hε1 hP hY hs => ⟨?_, ?_⟩⟩
  · have hU := boxes_unitary hP.choose_spec.1 hY.1
    have hp := hP.choose_spec.2.1
    have hp1 := hP.choose_spec.2.2.1
    have hμ2 : mean p (value dec code) ^ 2 ≤ 1 := by
      have := variance_nonneg (y := value dec code) hp
      rw [variance_eq hp1] at this
      linarith
    have hμ : |mean p (value dec code)| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact hμ2
    have hfail := search_fail hP hY dec hs hε (searchStages ε) (-1) 1 le_rfl le_rfl
      (by norm_num) (by linarith [neg_abs_le (mean p (value dec code))])
      (by linarith [le_abs_self (mean p (value dec code))]) (searchStages_spec hε)
    have hpot := pot_failH_le hε (1 - (-1))
    have hsum := probOf_add_not hU (fun x => |x - mean p (value dec code)| ≤ ε)
      (est3 a g b c dec 24 ε)
    have hmono := probOf_mono (U := boxes a g b c P Y)
      (fun x => ¬ |x - mean p (value dec code)| ≤ ε)
      (fun x => ε < |x - mean p (value dec code)|) (fun x hx => not_le.1 hx)
      (est3 a g b c dec 24 ε)
    unfold est3 at hsum hmono ⊢
    have h2 : (searchAlg a g b c dec 24 ε (searchStages ε) (-1) 1).probOf (boxes a g b c P Y)
        (fun x => ¬ |x - mean p (value dec code)| ≤ ε) ≤ 1 / 3 :=
      le_trans hmono (le_trans hfail hpot)
    have h3 : (searchAlg a g b c dec 24 ε (searchStages ε) (-1) 1).probOf (boxes a g b c P Y)
        (fun x => |x - mean p (value dec code)| ≤ ε) =
        1 - (searchAlg a g b c dec 24 ε (searchStages ε) (-1) 1).probOf (boxes a g b c P Y)
          (fun x => ¬ |x - mean p (value dec code)| ≤ ε) :=
      eq_sub_of_add_eq hsum
    rw [h3]
    linarith
  · have h := search_cost dec hε hC2 (hT a g b c dec) (searchStages ε) (-1) 1 (by norm_num)
      (by norm_num)
    exact le_trans h (pot_costH_le hC2 hε _)

end

end QCertBench.MEANSUBG
