import QCertBench.AE.Displays

/-!
# AE: BHMT Lemma 7 and Theorem 12, for every `M`

* `lemma7_gen`: the identity of BHMT's proof of Lemma 7 with `sin θ cos θ` for `√(a(1−a))`, which
  holds for all reals (issue AE-7).
* `error_of_dist`: an outcome within `k/M` of `θ/π` or of `1 − θ/π` on the circle has an output within
  the error bound of `sin²θ`. The nearest integer is removed because `sin²` has period `π`, and the
  second phase by `sin(π − x) = sin x`, so BHMT's symmetry step is not needed in this form; it is
  still stated (`Mirror`).
* `conclusion_core`: Theorem 11 for both phases gives the bounds for an equally weighted mixture. For
  `M ≤ 2` the event `k = 1` is everything (issue AE-3). For `k ≥ 2` the inequality is strict because
  BHMTPHASE's tail (`bad_sum_lt`, QPE's `tail_sum`) is strict (reading R6).
-/

namespace QCertBench.AE

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## Lemma 7 -/

lemma sin_add_sq_sub (θ e : ℝ) :
    Real.sin (θ + e) ^ 2 - Real.sin θ ^ 2 =
      Real.sin θ * Real.cos θ * Real.sin (2 * e) + (1 - 2 * Real.sin θ ^ 2) * Real.sin e ^ 2 := by
  rw [Real.sin_add, Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hSC := Real.sin_sq_add_cos_sq e
  linear_combination Real.sin θ ^ 2 * hSC + Real.sin e ^ 2 * hsc

/-- BHMT's Lemma 7, for all reals and with the signed error `e`. -/
lemma lemma7_gen (θ e : ℝ) :
    |Real.sin (θ + e) ^ 2 - Real.sin θ ^ 2| ≤
      2 * |e| * Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) + e ^ 2 := by
  have hsq : Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) = |Real.sin θ * Real.cos θ| := by
    have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      linarith
    rw [h1, ← mul_pow, Real.sqrt_sq_eq_abs]
  have hS : |Real.sin (2 * e)| ≤ 2 * |e| := by
    calc |Real.sin (2 * e)| ≤ |2 * e| := Real.abs_sin_le_abs
      _ = 2 * |e| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hS2 : Real.sin e ^ 2 ≤ e ^ 2 := by
    rw [← sq_abs (Real.sin e), ← sq_abs e]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have ha : |1 - 2 * Real.sin θ ^ 2| ≤ 1 := by
    have h0 := sq_nonneg (Real.sin θ)
    have h1 := Real.sin_sq_le_one θ
    rw [abs_le]
    constructor <;> linarith
  rw [sin_add_sq_sub, hsq]
  calc |Real.sin θ * Real.cos θ * Real.sin (2 * e) + (1 - 2 * Real.sin θ ^ 2) * Real.sin e ^ 2|
      ≤ |Real.sin θ * Real.cos θ * Real.sin (2 * e)| +
          |(1 - 2 * Real.sin θ ^ 2) * Real.sin e ^ 2| := abs_add_le _ _
    _ ≤ |Real.sin θ * Real.cos θ| * (2 * |e|) + 1 * e ^ 2 := by
        have t1 : |Real.sin θ * Real.cos θ * Real.sin (2 * e)| =
            |Real.sin θ * Real.cos θ| * |Real.sin (2 * e)| := abs_mul _ _
        have t2 : |(1 - 2 * Real.sin θ ^ 2) * Real.sin e ^ 2| =
            |1 - 2 * Real.sin θ ^ 2| * Real.sin e ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin e))]
        rw [t1, t2]
        have h1 := mul_le_mul_of_nonneg_left hS (abs_nonneg (Real.sin θ * Real.cos θ))
        have h2 := mul_le_mul ha hS2 (sq_nonneg _) zero_le_one
        linarith
    _ = 2 * |e| * |Real.sin θ * Real.cos θ| + e ^ 2 := by ring

theorem lemma7 : Lemma7 := by
  intro a a' θ θ' ε ha ha' _ _ _ _ h
  have hg := lemma7_gen θ (θ' - θ)
  rw [add_sub_cancel, ← ha, ← ha'] at hg
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) h
  have h1 : (θ' - θ) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs (θ' - θ)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (a * (1 - a)))
  nlinarith

/-! ## From the distance on the circle to the error of the output -/

variable {M : ℕ}

lemma sin_sq_sub_int (x : ℝ) (z : ℤ) : Real.sin (x - z * Real.pi) ^ 2 = Real.sin x ^ 2 := by
  have h : ((-1 : ℝ) ^ z) ^ 2 = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
    exact Even.neg_one_zpow ⟨z, by push_cast; ring⟩
  rw [Real.sin_sub_int_mul_pi, mul_pow, h, one_mul]

/-- An outcome within `k/M` of `θ/π` or `1 − θ/π` on the circle has an output within the error bound
of `sin²θ`. -/
lemma error_of_dist (hM : 0 < M) {θ ω : ℝ} (hω : ω = θ / Real.pi ∨ ω = 1 - θ / Real.pi) {y k : ℕ}
    (hd : BHMTPHASE.circleDist ((y : ℝ) / M) ω ≤ (k : ℝ) / M) :
    |estimate M y - Real.sin θ ^ 2| ≤ errorBound M k (Real.sin θ ^ 2) := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hπ := Real.pi_pos
  set r := ω - (y : ℝ) / M with hr
  set z : ℤ := round r with hz
  set e : ℝ := r - z with he
  have hed : |e| ≤ (k : ℝ) / M := hd
  have hy : Real.pi * ((y : ℝ) / M) = Real.pi * ω - Real.pi * e - z * Real.pi := by
    rw [he, hr]
    ring
  have hest : ∃ e' : ℝ, |e'| = Real.pi * |e| ∧ estimate M y = Real.sin (θ + e') ^ 2 := by
    rw [estimate, hy, sin_sq_sub_int]
    rcases hω with h | h
    · refine ⟨-(Real.pi * e), ?_, ?_⟩
      · rw [abs_neg, abs_mul, abs_of_pos hπ]
      · congr 2
        rw [h]
        field_simp
        ring
    · refine ⟨Real.pi * e, ?_, ?_⟩
      · rw [abs_mul, abs_of_pos hπ]
      · have : Real.pi * ω - Real.pi * e = Real.pi - (θ + Real.pi * e) := by
          rw [h]
          field_simp
          ring
        rw [this, Real.sin_pi_sub]
  obtain ⟨e', he', hest⟩ := hest
  rw [hest]
  refine (lemma7_gen θ e').trans ?_
  set w := Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have h1 : |e'| ≤ Real.pi * ((k : ℝ) / M) := by
    rw [he']
    exact mul_le_mul_of_nonneg_left hed hπ.le
  have h2 : e' ^ 2 ≤ (Real.pi * ((k : ℝ) / M)) ^ 2 := by
    rw [← sq_abs e']
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 := mul_le_mul_of_nonneg_right h1 hw0
  rw [errorBound]
  have e1 : 2 * Real.pi * k * (w / M) = 2 * (Real.pi * ((k : ℝ) / M) * w) := by ring
  have e2 : (k : ℝ) ^ 2 * (Real.pi ^ 2 / (M : ℝ) ^ 2) = (Real.pi * ((k : ℝ) / M)) ^ 2 := by
    rw [mul_pow, div_pow]
    ring
  rw [e1, e2]
  linarith

/-! ## Theorem 11 with a strict tail -/

/-- BHMT Theorem 11 for `k ≥ 2`, strictly: BHMTPHASE's `tail_claim` with its strict tail. -/
lemma strict_tail (hM : 0 < M) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω < 1) {k : ℕ} (hk : 2 ≤ k) :
    1 - 1 / (2 * ((k : ℝ) - 1)) <
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin M => BHMTPHASE.circleDist ((x : ℕ) / M) ω ≤ (k : ℝ) / M),
        BHMTPHASE.outcomeProb M ω x := by
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hpos : 0 < 1 / (2 * ((k : ℝ) - 1)) := by
    apply div_pos one_pos
    linarith
  by_cases hint : ∃ n : ℤ, (M : ℝ) * ω = n
  · obtain ⟨n, hn⟩ := hint
    have h := BHMTPHASE.one_le_sum_of_int hM h0 h1 n hn (c := (k : ℝ) / M) (by positivity)
    linarith
  · simp only [not_exists] at hint
    have hsum := BHMTPHASE.sum_outcomeProb hM ω
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin M => BHMTPHASE.circleDist ((x : ℕ) / M) ω ≤ (k : ℝ) / M)] at hsum
    have hbad := BHMTPHASE.bad_sum_lt hM hint (k := k) (by omega)
    have hcongr : ∑ x ∈ Finset.univ.filter
          (fun x : Fin M => ¬ BHMTPHASE.circleDist ((x : ℕ) / M) ω ≤ (k : ℝ) / M),
          BHMTPHASE.outcomeProb M ω x =
        ∑ x ∈ Finset.univ.filter
          (fun x : Fin M => (k : ℝ) / M < QPE.circDist (((x : ℕ) : ℝ) / M - ω)),
          BHMTPHASE.outcomeProb M ω x := by
      refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
      rw [not_le, BHMTPHASE.circleDist, ← BHMTPHASE.circDist_neg, neg_sub]
    have hle : 1 / (2 * (k : ℝ) - 1) ≤ 1 / (2 * ((k : ℝ) - 1)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith

/-- `8/π²` for every `M`, from the phase's Theorem 11 when `M > 2`. -/
lemma two_bound (hM2 : 2 < M) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω < 1) :
    8 / Real.pi ^ 2 ≤
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin M => BHMTPHASE.circleDist ((x : ℕ) / M) ω ≤ ((1 : ℕ) : ℝ) / M),
        BHMTPHASE.outcomeProb M ω x := by
  have h := (BHMTPHASE.theorem11 M ω (by omega) h0 h1).2.2.2.2 hM2
  rw [Nat.cast_one]
  exact h

/-! ## The conclusion for a mixture of two phases -/

lemma estimate_mem (M y : ℕ) : 0 ≤ estimate M y ∧ estimate M y ≤ 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

/-- A larger event has a larger probability. -/
lemma sum_mono_event {Y : Type} [Fintype Y] {P : Y → ℝ} (hP : ∀ y, 0 ≤ P y) {A B : Y → Prop}
    [DecidablePred A] [DecidablePred B] (h : ∀ y, A y → B y) :
    ∑ y ∈ Finset.univ.filter A, P y ≤ ∑ y ∈ Finset.univ.filter B, P y := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => hP y
  rw [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, h y hy.2⟩

lemma filter_sum_mix {Y : Type} [Fintype Y] {P P₁ P₂ : Y → ℝ}
    (hP : ∀ y, P y = 1 / 2 * P₁ y + 1 / 2 * P₂ y) (A : Y → Prop) [DecidablePred A] :
    ∑ y ∈ Finset.univ.filter A, P y =
      1 / 2 * ∑ y ∈ Finset.univ.filter A, P₁ y + 1 / 2 * ∑ y ∈ Finset.univ.filter A, P₂ y := by
  simp_rw [hP]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

lemma eight_div_le_one : 8 / Real.pi ^ 2 ≤ 1 := by
  have h3 := Real.pi_gt_three
  rw [div_le_one (by positivity)]
  nlinarith

/-- The bounds of Theorem 12 for an equally weighted mixture of `Prob(X = y)` at two phases in
`[0, 1)`, each of the form `θ/π` or `1 − θ/π` with `a = sin²θ`. -/
structure MixCore (M : ℕ) (a : ℝ) (P : Fin M → ℝ) : Prop where
  mix : ∃ θ ω₁ ω₂ : ℝ, a = Real.sin θ ^ 2 ∧ (0 ≤ ω₁ ∧ ω₁ < 1) ∧ (0 ≤ ω₂ ∧ ω₂ < 1) ∧
    (ω₁ = θ / Real.pi ∨ ω₁ = 1 - θ / Real.pi) ∧ (ω₂ = θ / Real.pi ∨ ω₂ = 1 - θ / Real.pi) ∧
    ∀ y, P y = 1 / 2 * BHMTPHASE.outcomeProb M ω₁ y + 1 / 2 * BHMTPHASE.outcomeProb M ω₂ y

lemma MixCore.nonneg {a : ℝ} {P : Fin M → ℝ} (h : MixCore M a P) (y : Fin M) : 0 ≤ P y := by
  obtain ⟨θ, ω₁, ω₂, -, -, -, -, -, hP⟩ := h.mix
  rw [hP]
  have h1 := BHMTPHASE.outcomeProb_nonneg ω₁ y
  have h2 := BHMTPHASE.outcomeProb_nonneg ω₂ y
  linarith

lemma MixCore.sum_one (hM : 0 < M) {a : ℝ} {P : Fin M → ℝ} (h : MixCore M a P) :
    ∑ y, P y = 1 := by
  obtain ⟨θ, ω₁, ω₂, -, -, -, -, -, hP⟩ := h.mix
  simp_rw [hP]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, BHMTPHASE.sum_outcomeProb hM,
    BHMTPHASE.sum_outcomeProb hM]
  norm_num

lemma MixCore.bound_one (hM : 0 < M) {a : ℝ} {P : Fin M → ℝ} (h : MixCore M a P) :
    8 / Real.pi ^ 2 ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin M => |estimate M y - a| ≤ errorBound M 1 a), P y := by
  have hnn := h.nonneg
  have hsum := h.sum_one hM
  obtain ⟨θ, ω₁, ω₂, ha, ⟨h10, h11⟩, ⟨h20, h21⟩, hω₁, hω₂, hP⟩ := h.mix
  by_cases hM2 : 2 < M
  · have hsub : ∀ ω : ℝ, (ω = θ / Real.pi ∨ ω = 1 - θ / Real.pi) → (0 ≤ ω ∧ ω < 1) →
        8 / Real.pi ^ 2 ≤ ∑ y ∈ Finset.univ.filter
          (fun y : Fin M => |estimate M y - a| ≤ errorBound M 1 a),
          BHMTPHASE.outcomeProb M ω y := by
      intro ω hω hr
      refine (two_bound hM2 hr.1 hr.2).trans (sum_mono_event
        (fun y => BHMTPHASE.outcomeProb_nonneg ω y) fun y hy => ?_)
      rw [ha]
      exact error_of_dist hM hω hy
    rw [filter_sum_mix hP]
    have h1 := hsub ω₁ hω₁ ⟨h10, h11⟩
    have h2 := hsub ω₂ hω₂ ⟨h20, h21⟩
    linarith
  · -- `M ≤ 2`: the event is everything (issue AE-3)
    have hMle : (M : ℝ) ≤ 2 := by exact_mod_cast (not_lt.1 hM2)
    have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
    have ha01 : 0 ≤ a ∧ a ≤ 1 := by
      rw [ha]
      exact ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
    have hall : ∀ y : Fin M, |estimate M y - a| ≤ errorBound M 1 a := by
      intro y
      have hy := estimate_mem M y
      have h1 : |estimate M y - a| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hy.1, hy.2, ha01.1, ha01.2]
      have h2 : 1 ≤ errorBound M 1 a := by
        rw [errorBound]
        have hπ := Real.pi_gt_three
        have hq : 0 ≤ Real.sqrt (a * (1 - a)) / M := by positivity
        have hfirst : 0 ≤ 2 * Real.pi * ((1 : ℕ) : ℝ) * (Real.sqrt (a * (1 - a)) / M) := by
          positivity
        have hsecond : 1 ≤ ((1 : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 / (M : ℝ) ^ 2) := by
          rw [Nat.cast_one, one_pow, one_mul, one_le_div (by positivity)]
          nlinarith
        linarith
      linarith
    rw [Finset.filter_true_of_mem fun y _ => hall y, hsum]
    exact eight_div_le_one

lemma MixCore.bound_k (hM : 0 < M) {a : ℝ} {P : Fin M → ℝ} (h : MixCore M a P) {k : ℕ}
    (hk : 2 ≤ k) :
    1 - 1 / (2 * ((k : ℝ) - 1)) <
      ∑ y ∈ Finset.univ.filter (fun y : Fin M => |estimate M y - a| ≤ errorBound M k a), P y := by
  obtain ⟨θ, ω₁, ω₂, ha, ⟨h10, h11⟩, ⟨h20, h21⟩, hω₁, hω₂, hP⟩ := h.mix
  have hsub : ∀ ω : ℝ, (ω = θ / Real.pi ∨ ω = 1 - θ / Real.pi) → (0 ≤ ω ∧ ω < 1) →
      1 - 1 / (2 * ((k : ℝ) - 1)) < ∑ y ∈ Finset.univ.filter
        (fun y : Fin M => |estimate M y - a| ≤ errorBound M k a),
        BHMTPHASE.outcomeProb M ω y := by
    intro ω hω hr
    refine lt_of_lt_of_le (strict_tail hM hr.1 hr.2 hk) (sum_mono_event
      (fun y => BHMTPHASE.outcomeProb_nonneg ω y) fun y hy => ?_)
    rw [ha]
    exact error_of_dist hM hω hy
  rw [filter_sum_mix hP]
  have h1 := hsub ω₁ hω₁ ⟨h10, h11⟩
  have h2 := hsub ω₂ hω₂ ⟨h20, h21⟩
  linarith

/-! ## Certainty -/

/-- If `Mω` is an integer and the label `Mω` has the output `v`, the output is `v` with certainty. -/
lemma certain_of_int (hM : 0 < M) {ω v : ℝ} (h0 : 0 ≤ ω) (h1 : ω < 1) (n : ℤ)
    (hn : (M : ℝ) * ω = n) (hv : ∀ x : Fin M, ((x : ℕ) : ℝ) = M * ω → estimate M x = v) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin M => estimate M y = v), BHMTPHASE.outcomeProb M ω y = 1 := by
  obtain ⟨x, hx, -, hP⟩ := BHMTPHASE.integer_case hM h0 h1 n hn
  apply le_antisymm
  · rw [← BHMTPHASE.sum_outcomeProb hM ω]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun y _ _ => BHMTPHASE.outcomeProb_nonneg ω y
  · rw [← hP]
    exact Finset.single_le_sum (fun y _ => BHMTPHASE.outcomeProb_nonneg ω y)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv x hx⟩)

/-! ## Theorem 12 -/

/-- The phase of `Est_Amp`'s mixture when `a = 0` or `a = 1`, or `0 < a < 1`. -/
lemma mixCore_estAmp {n : ℕ} {U : Op n} {χ : Qubits n → Fin 2}
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (M : ℕ) [NeZero M] :
    MixCore M (AA.goodProb χ (act U (ket 0))) (estAmpProb M U χ) := by
  have hπ := Real.pi_pos
  set a := AA.goodProb χ (act U (ket 0)) with ha
  have ha0 : 0 ≤ a := AA.goodProb_nonneg χ _
  have ha1 : a ≤ 1 := goodProb_le_one χ _ (AA.norm_act_ket_zero hU)
  obtain ⟨hdeg0, hdeg1⟩ := degenerate n U χ hU
  rcases eq_or_lt_of_le ha0 with h0 | h0
  · -- `a = 0`
    refine ⟨⟨0, 0, 0, ?_, ⟨le_rfl, one_pos⟩, ⟨le_rfl, one_pos⟩, Or.inl ?_, Or.inl ?_, fun y => ?_⟩⟩
    · rw [Real.sin_zero, ← h0]
      norm_num
    · simp
    · simp
    · rw [((hdeg0 h0.symm).2 M).2 y]
      ring
  rcases eq_or_lt_of_le ha1 with h1 | h1
  · -- `a = 1`
    refine ⟨⟨Real.pi / 2, 1 / 2, 1 / 2, ?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      Or.inl ?_, Or.inl ?_, fun y => ?_⟩⟩
    · rw [Real.sin_pi_div_two, h1]
      norm_num
    · field_simp
    · field_simp
    · rw [((hdeg1 h1).2 M).2 y]
      ring
  · -- `0 < a < 1`
    have hsq : (0 : ℝ) ≤ Real.sqrt a := Real.sqrt_nonneg a
    have hsq1 : Real.sqrt a ≤ 1 := Real.sqrt_le_iff.2 ⟨by norm_num, by simpa using ha1⟩
    set θ := Real.arcsin (Real.sqrt a) with hθ
    have hθ0 : 0 < θ := Real.arcsin_pos.2 (Real.sqrt_pos.2 h0)
    have hθ2 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hsin : Real.sin θ ^ 2 = a := by
      rw [hθ, Real.sin_arcsin (by linarith) hsq1, Real.sq_sqrt ha0]
    refine ⟨⟨θ, θ / Real.pi, 1 - θ / Real.pi, hsin.symm, ?_, ?_, Or.inl rfl, Or.inr rfl,
      (proofDisplays n U χ hU h0 h1 θ hsin hθ0.le hθ2 M).2.2⟩⟩
    · have : θ / Real.pi ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]
        linarith
      exact ⟨by positivity, by linarith⟩
    · have h3 : θ / Real.pi ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]
        linarith
      have h4 : 0 < θ / Real.pi := by positivity
      exact ⟨by linarith, by linarith⟩

theorem theorem12 : Theorem12 := by
  intro n U χ hU M _
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hc := mixCore_estAmp (χ := χ) hU M
  obtain ⟨hdeg0, hdeg1⟩ := degenerate n U χ hU
  refine ⟨hc.nonneg, hc.sum_one hM, fun y => estimate_mem M y, hc.bound_one hM,
    fun k hk => hc.bound_k hM hk, fun ha => ?_, fun ha hev => ?_⟩
  · simp_rw [((hdeg0 ha).2 M).2]
    refine certain_of_int hM le_rfl one_pos 0 (by simp) fun x hx => ?_
    have hx0 : ((x : ℕ) : ℝ) = 0 := by
      rw [hx]
      ring
    rw [estimate, hx0]
    simp
  · simp_rw [((hdeg1 ha).2 M).2]
    obtain ⟨j, hj⟩ := hev
    have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine certain_of_int hM (by norm_num) (by norm_num) j ?_ fun x hx => ?_
    · rw [hj]
      push_cast
      ring
    · have hxM : ((x : ℕ) : ℝ) / M = 1 / 2 := by
        rw [hx]
        field_simp
      rw [estimate, hxM]
      have : Real.pi * (1 / 2) = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two]
      norm_num

/-! ## Moving the conclusion to other labels -/

/-- Theorem 12's conclusion through a bijection of the outcomes that keeps the integer labels. -/
lemma conclusion_transfer {Y : Type} [Fintype Y] {M : ℕ} {a : ℝ} {P : Fin M → ℝ} (e : Y ≃ Fin M)
    {lab : Y → ℕ} (hlab : ∀ y, lab y = (e y : ℕ)) {P' : Y → ℝ} (hP : ∀ y, P' y = P (e y))
    (h : Theorem12Conclusion M (fun y : Fin M => (y : ℕ)) a P) :
    Theorem12Conclusion M lab a P' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun y => ?_, ?_, fun y => ?_, ?_, fun k hk => ?_, fun ha => ?_, fun ha hev => ?_⟩
  · rw [hP]
    exact h1 _
  · simp_rw [hP]
    rw [e.sum_comp]
    exact h2
  · rw [hlab]
    exact h3 _
  · refine h4.trans (le_of_eq ?_)
    symm
    refine Finset.sum_equiv e (fun y => ?_) fun y _ => hP y
    simp [hlab]
  · refine (h5 k hk).trans_le (le_of_eq ?_)
    symm
    refine Finset.sum_equiv e (fun y => ?_) fun y _ => hP y
    simp [hlab]
  · refine Eq.trans ?_ (h6 ha)
    refine Finset.sum_equiv e (fun y => ?_) fun y _ => hP y
    simp [hlab]
  · refine Eq.trans ?_ (h7 ha hev)
    refine Finset.sum_equiv e (fun y => ?_) fun y _ => hP y
    simp [hlab]

end

end QCertBench.AE
