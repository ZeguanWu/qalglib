import QCertBench.MEANBOUNDED.Theorem3

/-!
# MEANBOUNDED: Montanaro's Lemma 4 (`MeanL2`)

* The pieces (`pc j v`, Algorithm 2's decodings at the value `v`): their values lie in `[0, 1]`; they
  and the tail `v·1{v ≥ 2^k}` add up to `v` (`decomp`, by telescoping `v·1{v < 2^i}`); their squares add
  up to at most `v²` (`sum_piece_sq_le`); `pc (i+1) v ≤ 2·piece²/4^{i+1}` and the tail is at most
  `v²/2^k`.
* `l2_error`: if every piece's estimate is within Theorem 3's bound, Algorithm 2's output is within
  `ε(‖v‖₂ + 1)²` (Montanaro's proof of Lemma 4: the decomposition, the triangle inequality, the tail
  bound, Cauchy–Schwarz, and `D = 2π² + 8`).
* `l2_cost`: the cost bounds for `ε ≤ 1/100`.
* `meanL2 : MeanL2`.
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix MeasureTheory ProbabilityTheory

noncomputable section

/-! ## The pieces at a value -/

/-- Algorithm 2's decoding of piece `j` at the value `v`. -/
def pc (j : ℕ) (v : ℝ) : ℝ :=
  if j = 0 then piece 0 1 v else piece (2 ^ (j - 1)) (2 ^ j) v / 2 ^ j

lemma l2Dec_eq {b : ℕ} (f : Qubits b → ℝ) (j : ℕ) (y : Qubits b) : l2Dec f j y = pc j (f y) :=
  rfl

/-- `1{v < x}`. -/
def ind (x v : ℝ) : ℝ :=
  if v < x then 1 else 0

lemma ind_nonneg (x v : ℝ) : 0 ≤ ind x v := by
  unfold ind
  split_ifs <;> norm_num

lemma ind_le_one (x v : ℝ) : ind x v ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

lemma piece_eq {x y v : ℝ} (hxy : x ≤ y) : piece x y v = v * (ind y v - ind x v) := by
  unfold piece ind
  by_cases h1 : v < x
  · have h2 : v < y := lt_of_lt_of_le h1 hxy
    simp [h1, h2, not_le.2 h1]
  · by_cases h2 : v < y
    · simp [h1, h2, not_lt.1 h1]
    · simp [h1, h2]

lemma piece_sq {x y v : ℝ} (hxy : x ≤ y) : piece x y v ^ 2 = v ^ 2 * (ind y v - ind x v) := by
  unfold piece ind
  by_cases h1 : v < x
  · have h2 : v < y := lt_of_lt_of_le h1 hxy
    simp [h1, h2, not_le.2 h1]
  · by_cases h2 : v < y
    · simp [h1, h2, not_lt.1 h1]
    · simp [h1, h2]

lemma pc_nonneg (j : ℕ) (v : ℝ) : 0 ≤ pc j v := by
  unfold pc piece
  split_ifs with h0 h1 h2
  · exact h1.1
  · rfl
  · have : (0 : ℝ) < 2 ^ (j - 1) := by positivity
    exact div_nonneg (by linarith [h2.1]) (by positivity)
  · simp

lemma pc_le_one (j : ℕ) (v : ℝ) : pc j v ≤ 1 := by
  unfold pc piece
  split_ifs with h0 h1 h2
  · exact h1.2.le
  · norm_num
  · rw [div_le_one (by positivity)]
    exact h2.2.le
  · simp

/-- **The decomposition** `v = ∑_j 2^j pc_j(v) + v·1{v ≥ 2^k}` for `v ≥ 0`. -/
lemma decomp (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    ∑ j : Fin (k + 1), (2 : ℝ) ^ (j : ℕ) * pc j v + v * (1 - ind (2 ^ k) v) = v := by
  rw [Fin.sum_univ_succ]
  have h0 : (2 : ℝ) ^ ((0 : Fin (k + 1)) : ℕ) * pc (0 : Fin (k + 1)) v = v * (ind 1 v - ind 0 v) := by
    simp [pc, piece_eq (zero_le_one' ℝ)]
  have hs : ∀ i : Fin k, (2 : ℝ) ^ ((i.succ : Fin (k + 1)) : ℕ) * pc (i.succ : Fin (k + 1)) v =
      v * ind (2 ^ ((i : ℕ) + 1)) v - v * ind (2 ^ (i : ℕ)) v := by
    intro i
    have hpos : (0 : ℝ) < 2 ^ ((i : ℕ) + 1) := by positivity
    simp only [Fin.val_succ, pc, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [mul_div_cancel₀ _ hpos.ne', piece_eq (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))]
    ring
  rw [h0, Finset.sum_congr rfl fun i _ => hs i, Fin.sum_univ_eq_sum_range
    (fun i => v * ind (2 ^ (i + 1)) v - v * ind (2 ^ i) v) k,
    Finset.sum_range_sub (fun i => v * ind (2 ^ i) v) k]
  have hi0 : ind 0 v = 0 := by
    unfold ind
    rw [ite_eq_right (not_lt.2 hv)]
  rw [hi0, pow_zero]
  ring

/-- The squares of the pieces `j ≥ 1` add up to at most `v²`. -/
lemma sum_piece_sq_le (k : ℕ) (v : ℝ) :
    ∑ i ∈ Finset.range k, piece (2 ^ i) (2 ^ (i + 1)) v ^ 2 ≤ v ^ 2 := by
  have hs : ∀ i ∈ Finset.range k, piece (2 ^ i) (2 ^ (i + 1)) v ^ 2 =
      v ^ 2 * ind (2 ^ (i + 1)) v - v ^ 2 * ind (2 ^ i) v := by
    intro i _
    rw [piece_sq (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))]
    ring
  rw [Finset.sum_congr rfl hs, Finset.sum_range_sub (fun i => v ^ 2 * ind (2 ^ i) v) k]
  have h1 := ind_le_one (2 ^ k) v
  have h2 := ind_nonneg (2 ^ 0) v
  nlinarith [sq_nonneg v]

/-- `pc_{i+1}(v) ≤ 2·piece²/4^{i+1}`. -/
lemma pc_succ_le (i : ℕ) (v : ℝ) :
    pc (i + 1) v ≤ 2 * piece (2 ^ i) (2 ^ (i + 1)) v ^ 2 / 4 ^ (i + 1) := by
  unfold pc
  rw [ite_eq_right (Nat.add_one_ne_zero i), Nat.add_sub_cancel]
  unfold piece
  have h4 : (4 : ℝ) ^ (i + 1) = 2 ^ (i + 1) * 2 ^ (i + 1) := by
    rw [← mul_pow]
    norm_num
  have hpos : (0 : ℝ) < 2 ^ (i + 1) := by positivity
  split_ifs with h
  · rw [h4, div_le_div_iff₀ hpos (by positivity)]
    have hv : (2 : ℝ) ^ i ≤ v := h.1
    have h2 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    have hpi : (0 : ℝ) < 2 ^ i := by positivity
    rw [h2]
    have h3 : 0 ≤ (2 * 2 ^ i) * v * (v - 2 ^ i) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    nlinarith [h3]
  · simp

/-- The tail `v·1{v ≥ 2^k}` is at most `v²/2^k`. -/
lemma tail_le (k : ℕ) {v : ℝ} (hv : 0 ≤ v) : v * (1 - ind (2 ^ k) v) ≤ v ^ 2 / 2 ^ k := by
  unfold ind
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  split_ifs with h
  · rw [sub_self, mul_zero]
    positivity
  · rw [sub_zero, mul_one, le_div_iff₀ hpos]
    nlinarith [not_lt.1 h]

/-! ## The error of Algorithm 2 -/

/-- The constant `D` of Algorithm 2: `2π² + 8`. -/
def dconst : ℝ :=
  2 * Real.pi ^ 2 + 8

lemma dconst_pos : 0 < dconst := by
  unfold dconst
  positivity

lemma logb_gt_one {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : 1 < Real.logb 2 (1 / ε) := by
  have h : (2 : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε]
    linarith
  have := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) h
  rwa [Real.logb_self_eq_one (by norm_num)] at this

lemma two_pow_l2k {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    1 / ε ≤ (2 : ℝ) ^ l2k ε ∧ (2 : ℝ) ^ l2k ε ≤ 2 / ε := by
  have hL := logb_gt_one hε hε2
  have hb : (2 : ℝ) ^ Real.logb 2 (1 / ε) = 1 / ε := Real.rpow_logb (by norm_num) (by norm_num)
    (by positivity)
  have hk1 : Real.logb 2 (1 / ε) ≤ l2k ε := Nat.le_ceil _
  have hk2 : (l2k ε : ℝ) < Real.logb 2 (1 / ε) + 1 := Nat.ceil_lt_add_one (by linarith)
  constructor
  · rw [← hb, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk1
  · have : (2 : ℝ) ^ (l2k ε : ℝ) ≤ 2 ^ (Real.logb 2 (1 / ε) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hk2.le
    rw [Real.rpow_add (by norm_num), hb, Real.rpow_one, Real.rpow_natCast,
      show (1 : ℝ) / ε * 2 = 2 / ε by ring] at this
    exact this

lemma l2k_le {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : (l2k ε : ℝ) ≤ 2 * Real.logb 2 (1 / ε) := by
  have hL := logb_gt_one hε hε2
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.logb 2 (1 / ε))
  unfold l2k
  linarith

lemma l2k_pos {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : 1 ≤ l2k ε := by
  have hL := logb_gt_one hε hε2
  have : (1 : ℝ) ≤ l2k ε := le_trans hL.le (Nat.le_ceil _)
  exact_mod_cast this

lemma l2t_ge {D ε : ℝ} : D * Real.sqrt (Real.logb 2 (1 / ε)) / ε ≤ l2t D ε :=
  Nat.le_ceil _

lemma l2t_pos {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) : 1 ≤ l2t dconst ε := by
  have hL := logb_gt_one hε hε2
  have h1 : 0 < dconst * Real.sqrt (Real.logb 2 (1 / ε)) / ε := by
    have := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < Real.logb 2 (1 / ε))
    have := dconst_pos
    positivity
  have h2 : (0 : ℝ) < l2t dconst ε := lt_of_lt_of_le h1 l2t_ge
  exact_mod_cast h2

/-- The mean of `v ≥ 0` as the pieces' means plus the tail. -/
lemma mean_decomp {a : ℕ} (p v : Qubits a → ℝ) (hv : ∀ ℓ, 0 ≤ v ℓ) (k : ℕ) :
    mean p v = ∑ j : Fin (k + 1), (2 : ℝ) ^ (j : ℕ) * mean p (fun ℓ => pc j (v ℓ)) +
      ∑ ℓ, p ℓ * (v ℓ * (1 - ind (2 ^ k) (v ℓ))) := by
  unfold mean
  have : ∀ ℓ, p ℓ * v ℓ = ∑ j : Fin (k + 1), (2 : ℝ) ^ (j : ℕ) * (p ℓ * pc j (v ℓ)) +
      p ℓ * (v ℓ * (1 - ind (2 ^ k) (v ℓ))) := by
    intro ℓ
    conv_lhs => rw [← decomp k (hv ℓ)]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

/-- The tail's mean is at most `ε‖v‖₂²`. -/
lemma tail_mean_le {a : ℕ} (p v : Qubits a → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hv : ∀ ℓ, 0 ≤ v ℓ) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∑ ℓ, p ℓ * (v ℓ * (1 - ind (2 ^ l2k ε) (v ℓ))) ≤ ε * secondMoment p v := by
  have hS0 : 0 ≤ secondMoment p v := Finset.sum_nonneg fun ℓ _ => mul_nonneg (hp0 ℓ) (sq_nonneg _)
  have h2k := two_pow_l2k hε hε2
  have h1 : ∑ ℓ, p ℓ * (v ℓ * (1 - ind (2 ^ l2k ε) (v ℓ))) ≤ secondMoment p v / 2 ^ l2k ε := by
    rw [secondMoment, Finset.sum_div]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tail_le _ (hv ℓ)) (hp0 ℓ)
  have h3 : 1 ≤ ε * 2 ^ l2k ε := by
    have := h2k.1
    rw [div_le_iff₀ hε] at this
    linarith
  have h2 : secondMoment p v / 2 ^ l2k ε ≤ ε * secondMoment p v := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- `∑_j 2^j √E_j ≤ 1 + √(2k‖v‖₂²)` (`E_j ≤ 2s_j/4^j`, Cauchy–Schwarz, `∑ s_j ≤ ‖v‖₂²`). -/
lemma sum_sqrt_le {a : ℕ} (p v : Qubits a → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∑ ℓ, p ℓ = 1) (k : ℕ) :
    ∑ j : Fin (k + 1), (2 : ℝ) ^ (j : ℕ) * Real.sqrt (mean p (fun ℓ => pc j (v ℓ))) ≤
      1 + Real.sqrt (k * (2 * secondMoment p v)) := by
  set s : ℕ → ℝ := fun i => ∑ ℓ, p ℓ * piece (2 ^ i) (2 ^ (i + 1)) (v ℓ) ^ 2 with hsdef
  have hs0 : ∀ i, 0 ≤ s i := fun i => Finset.sum_nonneg fun ℓ _ => mul_nonneg (hp0 ℓ) (sq_nonneg _)
  have hsS : ∑ i ∈ Finset.range k, s i ≤ secondMoment p v := by
    rw [hsdef, Finset.sum_comm, secondMoment]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_piece_sq_le k (v ℓ)) (hp0 ℓ)
  have hEs : ∀ i, mean p (fun ℓ => pc (i + 1) (v ℓ)) ≤ 2 * s i / 4 ^ (i + 1) := by
    intro i
    simp only [mean, hsdef]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    calc p ℓ * pc (i + 1) (v ℓ) ≤ p ℓ * (2 * piece (2 ^ i) (2 ^ (i + 1)) (v ℓ) ^ 2 / 4 ^ (i + 1)) :=
          mul_le_mul_of_nonneg_left (pc_succ_le i (v ℓ)) (hp0 ℓ)
      _ = 2 * (p ℓ * piece (2 ^ i) (2 ^ (i + 1)) (v ℓ) ^ 2) / 4 ^ (i + 1) := by ring
  have hsqrtE : ∀ i, (2 : ℝ) ^ (i + 1) * Real.sqrt (mean p (fun ℓ => pc (i + 1) (v ℓ))) ≤
      Real.sqrt (2 * s i) := by
    intro i
    have h4 : (4 : ℝ) ^ (i + 1) = (2 ^ (i + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hpos : (0 : ℝ) < 2 ^ (i + 1) := by positivity
    calc (2 : ℝ) ^ (i + 1) * Real.sqrt (mean p (fun ℓ => pc (i + 1) (v ℓ)))
        ≤ (2 : ℝ) ^ (i + 1) * Real.sqrt (2 * s i / 4 ^ (i + 1)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEs i)) hpos.le
      _ = Real.sqrt (2 * s i) := by
          rw [h4, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hpos.le, mul_div_cancel₀ _ hpos.ne']
  have hCS : ∑ i ∈ Finset.range k, Real.sqrt (2 * s i) ≤ Real.sqrt (k * (2 * secondMoment p v)) := by
    apply Real.le_sqrt_of_sq_le
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ => (1 : ℝ))
      (fun i => Real.sqrt (2 * s i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
    have h2 : ∑ i ∈ Finset.range k, Real.sqrt (2 * s i) ^ 2 ≤ 2 * secondMoment p v := by
      rw [Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by linarith [hs0 i] : (0 : ℝ) ≤ 2 * s i),
        ← Finset.mul_sum]
      linarith
    calc (∑ i ∈ Finset.range k, Real.sqrt (2 * s i)) ^ 2
        ≤ k * ∑ i ∈ Finset.range k, Real.sqrt (2 * s i) ^ 2 := this
      _ ≤ k * (2 * secondMoment p v) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hE0le : mean p (fun ℓ => pc 0 (v ℓ)) ≤ 1 := by
    simp only [mean]
    calc ∑ ℓ, p ℓ * pc 0 (v ℓ) ≤ ∑ ℓ, p ℓ * 1 :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pc_le_one 0 _) (hp0 ℓ)
      _ = 1 := by simp [hp1]
  rw [Fin.sum_univ_succ]
  have h0 : (2 : ℝ) ^ ((0 : Fin (k + 1)) : ℕ) *
      Real.sqrt (mean p (fun ℓ => pc ((0 : Fin (k + 1)) : ℕ) (v ℓ))) ≤ 1 := by
    simp only [Fin.val_zero, pow_zero, one_mul]
    exact Real.sqrt_le_one.mpr hE0le
  have h1 : ∑ i : Fin k, (2 : ℝ) ^ ((i.succ : Fin (k + 1)) : ℕ) *
      Real.sqrt (mean p (fun ℓ => pc ((i.succ : Fin (k + 1)) : ℕ) (v ℓ))) ≤
        ∑ i ∈ Finset.range k, Real.sqrt (2 * s i) := by
    calc ∑ i : Fin k, (2 : ℝ) ^ ((i.succ : Fin (k + 1)) : ℕ) *
          Real.sqrt (mean p (fun ℓ => pc ((i.succ : Fin (k + 1)) : ℕ) (v ℓ)))
        ≤ ∑ i : Fin k, Real.sqrt (2 * s i) :=
          Finset.sum_le_sum fun i _ => by simpa only [Fin.val_succ] using hsqrtE i
      _ = ∑ i ∈ Finset.range k, Real.sqrt (2 * s i) :=
          Fin.sum_univ_eq_sum_range (fun i => Real.sqrt (2 * s i)) k
  linarith

lemma geom_two (k : ℕ) : ∑ j : Fin (k + 1), (2 : ℝ) ^ (j : ℕ) ≤ 2 ^ (k + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ j) (k + 1), geom_sum_eq (by norm_num)]
  norm_num

/-- The final arithmetic of Lemma 4's proof, with `t ≥ D√L/ε`, `k ≤ 2L`, `P ≤ 4/ε`, `L > 1` and
`D = 2π² + 8`. -/
lemma l2_arith {ε S L k t : ℝ} (hε : 0 < ε) (hS : 0 ≤ S) (hL : 1 < L) (hk : k ≤ 2 * L)
    {P : ℝ} (hP4 : P ≤ 4 / ε) (ht : dconst * Real.sqrt L / ε ≤ t) :
    Real.pi ^ 2 * ((1 + Real.sqrt (k * (2 * S))) / t + P / t ^ 2) ≤
      ε * (1 + 2 * Real.sqrt S + S) - ε * S := by
  have hCpos : 0 < Real.pi ^ 2 := by positivity
  have hD : dconst = 2 * Real.pi ^ 2 + 8 := rfl
  have hDpos : 0 < dconst := dconst_pos
  have hsL : 1 ≤ Real.sqrt L := Real.one_le_sqrt.2 hL.le
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ht' : dconst * Real.sqrt L ≤ t * ε := by rwa [div_le_iff₀ hε] at ht
  have hinv : 1 / t ≤ ε / dconst := by
    rw [div_le_div_iff₀ htpos hDpos]
    nlinarith
  have hinvL : Real.sqrt L / t ≤ ε / dconst := by
    rw [div_le_div_iff₀ htpos hDpos]
    linarith
  have hsk : Real.sqrt (k * (2 * S)) ≤ 2 * Real.sqrt L * Real.sqrt S := by
    calc Real.sqrt (k * (2 * S)) ≤ Real.sqrt (4 * L * S) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt L * Real.sqrt S := by
          rw [Real.sqrt_mul' _ hS, Real.sqrt_mul' _ (by linarith),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  have hA : (1 + Real.sqrt (k * (2 * S))) / t ≤ ε / dconst + 2 * Real.sqrt S * (ε / dconst) := by
    calc (1 + Real.sqrt (k * (2 * S))) / t ≤ (1 + 2 * Real.sqrt L * Real.sqrt S) / t := by gcongr
      _ = 1 / t + 2 * Real.sqrt S * (Real.sqrt L / t) := by ring
      _ ≤ ε / dconst + 2 * Real.sqrt S * (ε / dconst) := by gcongr
  have hB : P / t ^ 2 ≤ 4 * ε / dconst ^ 2 := by
    have h1 : 1 / t ^ 2 ≤ (ε / dconst) ^ 2 := by
      rw [show (1 : ℝ) / t ^ 2 = (1 / t) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) hinv 2
    calc P / t ^ 2 = P * (1 / t ^ 2) := by ring
      _ ≤ (4 / ε) * (ε / dconst) ^ 2 := mul_le_mul hP4 h1 (by positivity) (by positivity)
      _ = 4 * ε / dconst ^ 2 := by field_simp
  have hCD : Real.pi ^ 2 / dconst ≤ 1 / 2 := by
    rw [div_le_iff₀ hDpos, hD]
    linarith
  have hCD2 : 4 * Real.pi ^ 2 / dconst ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity), hD]
    nlinarith
  have e1 : Real.pi ^ 2 * (ε / dconst) = ε * (Real.pi ^ 2 / dconst) := by ring
  have e2 : Real.pi ^ 2 * (4 * ε / dconst ^ 2) = ε * (4 * Real.pi ^ 2 / dconst ^ 2) := by ring
  have hmain : Real.pi ^ 2 * ((1 + Real.sqrt (k * (2 * S))) / t + P / t ^ 2) ≤
      Real.pi ^ 2 * (ε / dconst + 2 * Real.sqrt S * (ε / dconst) + 4 * ε / dconst ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hCpos.le
    linarith
  have heq : Real.pi ^ 2 * (ε / dconst + 2 * Real.sqrt S * (ε / dconst) + 4 * ε / dconst ^ 2) =
      ε * (Real.pi ^ 2 / dconst) + 2 * Real.sqrt S * (ε * (Real.pi ^ 2 / dconst)) +
        ε * (4 * Real.pi ^ 2 / dconst ^ 2) := by
    rw [mul_add, mul_add, e2]
    ring
  have h1 : ε * (Real.pi ^ 2 / dconst) ≤ ε * (1 / 2) := mul_le_mul_of_nonneg_left hCD hε.le
  have h2 : 2 * Real.sqrt S * (ε * (Real.pi ^ 2 / dconst)) ≤ 2 * Real.sqrt S * (ε * (1 / 2)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : ε * (4 * Real.pi ^ 2 / dconst ^ 2) ≤ ε * (1 / 4) := mul_le_mul_of_nonneg_left hCD2 hε.le
  have h4 : 0 ≤ ε * Real.sqrt S := mul_nonneg hε.le hsq
  nlinarith

/-- **The deterministic part of Lemma 4.** If each piece's estimate `μ j` is within Theorem 3's bound
`π²(√E_j/t₀ + 1/t₀²)` of the piece's mean `E_j`, then `|∑_j 2^j μ_j − 𝔼[v]| ≤ ε(‖v‖₂ + 1)²`. -/
theorem l2_error {a : ℕ} (p v : Qubits a → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∑ ℓ, p ℓ = 1)
    (hv : ∀ ℓ, 0 ≤ v ℓ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (μ : Fin (l2k ε + 1) → ℝ)
    (hμ : ∀ j : Fin (l2k ε + 1), |μ j - mean p (fun ℓ => pc j (v ℓ))| ≤
      Real.pi ^ 2 * (Real.sqrt (mean p (fun ℓ => pc j (v ℓ))) / l2t dconst ε +
        1 / (l2t dconst ε : ℝ) ^ 2)) :
    |l2Out μ - mean p v| ≤ ε * (Real.sqrt (secondMoment p v) + 1) ^ 2 := by
  have hS0 : 0 ≤ secondMoment p v := Finset.sum_nonneg fun ℓ _ => mul_nonneg (hp0 ℓ) (sq_nonneg _)
  have hT0 : 0 ≤ ∑ ℓ, p ℓ * (v ℓ * (1 - ind (2 ^ l2k ε) (v ℓ))) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (hp0 ℓ)
      (mul_nonneg (hv ℓ) (by linarith [ind_le_one (2 ^ l2k ε) (v ℓ)]))
  have hsplit : l2Out μ - mean p v = ∑ j : Fin (l2k ε + 1), (2 : ℝ) ^ (j : ℕ) *
      (μ j - mean p (fun ℓ => pc j (v ℓ))) - ∑ ℓ, p ℓ * (v ℓ * (1 - ind (2 ^ l2k ε) (v ℓ))) := by
    rw [mean_decomp p v hv (l2k ε), l2Out]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hsum : |∑ j : Fin (l2k ε + 1), (2 : ℝ) ^ (j : ℕ) * (μ j - mean p (fun ℓ => pc j (v ℓ)))| ≤
      ∑ j : Fin (l2k ε + 1), (2 : ℝ) ^ (j : ℕ) * |μ j - mean p (fun ℓ => pc j (v ℓ))| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul, abs_of_pos (by positivity)]
  have htri : |l2Out μ - mean p v| ≤ ∑ j : Fin (l2k ε + 1), (2 : ℝ) ^ (j : ℕ) *
      |μ j - mean p (fun ℓ => pc j (v ℓ))| + ∑ ℓ, p ℓ * (v ℓ * (1 - ind (2 ^ l2k ε) (v ℓ))) := by
    rw [hsplit]
    have := abs_sub (∑ j : Fin (l2k ε + 1), (2 : ℝ) ^ (j : ℕ) * (μ j - mean p (fun ℓ => pc j (v ℓ))))
      (∑ ℓ, p ℓ * (v ℓ * (1 - ind (2 ^ l2k ε) (v ℓ))))
    rw [abs_of_nonneg hT0] at this
    linarith
  have hbound : ∑ j : Fin (l2k ε + 1), (2 : ℝ) ^ (j : ℕ) * |μ j - mean p (fun ℓ => pc j (v ℓ))| ≤
      Real.pi ^ 2 * ((1 + Real.sqrt (l2k ε * (2 * secondMoment p v))) / l2t dconst ε +
        2 ^ (l2k ε + 1) / (l2t dconst ε : ℝ) ^ 2) := by
    have htpos : (0 : ℝ) < l2t dconst ε := by exact_mod_cast l2t_pos hε hε2
    calc ∑ j : Fin (l2k ε + 1), (2 : ℝ) ^ (j : ℕ) * |μ j - mean p (fun ℓ => pc j (v ℓ))|
        ≤ ∑ j : Fin (l2k ε + 1), (2 : ℝ) ^ (j : ℕ) * (Real.pi ^ 2 *
            (Real.sqrt (mean p (fun ℓ => pc j (v ℓ))) / l2t dconst ε + 1 / (l2t dconst ε : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hμ j) (by positivity)
      _ = Real.pi ^ 2 * ((∑ j : Fin (l2k ε + 1), (2 : ℝ) ^ (j : ℕ) *
            Real.sqrt (mean p (fun ℓ => pc j (v ℓ)))) / l2t dconst ε +
            (∑ j : Fin (l2k ε + 1), (2 : ℝ) ^ (j : ℕ)) / (l2t dconst ε : ℝ) ^ 2) := by
          rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ ≤ _ := by
          have h1 := sum_sqrt_le p v hp0 hp1 (l2k ε)
          have h2 := geom_two (l2k ε)
          gcongr
  have h2k := two_pow_l2k hε hε2
  have hP4 : (2 : ℝ) ^ (l2k ε + 1) ≤ 4 / ε := by
    rw [pow_succ, show (4 : ℝ) / ε = 2 / ε * 2 by ring]
    exact mul_le_mul_of_nonneg_right h2k.2 (by norm_num)
  have harith := l2_arith hε hS0 (logb_gt_one hε hε2) (l2k_le hε hε2) hP4 l2t_ge
  have htail := tail_mean_le p v hp0 hv hε hε2
  have hfin : ε * (1 + 2 * Real.sqrt (secondMoment p v) + secondMoment p v) =
      ε * (Real.sqrt (secondMoment p v) + 1) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hS0]
    ring
  linarith

end

end QCertBench.MEANBOUNDED
