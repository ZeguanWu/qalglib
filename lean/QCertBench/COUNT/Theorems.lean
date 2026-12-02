import QCertBench.COUNT.Law

/-!
# COUNT: BHMT Theorem 13, BHT Theorem 5 and Corollary 2

* `theorem13`: AE's Theorem 12 with `𝒜 = W`, `a = t/N`, multiplied by `N`
  (`bhmtBound_eq`, `conclusion13_of_12`).
* `theorem13_count`: the same conclusion for BHT's `Count(F, P)`, through the relabeling
  `y ↦ P − y` (`conclusion13_transfer`).
* `theorem5_all`: BHT's bound for every `P > 0`. For `t > 0`,
  `√(t(N−t)) < √(tN)` makes BHMT's `≤` strict below BHT's bound (`bhmt_lt_bht`). For `t = 0` the
  output is `0` with certainty and `0 < π²N/P²`.
* `theorem5`, `corollary2` (`bht_eq_cor2`: at `P = c√N` the bound is `(2π/c)√t + π²/c²`).
-/

namespace QCertBench.COUNT

open QCertBench.CIRCUIT Matrix

noncomputable section

variable {n : ℕ}

/-! ## Scaling by `N` -/

/-- `N · (2πk√(a(1−a))/M + k²π²/M²) = 2πk√(t(N−t))/M + π²k²N/M²` for `a = t/N`. -/
lemma bhmtBound_eq {N : ℕ} (hN : 0 < N) (M k t : ℕ) (ht : t ≤ N) :
    bhmtBound N M k t = N * AE.errorBound M k ((t : ℝ) / N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN0 : (N : ℝ) ≠ 0 := hN'.ne'
  have hprod : (t : ℝ) / N * (1 - (t : ℝ) / N) = ((t : ℝ) * ((N : ℝ) - t)) / (N : ℝ) ^ 2 := by
    field_simp
  have hsq : Real.sqrt ((t : ℝ) / N * (1 - (t : ℝ) / N)) =
      Real.sqrt ((t : ℝ) * ((N : ℝ) - t)) / N := by
    rw [hprod, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hN'.le]
  rw [bhmtBound, AE.errorBound, hsq]
  set s := Real.sqrt ((t : ℝ) * ((N : ℝ) - t))
  have e1 : (N : ℝ) * (2 * Real.pi * k * (s / N / M)) = 2 * Real.pi * k * (s / M) := by
    rw [div_div, mul_comm (N : ℝ) (M : ℝ), ← div_div]
    field_simp
  have e2 : (N : ℝ) * ((k : ℝ) ^ 2 * (Real.pi ^ 2 / (M : ℝ) ^ 2)) =
      Real.pi ^ 2 * (k : ℝ) ^ 2 * ((N : ℝ) / (M : ℝ) ^ 2) := by
    ring
  rw [mul_add, e1, e2]

/-- `|N e − t| ≤ N E ↔ |e − t/N| ≤ E` for `N > 0`. -/
lemma abs_scale_le {N : ℝ} (hN : 0 < N) (e t E : ℝ) : |N * e - t| ≤ N * E ↔ |e - t / N| ≤ E := by
  have h : N * e - t = N * (e - t / N) := by
    field_simp
  rw [h, abs_mul, abs_of_pos hN]
  exact ⟨fun h => le_of_mul_le_mul_left h hN, fun h => mul_le_mul_of_nonneg_left h hN.le⟩

/-- Two events with the same members have the same probability. -/
lemma sum_filter_congr {Y : Type} [Fintype Y] (Pr : Y → ℝ) {A B : Y → Prop} [DecidablePred A]
    [DecidablePred B] (h : ∀ y, A y ↔ B y) :
    ∑ y ∈ Finset.univ.filter A, Pr y = ∑ y ∈ Finset.univ.filter B, Pr y := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h y

/-- BHMT's Theorem 12 conclusion with `a = t/N` gives the Theorem 13 conclusion. -/
lemma conclusion13_of_12 {Y : Type} [Fintype Y] {N M t : ℕ} (hN : 0 < N) (ht : t ≤ N)
    {lab : Y → ℕ} {Pr : Y → ℝ} (h : AE.Theorem12Conclusion M lab ((t : ℝ) / N) Pr) :
    Theorem13Conclusion N M t lab Pr := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := h
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN0 : (N : ℝ) ≠ 0 := hN'.ne'
  have hev : ∀ (k : ℕ) (y : Y), |output N M (lab y) - t| ≤ bhmtBound N M k t ↔
      |AE.estimate M (lab y) - (t : ℝ) / N| ≤ AE.errorBound M k ((t : ℝ) / N) := by
    intro k y
    rw [bhmtBound_eq hN M k t ht, output]
    exact abs_scale_le hN' _ _ _
  refine ⟨h1, h2, ?_, fun k hk => ?_, fun ht0 => ?_, fun htN hM => ?_⟩
  · exact h4.trans_eq (sum_filter_congr Pr fun y => (hev 1 y).symm)
  · exact (h5 k hk).trans_eq (sum_filter_congr Pr fun y => (hev k y).symm)
  · have ha : (t : ℝ) / N = 0 := by
      rw [ht0, Nat.cast_zero, zero_div]
    refine (sum_filter_congr Pr fun y => ?_).trans (h6 ha)
    rw [output, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hN0, fun h => Or.inr h⟩
  · have ha : (t : ℝ) / N = 1 := by
      rw [htN, div_self hN0]
    refine (sum_filter_congr Pr fun y => ?_).trans (h7 ha hM)
    rw [output]
    constructor
    · intro h
      exact mul_left_cancel₀ hN0 (h.trans (mul_one _).symm)
    · intro h
      rw [h, mul_one]

/-- **BHMT Theorem 13** with `𝒜 = W`. -/
theorem theorem13 : Theorem13 := by
  intro n F M _
  have h := AE.theorem12 n (walsh n) F (walsh_unitary n) M
  rw [goodProb_walsh] at h
  have hc : (solutions F : ℝ) / 2 ^ n = (solutions F : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hc] at h
  exact conclusion13_of_12 (by positivity) (solutions_le F) h

/-! ## Relabeling the outcomes -/

/-- The Theorem 13 conclusion moves along a relabeling of the outcomes that keeps the output. -/
lemma conclusion13_transfer {Y Y' : Type} [Fintype Y] [Fintype Y'] {N M t : ℕ} (e : Y' ≃ Y)
    {lab : Y → ℕ} {lab' : Y' → ℕ} (hlab : ∀ y, output N M (lab' y) = output N M (lab (e y)))
    {Pr : Y → ℝ} {Pr' : Y' → ℝ} (hP : ∀ y, Pr' y = Pr (e y))
    (h : Theorem13Conclusion N M t lab Pr) : Theorem13Conclusion N M t lab' Pr' := by
  obtain ⟨h1, h2, h4, h5, h6, h7⟩ := h
  refine ⟨fun y => ?_, ?_, ?_, fun k hk => ?_, fun ht => ?_, fun ht hM => ?_⟩
  · rw [hP]
    exact h1 _
  · simp_rw [hP]
    rw [e.sum_comp]
    exact h2
  · refine h4.trans_eq ?_
    symm
    refine Finset.sum_equiv e (fun y => ?_) fun y _ => hP y
    simp [hlab]
  · refine (h5 k hk).trans_eq ?_
    symm
    refine Finset.sum_equiv e (fun y => ?_) fun y _ => hP y
    simp [hlab]
  · refine Eq.trans ?_ (h6 ht)
    refine Finset.sum_equiv e (fun y => ?_) fun y _ => hP y
    simp [hlab]
  · refine Eq.trans ?_ (h7 ht hM)
    refine Finset.sum_equiv e (fun y => ?_) fun y _ => hP y
    simp [hlab]

/-- Theorem 13's conclusion for BHT's `Count(F, P)`. -/
lemma theorem13_count (F : Qubits n → Fin 2) (P : ℕ) [NeZero P] :
    Theorem13Conclusion (2 ^ n) P (solutions F) (fun y : Fin P => (y : ℕ)) (countProb P F) :=
  conclusion13_transfer (mirrorEquiv P) (fun y => (output_mirror _ y).symm)
    (fun y => countProb_eq F y) (theorem13 n F P)

/-! ## BHT Theorem 5 and Corollary 2 -/

/-- For `t > 0`, BHMT's `k = 1` bound is strictly below BHT's. -/
lemma bhmt_lt_bht {N P t : ℕ} (hP : 0 < P) (ht : 0 < t) (htN : t ≤ N) :
    bhmtBound N P 1 t < bhtBound N P t := by
  have htN' : (t : ℝ) ≤ N := Nat.cast_le.2 htN
  have ht' : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have hP' : (0 : ℝ) < P := Nat.cast_pos.2 hP
  have hs : Real.sqrt ((t : ℝ) * ((N : ℝ) - t)) < Real.sqrt ((t : ℝ) * N) := by
    apply Real.sqrt_lt_sqrt
    · exact mul_nonneg ht'.le (sub_nonneg.2 htN')
    · nlinarith
  have hm := mul_lt_mul_of_pos_left hs (show 0 < 2 * Real.pi / P by positivity)
  simp only [bhmtBound, bhtBound, Nat.cast_one, one_pow, mul_one]
  have e1 : 2 * Real.pi * (Real.sqrt ((t : ℝ) * ((N : ℝ) - t)) / P) =
      2 * Real.pi / P * Real.sqrt ((t : ℝ) * ((N : ℝ) - t)) := by
    ring
  have e2 : Real.pi ^ 2 * ((N : ℝ) / (P : ℝ) ^ 2) = Real.pi ^ 2 / (P : ℝ) ^ 2 * N := by
    ring
  rw [e1, e2]
  linarith

/-- **BHT Theorem 5's conclusion for every `P > 0`.** -/
theorem theorem5_all (F : Qubits n → Fin 2) (P : ℕ) [NeZero P] :
    Theorem5Conclusion (2 ^ n) P (solutions F) (fun y : Fin P => (y : ℕ)) (countProb P F) := by
  obtain ⟨h1, h2, h4, -, h6, -⟩ := theorem13_count F P
  refine ⟨h1, h2, ?_⟩
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  rcases Nat.eq_zero_or_pos (solutions F) with ht0 | htpos
  · refine AE.eight_div_le_one.trans ((h6 ht0).symm.le.trans
      (AE.sum_mono_event h1 fun y hy => ?_))
    rw [hy, ht0]
    simp only [Nat.cast_zero, sub_zero, abs_zero, bhtBound, zero_mul, Real.sqrt_zero, mul_zero,
      zero_add]
    have hP' : (0 : ℝ) < P := Nat.cast_pos.2 hP
    positivity
  · refine h4.trans (AE.sum_mono_event h1 fun y hy => ?_)
    rw [abs_sub_comm]
    exact hy.trans_lt (bhmt_lt_bht hP htpos (solutions_le F))

/-- **BHT Theorem 5.** -/
theorem theorem5 : Theorem5 :=
  fun _ F _ P _ _ => theorem5_all F P

/-- At `P = c√N`, BHT's bound is `(2π/c)√t + π²/c²`. -/
lemma bht_eq_cor2 {P t : ℕ} (hP : 0 < P) {c : ℝ} (hc : (P : ℝ) = c * Real.sqrt (2 ^ n)) :
    bhtBound (2 ^ n) P t = 2 * Real.pi / c * Real.sqrt t + Real.pi ^ 2 / c ^ 2 := by
  have hs : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt ((2 : ℝ) ^ n) ^ 2 = 2 ^ n := Real.sq_sqrt (by positivity)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hc
    exact hP.ne' (by exact_mod_cast hc)
  have hN : ((2 ^ n : ℕ) : ℝ) = Real.sqrt (2 ^ n) ^ 2 := by
    push_cast
    exact hsq.symm
  rw [bhtBound, hc, hN, Real.sqrt_mul (Nat.cast_nonneg t), Real.sqrt_sq hs.le]
  have hs0 : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := hs.ne'
  field_simp

/-- **BHT Corollary 2.** -/
theorem corollary2 : Corollary2 := by
  intro n F _ P _ c hc
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  obtain ⟨-, -, h⟩ := theorem5_all F P
  refine h.trans_eq (sum_filter_congr _ fun y => ?_)
  rw [bht_eq_cor2 hP hc]

end

end QCertBench.COUNT
