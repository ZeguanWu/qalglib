import QCertBench.BBHTAVG.Main

/-!
# BBHTAVG: sanity checks

The statement's hypotheses can hold together over the source's range, and the hypotheses added as
reading choices cannot be dropped. The definitions are checked against the source: BBHT's
recurrence for the iteration (p. 2), `|Ψ₀⟩` as the state with `k = ℓ = 1/√N`, and the weight `1/m`
as the mass of Mathlib's uniform distribution. `eq9_false_at_one` records why BHMT's Eq. (9) is not
in the target. This file is not part of the proof.
-/

namespace QCertBench.BBHTAVG

open scoped InnerProductSpace

/-- For `0 < t < N`, the hypotheses of `Lemma2` hold together, the bound's included: `θ` is the
angle in `(0, π/2)` with `sin²θ = t/N`. -/
theorem hyps_hold (N t : ℕ) (ht : 0 < t) (htN : t < N) :
    ∃ θ : ℝ, Real.sin θ ^ 2 = (t : ℝ) / N ∧ 0 < Real.sin (2 * θ) ∧
      ∃ m : ℕ, 0 < m ∧ 1 / Real.sin (2 * θ) ≤ m := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le t) htN)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have htN' : (t : ℝ) < N := by exact_mod_cast htN
  set a : ℝ := (t : ℝ) / N with ha
  have ha0 : 0 < a := div_pos ht' hN
  have ha1 : a < 1 := (div_lt_one hN).mpr htN'
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hs1 : Real.sqrt a < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using ha1
  refine ⟨Real.arcsin (Real.sqrt a), ?_, ?_, ?_⟩
  · rw [Real.sin_arcsin (by linarith) hs1.le, Real.sq_sqrt ha0.le]
  · rw [Real.sin_two_mul, Real.sin_arcsin (by linarith) hs1.le]
    have hc : 0 < Real.cos (Real.arcsin (Real.sqrt a)) := by
      rw [Real.cos_arcsin]
      apply Real.sqrt_pos.mpr
      nlinarith
    positivity
  · obtain ⟨m, hm⟩ := exists_nat_ge (1 / Real.sin (2 * Real.arcsin (Real.sqrt a)))
    exact ⟨m + 1, Nat.succ_pos m, by push_cast; linarith⟩

/-- `sin(2θ) ≠ 0` means `0 < t < N`, when `sin²θ = t/N`. -/
theorem sin_two_mul_ne_zero_iff (N t : ℕ) (hN : 0 < N) (θ : ℝ)
    (hθ : Real.sin θ ^ 2 = (t : ℝ) / N) :
    Real.sin (2 * θ) ≠ 0 ↔ 0 < t ∧ t < N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : (t : ℝ) = N * Real.sin θ ^ 2 := by
    rw [hθ]
    field_simp
  have hcos : (N : ℝ) - t = N * Real.cos θ ^ 2 := by
    rw [hsq, Real.cos_sq']
    ring
  rw [Real.sin_two_mul]
  constructor
  · intro h
    have hs : Real.sin θ ≠ 0 := fun h0 => h (by simp [h0])
    have hc : Real.cos θ ≠ 0 := fun h0 => h (by simp [h0])
    constructor
    · have : (0 : ℝ) < t := by rw [hsq]; positivity
      exact_mod_cast this
    · have : (0 : ℝ) < (N : ℝ) - t := by rw [hcos]; positivity
      have : (t : ℝ) < N := by linarith
      exact_mod_cast this
  · rintro ⟨h0, h1⟩
    have h0' : (0 : ℝ) < t := by exact_mod_cast h0
    have h1' : (t : ℝ) < N := by exact_mod_cast h1
    have hs : Real.sin θ ≠ 0 := by
      intro h
      rw [h] at hsq
      simp at hsq
      omega
    have hc : Real.cos θ ≠ 0 := by
      intro h
      rw [h] at hcos
      simp at hcos
      linarith
    exact mul_ne_zero (mul_ne_zero two_ne_zero hs) hc

/-- `sin β ≠ 0` cannot be dropped from Lemma 1: Lean reads the printed `x/0` as `0`, while the
sum at `α = β = 0`, `m = 1` is `1`. -/
theorem lemma1_needs_hyp :
    ∑ j ∈ Finset.range 1, Real.cos ((0 : ℝ) + 2 * 0 * (j : ℝ)) ≠
      Real.sin (((1 : ℕ) : ℝ) * 0) * Real.cos (0 + (((1 : ℕ) : ℝ) - 1) * 0) / Real.sin 0 := by
  simp

/-- `sin(2θ) ≠ 0` cannot be dropped from the closed form: at `θ = 0`, `m = 1` the average is `0`
(`t = 0`), while Lean reads the printed `0/0` as `0`, which makes the closed form `1/2`. -/
theorem closedForm_needs_hyp :
    average 1 (fun j => Real.sin ((2 * (j : ℝ) + 1) * 0) ^ 2) ≠ closedForm 1 0 := by
  simp [average, closedForm]

/-- `0 < sin(2θ)` cannot be dropped from the bound: for `θ = −π/12` we have `sin(2θ) = −1/2`, so
`1/sin(2θ) < 0 < 1 = m`, and the average at `m = 1` is `sin²(π/12) < 1/4`. -/
theorem bound_needs_pos :
    1 / Real.sin (2 * (-(Real.pi / 12))) ≤ ((1 : ℕ) : ℝ) ∧
      ¬ (1 / 4 ≤ average 1 (fun j => Real.sin ((2 * (j : ℝ) + 1) * (-(Real.pi / 12))) ^ 2)) := by
  have h2 : 2 * (-(Real.pi / 12)) = -(Real.pi / 6) := by ring
  constructor
  · rw [h2, Real.sin_neg, Real.sin_pi_div_six]
    norm_num
  · have hc : Real.sin (Real.pi / 12) ^ 2 = (1 - Real.cos (Real.pi / 6)) / 2 := by
      have : Real.pi / 6 = 2 * (Real.pi / 12) := by ring
      rw [this, Real.cos_two_mul, Real.cos_sq']
      ring
    have hs3 : (1.7 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    simp only [average, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one]
    have : (2 * (0 : ℝ) + 1) * (-(Real.pi / 12)) = -(Real.pi / 12) := by ring
    rw [this, Real.sin_neg, neg_sq, hc, Real.cos_pi_div_six]
    intro h
    norm_num at h
    linarith

/-- BBHT's `|Ψ(k, ℓ)⟩ = ∑_{i ∈ A} k|i⟩ + ∑_{i ∉ A} ℓ|i⟩` (p. 2). -/
noncomputable def psi {N : ℕ} (A : Finset (Fin N)) (k l : ℝ) : Register N :=
  ∑ i, (if i ∈ A then (k : ℂ) else (l : ℂ)) • basisState i

theorem psi_apply {N : ℕ} (A : Finset (Fin N)) (k l : ℝ) (i : Fin N) :
    psi A k l i = if i ∈ A then (k : ℂ) else (l : ℂ) := by
  simp only [psi, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    basisState_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- `|Ψ₀⟩ = |Ψ(1/√N, 1/√N)⟩` (BBHT p. 2). -/
theorem initialState_eq_psi (N : ℕ) (A : Finset (Fin N)) :
    initialState N = psi A (1 / Real.sqrt N) (1 / Real.sqrt N) :=
  PiLp.ext fun i => by rw [psi_apply, initialState_apply, ite_self]

theorem sum_ite_card {N : ℕ} (A : Finset (Fin N)) (a b : ℂ) :
    ∑ i, (if i ∈ A then a else b) = (A.card : ℂ) * a + ((N : ℂ) - A.card) * b := by
  have h : ∀ i : Fin N, (if i ∈ A then a else b) = b + (if i ∈ A then a - b else 0) := fun i => by
    split_ifs <;> ring
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- **BBHT's recurrence** (p. 2): one iteration takes `|Ψ(k, ℓ)⟩` to
`|Ψ((N − 2t)/N k + 2(N − t)/N ℓ, (N − 2t)/N ℓ − 2t/N k)⟩`. So `groverIteration` is what BBHT call
an iteration, sign included. -/
theorem recurrence {N : ℕ} (hN : 0 < N) (A : Finset (Fin N)) (k l : ℝ) :
    groverIteration A (psi A k l) =
      psi A (((N : ℝ) - 2 * A.card) / N * k + 2 * ((N : ℝ) - A.card) / N * l)
        (((N : ℝ) - 2 * A.card) / N * l - 2 * (A.card : ℝ) / N * k) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set s : ℂ := ((1 / Real.sqrt N : ℝ) : ℂ) with hs
  have hss : s * s = 1 / (N : ℂ) := by
    have h := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)
    have hr : (1 / Real.sqrt N) * (1 / Real.sqrt N) = 1 / (N : ℝ) := by
      rw [div_mul_div_comm, h, one_mul]
    rw [hs, ← Complex.ofReal_mul, hr]
    push_cast
    rfl
  have hconj : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  -- `R_K` flips the solution coordinates.
  have hR : ∀ i, ROT2.reflSub (solutionSpace A) (psi A k l) i =
      if i ∈ A then -(k : ℂ) else (l : ℂ) := fun i => by
    rw [ROT2.reflSub_apply, starProjection_solutionSpace, PiLp.sub_apply, PiLp.smul_apply,
      keep_apply, psi_apply]
    by_cases h : i ∈ A <;> simp [h]
    ring
  have hinner : ⟪initialState N, ROT2.reflSub (solutionSpace A) (psi A k l)⟫_ℂ =
      s * ((A.card : ℂ) * -(k : ℂ) + ((N : ℂ) - A.card) * (l : ℂ)) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, hR, initialState_apply, ← hs, hconj]
    rw [← sum_ite_card, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine PiLp.ext fun i => ?_
  rw [groverIteration, ROT2.iter_apply', hinner, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    PiLp.smul_apply, hR, initialState_apply, ← hs, psi_apply, smul_eq_mul, smul_eq_mul]
  have hcalc : (2 : ℂ) * (s * ((A.card : ℂ) * -(k : ℂ) + ((N : ℂ) - A.card) * (l : ℂ)) * s) =
      2 / (N : ℂ) * ((A.card : ℂ) * -(k : ℂ) + ((N : ℂ) - A.card) * (l : ℂ)) := by
    calc _ = 2 * (s * s) * ((A.card : ℂ) * -(k : ℂ) + ((N : ℂ) - A.card) * (l : ℂ)) := by ring
      _ = _ := by rw [hss]; ring
  rw [hcalc]
  by_cases h : i ∈ A <;> simp only [h, ite_true, ite_false] <;> push_cast <;> field_simp <;> ring

/-- The weight `1/m` in `average` is the mass of each `j < m` under Mathlib's uniform distribution
on `{0, …, m − 1}`. -/
theorem average_weight (m j : ℕ) (hj : j < m) :
    (MeasureTheory.Measure.uniformOfFinset (Finset.range m) {j}).toReal = 1 / (m : ℝ) := by
  rw [MeasureTheory.Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_range.mpr hj),
    Finset.card_range, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- At `m = 1` the closed form is `sin²θ`, the probability of a solution in `|Ψ₀⟩`. -/
theorem closedForm_one (θ : ℝ) (h : Real.sin (2 * θ) ≠ 0) : closedForm 1 θ = Real.sin θ ^ 2 := by
  have := average_sin_sq θ 1 one_pos h
  rw [← this]
  simp [average]

/-- The printed "in particular" of Lemma 2 fails for Grover's iteration without `0 < sin(2θ)`:
`N = 16`, one solution, `θ = −arcsin(1/4)` and `m = 1`; the probability is `1/16`. -/
theorem printed_bound_false :
    ∃ (N : ℕ) (A : Finset (Fin N)) (θ : ℝ) (m : ℕ),
      Real.sin θ ^ 2 = (A.card : ℝ) / N ∧ 0 < m ∧ Real.sin (2 * θ) ≠ 0 ∧
      1 / Real.sin (2 * θ) ≤ m ∧
      ¬ (1 / 4 ≤ average m
        (fun j => solutionProb A ((groverIteration A ^ j) (initialState N)))) := by
  have hsin : Real.sin (Real.arcsin (1 / 4)) = 1 / 4 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos : 0 < Real.cos (Real.arcsin (1 / 4)) := by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hneg : Real.sin (2 * -Real.arcsin (1 / 4)) < 0 := by
    rw [mul_neg, Real.sin_neg, Real.sin_two_mul, hsin]
    have : 0 < 2 * (1 / 4 : ℝ) * Real.cos (Real.arcsin (1 / 4)) := by positivity
    linarith
  refine ⟨16, {0}, -Real.arcsin (1 / 4), 1, ?_, one_pos, hneg.ne, ?_, ?_⟩
  · rw [Real.sin_neg, neg_sq, hsin]
    norm_num
  · have : 1 / Real.sin (2 * -Real.arcsin (1 / 4)) < 0 := one_div_neg.mpr hneg
    have h1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    linarith
  · simp only [average, Finset.sum_range_one, pow_zero]
    have hone : ((1 : Register 16 →L[ℂ] Register 16)) (initialState 16) = initialState 16 := rfl
    rw [hone, solutionProb_initialState]
    norm_num

/-- BHMT's Eq. (9) is false for QSearch's range `j ∈ {1, …, M}` (`items/BBHTAVG/ITEM.md`, issue
BBHTAVG-2): at `a = 7/10` and `M = 1` the probability `sin²(3θ)` is `7/250`, below the claimed
`½(1 − 1/(2M√a))`. This is why Eq. (9) is not in the target. -/
theorem eq9_false_at_one (θ : ℝ) (hθ : Real.sin θ ^ 2 = 7 / 10) :
    average 1 (fun j => Real.sin ((2 * ((j : ℝ) + 1) + 1) * θ) ^ 2) <
      1 / 2 * (1 - 1 / (2 * ((1 : ℕ) : ℝ) * Real.sqrt (7 / 10))) := by
  have hleft : average 1 (fun j => Real.sin ((2 * ((j : ℝ) + 1) + 1) * θ) ^ 2) = 7 / 250 := by
    simp only [average, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one]
    have h3 : (2 * ((0 : ℝ) + 1) + 1) * θ = 3 * θ := by ring
    have hexp : (3 * Real.sin θ - 4 * Real.sin θ ^ 3) ^ 2 =
        Real.sin θ ^ 2 * (3 - 4 * Real.sin θ ^ 2) ^ 2 := by ring
    rw [h3, Real.sin_three_mul, hexp, hθ]
    norm_num
  have hroot : (0.8 : ℝ) ≤ Real.sqrt (7 / 10) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hdiv : 1 / (2 * ((1 : ℕ) : ℝ) * Real.sqrt (7 / 10)) ≤ 1 / (2 * 0.8) := by
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith
  rw [hleft]
  norm_num at hdiv ⊢
  linarith

end QCertBench.BBHTAVG
