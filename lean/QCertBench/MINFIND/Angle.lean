import QCertBench.MINFIND.Round

/-!
# MINFIND: BBHT's schedule and the success probability of a round

* `bbhtM_eq`: `m = min(λ^s, √N)` in round `s`; `choices_sub_one_le`, `bbhtM_le_choices`.
* `theta`: an angle with `sin²θ = t/N`, in `(0, π/2)` for `0 < t < N`; `sin(2θ)` and
  `m₀ = 1/sin(2θ) = N/(2√(t(N − t)))`.
* `succProb_zero`: round `0` has `j = 0` and succeeds with probability `t/N`.
* `quarter_le_succProb_of_le`: BBHT Lemma 2 (item `BBHTAVG`): a round with `⌈m⌉ ≥ m₀` succeeds with
  probability at least `1/4`.
* `quarter_le_succProb_large`: for `t > 3N/4` every round succeeds with probability at least
  `1/4` (this item's derivation, reading R3).
* `succProb_univ`: if every item is marked, every round succeeds.
-/

namespace QCertBench.MINFIND

open QCertBench.BBHTAVG MeasureTheory ProbabilityTheory Real
open scoped ENNReal

noncomputable section

variable {N : ℕ}

/-! ## BBHT's schedule -/

theorem lam_gt_one : 1 < lam := by norm_num [lam]

theorem lam_pos : 0 < lam := by norm_num [lam]

theorem one_le_sqrt_of_pos (hN : 0 < N) : (1 : ℝ) ≤ Real.sqrt N := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by exact_mod_cast hN)

/-- BBHT's `m` in round `s` is `min(λ^s, √N)`. -/
theorem bbhtM_eq (hN : 0 < N) (s : ℕ) : bbhtM N s = min (lam ^ s) (Real.sqrt N) := by
  induction s with
  | zero =>
    rw [bbhtM, pow_zero, min_eq_left (one_le_sqrt_of_pos hN)]
  | succ s ih =>
    have hsq : Real.sqrt N ≤ lam * Real.sqrt N := by
      have := one_le_sqrt_of_pos hN
      nlinarith [lam_gt_one]
    rw [bbhtM, ih, mul_min_of_nonneg _ _ lam_pos.le, ← pow_succ', min_assoc,
      min_eq_right hsq]

theorem bbhtM_nonneg (hN : 0 < N) (s : ℕ) : 0 ≤ bbhtM N s :=
  le_trans zero_le_one (Sanity.one_le_bbhtM hN s)

theorem bbhtM_le_pow (hN : 0 < N) (s : ℕ) : bbhtM N s ≤ lam ^ s := by
  rw [bbhtM_eq hN]
  exact min_le_left _ _

theorem bbhtM_le_choices (s : ℕ) : bbhtM N s ≤ choices N s :=
  Nat.le_ceil _

theorem choices_sub_one_le (hN : 0 < N) (s : ℕ) : (choices N s : ℝ) - 1 ≤ bbhtM N s := by
  have := Nat.ceil_lt_add_one (bbhtM_nonneg hN s)
  unfold choices
  linarith

/-- The mean of `j` in round `s` is at most `λ^s/2`. -/
theorem half_choices_le (hN : 0 < N) (s : ℕ) : ((choices N s : ℝ) - 1) / 2 ≤ lam ^ s / 2 := by
  have := (choices_sub_one_le hN s).trans (bbhtM_le_pow hN s)
  linarith

theorem choices_zero : choices N 0 = 1 := by
  simp [choices, bbhtM]

/-- For `N ≥ 2`, every round after the first has at least two choices of `j`. -/
theorem two_le_choices (hN : 2 ≤ N) {s : ℕ} (hs : 1 ≤ s) : 2 ≤ choices N s := by
  have hN0 : 0 < N := by omega
  have h1 : 6 / 5 ≤ bbhtM N s := by
    rw [bbhtM_eq hN0]
    refine le_min ?_ ?_
    · calc (6 / 5 : ℝ) = lam ^ 1 := by norm_num [lam]
        _ ≤ lam ^ s := pow_le_pow_right₀ lam_gt_one.le hs
    · rw [show (6 / 5 : ℝ) = Real.sqrt ((6 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
      exact Real.sqrt_le_sqrt (by nlinarith)
  have h2 : (1 : ℝ) < choices N s := lt_of_lt_of_le (by norm_num) (h1.trans (bbhtM_le_choices s))
  exact_mod_cast h2

/-! ## The angle -/

/-- An angle with `sin²θ = t/N`: `θ = arcsin √(t/N)`. -/
def theta (N t : ℕ) : ℝ :=
  Real.arcsin (Real.sqrt ((t : ℝ) / N))

section Angle

variable {t : ℕ}

theorem sqrt_ratio_le_one (ht : t ≤ N) : Real.sqrt ((t : ℝ) / N) ≤ 1 := by
  rw [← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ?_
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast ht

theorem sin_theta (ht : t ≤ N) : Real.sin (theta N t) = Real.sqrt ((t : ℝ) / N) :=
  Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((t : ℝ) / N)]) (sqrt_ratio_le_one ht)

theorem sin_sq_theta (ht : t ≤ N) : Real.sin (theta N t) ^ 2 = (t : ℝ) / N := by
  rw [sin_theta ht, Real.sq_sqrt (by positivity)]

theorem theta_pos (ht : 0 < t) (hN : 0 < N) : 0 < theta N t := by
  unfold theta
  rw [Real.arcsin_pos, Real.sqrt_pos]
  positivity

theorem theta_lt (htN : t < N) : theta N t < π / 2 := by
  unfold theta
  rw [Real.arcsin_lt_pi_div_two]
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le t) htN)
  rw [← Real.sqrt_one]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [div_lt_one hN]
  exact_mod_cast htN

/-- `sin²(2θ) = 4(t/N)(1 − t/N)`. -/
theorem sin_two_theta_sq (ht : t ≤ N) :
    Real.sin (2 * theta N t) ^ 2 = 4 * ((t : ℝ) / N) * (1 - (t : ℝ) / N) := by
  rw [Real.sin_two_mul, mul_pow, mul_pow, Real.cos_sq', sin_sq_theta ht]
  ring

theorem sin_two_theta_pos (ht : 0 < t) (htN : t < N) : 0 < Real.sin (2 * theta N t) := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le t) htN
  refine Real.sin_pos_of_pos_of_lt_pi (by linarith [theta_pos ht hN]) ?_
  linarith [theta_lt htN]

/-- BBHT's `m₀ = 1/sin(2θ) = N/(2√(t(N − t)))`. -/
theorem one_div_sin_two_theta (ht : 0 < t) (htN : t < N) :
    1 / Real.sin (2 * theta N t) = N / (2 * Real.sqrt (t * ((N : ℝ) - t))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le t) htN)
  have hs := sin_two_theta_pos ht htN
  have hNt : (0 : ℝ) < N - t := by
    have : (t : ℝ) < N := by exact_mod_cast htN
    linarith
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hsin : Real.sin (2 * theta N t) = 2 * Real.sqrt (t * ((N : ℝ) - t)) / N := by
    rw [← Real.sqrt_sq hs.le, sin_two_theta_sq htN.le]
    rw [show 4 * ((t : ℝ) / N) * (1 - (t : ℝ) / N) = (2 * Real.sqrt (t * ((N : ℝ) - t)) / N) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsin]
  field_simp

/-- `m₀ ≤ √N` when `1 ≤ t ≤ 3N/4`. -/
theorem m0_le_sqrt (ht : 0 < t) (h4 : 4 * t ≤ 3 * N) :
    1 / Real.sin (2 * theta N t) ≤ Real.sqrt N := by
  have htN : t < N := by omega
  rw [one_div_sin_two_theta ht htN]
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le t) htN)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h4' : (4 : ℝ) * t ≤ 3 * N := by exact_mod_cast h4
  have hprod : (N : ℝ) ≤ 4 * (t * ((N : ℝ) - t)) := by nlinarith
  have hp : 0 < Real.sqrt (t * ((N : ℝ) - t)) := Real.sqrt_pos.mpr (by nlinarith)
  rw [div_le_iff₀ (by positivity)]
  -- `N = √N √N ≤ √N · 2√(t(N − t))`
  have h1 : Real.sqrt N ≤ 2 * Real.sqrt (t * ((N : ℝ) - t)) := by
    have h4sq : Real.sqrt (4 * (t * ((N : ℝ) - t))) = 2 * Real.sqrt (t * ((N : ℝ) - t)) := by
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num) (t * ((N : ℝ) - t)),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← h4sq]
    exact Real.sqrt_le_sqrt hprod
  have h2 : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN.le).symm
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

theorem one_le_m0 (ht : 0 < t) (htN : t < N) : 1 ≤ 1 / Real.sin (2 * theta N t) := by
  rw [le_div_iff₀ (sin_two_theta_pos ht htN), one_mul]
  exact Real.sin_le_one _

end Angle

/-! ## The success probability of a round -/

/-- Round `0` has `j = 0` only, so it succeeds with probability `t/N`. -/
theorem succProb_zero (A : Finset (Fin N)) : succProb A 0 = (A.card : ℝ) / N := by
  rw [succProb, choices_zero, BBHTAVG.average, Finset.sum_range_one]
  simp only [Nat.cast_one, div_one, one_mul, stateAfter, pow_zero, ContinuousLinearMap.one_apply]
  exact solutionProb_initialState A

/-- For `0 < t < N`, the success probability of round `s` is BBHT's closed form. -/
theorem succProb_eq_closedForm (hN : 0 < N) (A : Finset (Fin N)) (ht : 0 < A.card)
    (htN : A.card < N) (s : ℕ) :
    succProb A s = closedForm (choices N s) (theta N A.card) :=
  (lemma2_proof N A (theta N A.card) (choices N s) (sin_sq_theta htN.le)
    (Sanity.one_le_choices hN s) (sin_two_theta_pos ht htN).ne').1

/-- **BBHT Lemma 2**: a round with `⌈m⌉ ≥ m₀` succeeds with probability at least `1/4`. -/
theorem quarter_le_succProb_of_le (hN : 0 < N) (A : Finset (Fin N)) (ht : 0 < A.card)
    (htN : A.card < N) (s : ℕ) (hm : 1 / Real.sin (2 * theta N A.card) ≤ choices N s) :
    1 / 4 ≤ succProb A s :=
  (lemma2_proof N A (theta N A.card) (choices N s) (sin_sq_theta htN.le)
    (Sanity.one_le_choices hN s) (sin_two_theta_pos ht htN).ne').2
    (sin_two_theta_pos ht htN) hm

/-- **For `t > 3N/4`, every round succeeds with probability at least `1/4`.** With
`ψ = π − 2θ ∈ (0, π/2)`: if `J sin ψ ≥ 1` this is BBHT Lemma 2; otherwise `2Jψ < π` (as
`sin ψ ≥ 2ψ/π`), so `sin(4Jθ) = −sin(2Jψ) ≤ 0` and the closed form is at least `1/2`. -/
theorem quarter_le_succProb_large (hN : 0 < N) (A : Finset (Fin N)) (h4 : 3 * N < 4 * A.card)
    (htN : A.card < N) (s : ℕ) : 1 / 4 ≤ succProb A s := by
  have ht : 0 < A.card := by omega
  set θ := theta N A.card with hθ
  set J := choices N s with hJdef
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast Sanity.one_le_choices hN s
  have hs2 := sin_two_theta_pos ht htN
  by_cases hm : 1 / Real.sin (2 * θ) ≤ J
  · exact quarter_le_succProb_of_le hN A ht htN s hm
  rw [succProb_eq_closedForm hN A ht htN, closedForm]
  push Not at hm
  -- `2θ > π/2`, since `cos(2θ) = 1 − 2t/N < 0`.
  have hθlt := theta_lt htN
  have hcos : Real.cos (2 * θ) < 0 := by
    rw [Real.cos_two_mul, Real.cos_sq', sin_sq_theta htN.le]
    have : (3 : ℝ) * N < 4 * A.card := by exact_mod_cast h4
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [show 2 * (1 - (A.card : ℝ) / N) - 1 = (N - 2 * A.card) / N by field_simp; ring]
    exact div_neg_of_neg_of_pos (by linarith) hN'
  have hgt : π / 2 < 2 * θ := by
    by_contra h
    push Not at h
    have : 0 < Real.cos (2 * θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [theta_pos ht hN, Real.pi_pos], lt_of_le_of_ne h
        fun he => by rw [he, Real.cos_pi_div_two] at hcos; exact lt_irrefl 0 hcos⟩
    linarith
  set ψ := π - 2 * θ with hψ
  have hψ0 : 0 ≤ ψ := by linarith
  have hψ1 : ψ ≤ π / 2 := by linarith
  have hsinψ : Real.sin ψ = Real.sin (2 * θ) := by rw [hψ, Real.sin_pi_sub]
  -- `J sin ψ < 1`.
  have hJs : J * Real.sin ψ < 1 := by
    rw [hsinψ]
    rw [lt_div_iff₀ hs2] at hm
    linarith
  have hle := Real.mul_le_sin hψ0 hψ1
  have h2J : 2 * J * ψ ≤ π := by
    have : 2 / π * ψ * J ≤ Real.sin ψ * J := mul_le_mul_of_nonneg_right hle (by linarith)
    have hpi := Real.pi_pos
    have : 2 * J * ψ / π ≤ 1 := by
      calc 2 * J * ψ / π = 2 / π * ψ * J := by field_simp
        _ ≤ Real.sin ψ * J := this
        _ ≤ 1 := by linarith
    rwa [div_le_one hpi] at this
  have hsinneg : Real.sin (4 * J * θ) ≤ 0 := by
    have e : 4 * J * θ = -(2 * J * ψ) + (choices N s : ℕ) * (2 * π) := by
      rw [hψ, ← hJdef]
      ring
    rw [e, Real.sin_add_nat_mul_two_pi, Real.sin_neg, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h2J
  have hden : 0 < 4 * J * Real.sin (2 * θ) := by positivity
  have : Real.sin (4 * J * θ) / (4 * J * Real.sin (2 * θ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hsinneg hden.le
  linarith

/-- If every item is marked, every round succeeds. -/
theorem succProb_univ (hN : 0 < N) (s : ℕ) : succProb (Finset.univ : Finset (Fin N)) s = 1 := by
  have h : ∀ j, solutionProb (Finset.univ : Finset (Fin N)) (stateAfter Finset.univ j) = 1 := by
    intro j
    have := solutionProb_add_compl (Finset.univ : Finset (Fin N)) hN j
    simpa using this
  rw [succProb]
  simp only [h]
  exact average_const _ (Sanity.one_le_choices hN s) 1

/-! ## The critical stage -/

/-- The first round whose `λ^s` reaches `m₀`. -/
theorem exists_critical (m0 : ℝ) : ∃ K : ℕ, m0 ≤ lam ^ K := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt m0 lam_gt_one
  exact ⟨K, hK.le⟩

/-- `λ^K ≤ λ m₀` for the first `K` with `m₀ ≤ λ^K`, when `m₀ ≥ 1`. -/
theorem pow_critical_le {m0 : ℝ} (hm0 : 1 ≤ m0) :
    lam ^ Nat.find (exists_critical m0) ≤ lam * m0 := by
  classical
  set K := Nat.find (exists_critical m0) with hK
  rcases Nat.eq_zero_or_pos K with h | h
  · rw [h, pow_zero]
    nlinarith [lam_gt_one]
  · have hmin := Nat.find_min (exists_critical m0) (show K - 1 < K by omega)
    push Not at hmin
    have : lam ^ K = lam * lam ^ (K - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [this]
    exact mul_le_mul_of_nonneg_left hmin.le lam_pos.le

/-- **Past the critical stage**, every round succeeds with probability at least `1/4`, when
`1 ≤ t ≤ 3N/4`. -/
theorem quarter_le_succProb_critical (hN : 0 < N) (A : Finset (Fin N)) (ht : 0 < A.card)
    (h4 : 4 * A.card ≤ 3 * N) {s : ℕ}
    (hs : Nat.find (exists_critical (1 / Real.sin (2 * theta N A.card))) ≤ s) :
    1 / 4 ≤ succProb A s := by
  have htN : A.card < N := by omega
  refine quarter_le_succProb_of_le hN A ht htN s ?_
  have hK := Nat.find_spec (exists_critical (1 / Real.sin (2 * theta N A.card)))
  have h1 : 1 / Real.sin (2 * theta N A.card) ≤ lam ^ s :=
    hK.trans (pow_le_pow_right₀ lam_gt_one.le hs)
  have h2 : 1 / Real.sin (2 * theta N A.card) ≤ bbhtM N s := by
    rw [bbhtM_eq hN]
    exact le_min h1 (m0_le_sqrt ht h4)
  exact h2.trans (bbhtM_le_choices s)

end

end QCertBench.MINFIND
