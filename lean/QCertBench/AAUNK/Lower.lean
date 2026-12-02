import QCertBench.AAUNK.Main
import QCertBench.AAUNK.Statement2

/-!
# AAUNK: the lower half of `Θ`

`theorem3Lower_proof : Theorem3Lower` and `statement2 : Statement2`, the theorem of item `AAUNK` in
full. BHMT's argument is one sentence (p. 10): if `M` were in `o(1/√a)`, the probability of a good
solution in step 7 would be vanishingly small. The fills are local (`items/AAUNK/ITEM.md`, R13):
* `stepSevenProb_le`: `|sin(kθ)| ≤ k |sin θ|` gives step 7's probability at most `(2M + 1)² a`;
* `one_sub_failProb_le`: with step 3, which the sentence omits, a round stops with probability at
  most `28 a c^(2(l+1))`;
* the sum over rounds: while `c^L √a ≤ ε`, round `L` is reached with probability at least `1/2`;
* `le_lintegral_cost`, `mul_le_lintegral_roundCost`: round `L` is independent of the earlier ones,
  and costs at least `(1 − a)(M_L + 2)` in the mean, with `M_L > ε/√a`;
* for `a ≥ ε²`, every run costs at least one application.
-/

namespace QCertBench.AAUNK

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

noncomputable section

variable {n : ℕ}

lemma abs_sin_nat_mul_le (θ : ℝ) (k : ℕ) : |Real.sin (k * θ)| ≤ k * |Real.sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hexp : ((k + 1 : ℕ) : ℝ) * θ = k * θ + θ := by
      push_cast
      ring
    rw [hexp, Real.sin_add]
    have h1 : |Real.sin (k * θ) * Real.cos θ| ≤ k * |Real.sin θ| := by
      rw [abs_mul]
      calc |Real.sin (k * θ)| * |Real.cos θ| ≤ |Real.sin (k * θ)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)
        _ ≤ k * |Real.sin θ| := by rwa [mul_one]
    have h2 : |Real.cos (k * θ) * Real.sin θ| ≤ |Real.sin θ| := by
      rw [abs_mul]
      calc |Real.cos (k * θ)| * |Real.sin θ| ≤ 1 * |Real.sin θ| :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |Real.sin θ| := one_mul _
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

/-- Step 7 for iteration count `j` succeeds with probability at most `(2j + 1)² a`. -/
lemma goodProb_attempt_le {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    (ha0 : 0 < goodProb χ (act U (ket 0))) (ha1 : goodProb χ (act U (ket 0)) < 1) (j : ℕ) :
    goodProb χ (attemptState U χ j) ≤ ((2 * j + 1 : ℕ) : ℝ) ^ 2 * goodProb χ (act U (ket 0)) := by
  set a := goodProb χ (act U (ket 0)) with ha
  have hroot : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hroot1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha1.le
  set θ := Real.arcsin (Real.sqrt a) with hθ
  have hsin : Real.sin θ = Real.sqrt a := Real.sin_arcsin (by linarith) hroot1
  have hsq : Real.sin θ ^ 2 = a := by rw [hsin, Real.sq_sqrt ha0.le]
  have hp : goodProb χ (attemptState U χ j) = Real.sin ((2 * (j : ℝ) + 1) * θ) ^ 2 :=
    measureAfter_proof n U χ hU ha0 ha1 θ hsq (Real.arcsin_pos.mpr hroot).le
      (Real.arcsin_le_pi_div_two _) j
  have hcast : (2 * (j : ℝ) + 1) * θ = ((2 * j + 1 : ℕ) : ℝ) * θ := by
    push_cast
    ring
  rw [hp, hcast, ← sq_abs]
  have h := abs_sin_nat_mul_le θ (2 * j + 1)
  calc |Real.sin (((2 * j + 1 : ℕ) : ℝ) * θ)| ^ 2
      ≤ (((2 * j + 1 : ℕ) : ℝ) * |Real.sin θ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = ((2 * j + 1 : ℕ) : ℝ) ^ 2 * a := by rw [mul_pow, sq_abs, hsq]

/-- "Vanishingly small": step 7 with range `M` succeeds with probability at most `(2M + 1)² a`. -/
lemma stepSevenProb_le {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    (ha0 : 0 < goodProb χ (act U (ket 0))) (ha1 : goodProb χ (act U (ket 0)) < 1) {M : ℕ}
    (hM : 0 < M) :
    stepSevenProb U χ M ≤ (2 * (M : ℝ) + 1) ^ 2 * goodProb χ (act U (ket 0)) := by
  set a := goodProb χ (act U (ket 0)) with ha
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hone : ∑ _j ∈ Finset.Icc 1 M, (1 / (M : ℝ)) * ((2 * (M : ℝ) + 1) ^ 2 * a) =
      (2 * (M : ℝ) + 1) ^ 2 * a := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp
  rw [← hone]
  refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (goodProb_attempt_le hU χ ha0 ha1 j).trans ?_
  have hjM : j ≤ M := (Finset.mem_Icc.1 hj).2
  have hjM' : (j : ℝ) ≤ M := by exact_mod_cast hjM
  refine mul_le_mul_of_nonneg_right ?_ ha0.le
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma two_le_rangeSize {c : ℝ} (hc : 1 < c) (l : ℕ) : 2 ≤ rangeSize c l := by
  have h : 1 < rangeSize c l := by
    rw [rangeSize, Nat.lt_ceil]
    exact_mod_cast one_lt_pow₀ hc (Nat.succ_ne_zero l)
  exact h

/-- A round stops the run with probability at most `28 a c^(2(l+1))`. -/
lemma one_sub_failProb_le {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    (ha0 : 0 < goodProb χ (act U (ket 0))) (ha1 : goodProb χ (act U (ket 0)) < 1) {c : ℝ}
    (hc : 1 < c) (l : ℕ) :
    1 - failProb U χ (rangeSize c l) ≤
      28 * goodProb χ (act U (ket 0)) * (c ^ 2) ^ (l + 1) := by
  set a := goodProb χ (act U (ket 0)) with ha
  set M := rangeSize c l with hMdef
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast two_le_rangeSize hc l
  have hMpos : 0 < M := rangeSize_pos hc l
  have hA := stepSevenProb_le hU χ ha0 ha1 hMpos
  rw [← ha] at hA
  have hA0 := stepSevenProb_nonneg U χ M
  have hup : (M : ℝ) ≤ 2 * c ^ (l + 1) := by
    have h1 : (1 : ℝ) ≤ c ^ (l + 1) := one_le_pow₀ hc.le
    have h2 : (M : ℝ) < c ^ (l + 1) + 1 := Nat.ceil_lt_add_one (pow_nonneg (by linarith) _)
    linarith
  have hstep : 1 - failProb U χ M ≤ a + stepSevenProb U χ M := by
    rw [failProb, ← ha]
    have := mul_nonneg ha0.le hA0
    nlinarith
  have hpoly : 1 + (2 * (M : ℝ) + 1) ^ 2 ≤ 7 * (M : ℝ) ^ 2 := by nlinarith
  have hsq : (M : ℝ) ^ 2 ≤ 4 * (c ^ 2) ^ (l + 1) := by
    have h3 : (c ^ 2) ^ (l + 1) = (c ^ (l + 1)) ^ 2 := by ring
    rw [h3]
    calc (M : ℝ) ^ 2 ≤ (2 * c ^ (l + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hup 2
      _ = 4 * (c ^ (l + 1)) ^ 2 := by ring
  calc 1 - failProb U χ M ≤ a + (2 * (M : ℝ) + 1) ^ 2 * a := by linarith
    _ = (1 + (2 * (M : ℝ) + 1) ^ 2) * a := by ring
    _ ≤ 7 * (M : ℝ) ^ 2 * a := mul_le_mul_of_nonneg_right hpoly ha0.le
    _ ≤ 7 * (4 * (c ^ 2) ^ (l + 1)) * a :=
        mul_le_mul_of_nonneg_right (by linarith) ha0.le
    _ = 28 * a * (c ^ 2) ^ (l + 1) := by ring

/-- The product of numbers in `[0, 1]` is at least `1` minus the sum of their distances to `1`. -/
lemma one_sub_sum_le_prod (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (L : ℕ) :
    1 - ∑ i ∈ Finset.range L, (1 - f i) ≤ ∏ i ∈ Finset.range L, f i := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hP0 : 0 ≤ ∏ i ∈ Finset.range L, f i := Finset.prod_nonneg fun i _ => h0 i
    have hP1 : ∏ i ∈ Finset.range L, f i ≤ 1 := Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i
    have := mul_le_mul_of_nonneg_right hP1 (sub_nonneg.2 (h1 L))
    nlinarith

/-- **BHMT Theorem 3**, its lower half. -/
theorem theorem3Lower_proof : Theorem3Lower.{u} := by
  intro c hc1 hc2 n U χ hU Ω _ P _ rounds hrun ha0
  set a := goodProb χ (act U (ket 0)) with ha
  have hc0 : 0 < c := by linarith
  have hcc : 1 < c ^ 2 := one_lt_pow₀ hc1 two_ne_zero
  set ε := Real.sqrt ((c ^ 2 - 1) / (56 * c ^ 2)) with hε
  have hfrac : 0 < (c ^ 2 - 1) / (56 * c ^ 2) := div_pos (by linarith) (by positivity)
  have hε0 : 0 < ε := Real.sqrt_pos.mpr hfrac
  have hεsq : ε ^ 2 = (c ^ 2 - 1) / (56 * c ^ 2) := Real.sq_sqrt hfrac.le
  have hεsmall : ε ^ 2 < 1 / 56 := by
    rw [hεsq, div_lt_iff₀ (by positivity)]
    linarith
  have hroot : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hrootsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
  have hconst : qsearchLowerConst c / Real.sqrt a = 1 / 4 * (ε / Real.sqrt a) := by
    rw [qsearchLowerConst, ← hε]
    ring
  rw [hconst]
  by_cases hbig : ε ^ 2 ≤ a
  · -- `a ≥ ε²`: every run costs at least one application.
    have hle : ε ≤ Real.sqrt a := Real.le_sqrt_of_sq_le hbig
    have hone : (1 : ℝ≥0∞) ≤ ∫⁻ ω, cost χ rounds ω ∂P := by
      refine le_trans ?_ (le_lintegral_cost hrun 0)
      rw [measure_reach hrun hU hc1, Finset.prod_range_zero, one_mul]
      exact one_le_lintegral_roundCost hU χ hc1 0
    refine le_trans (ENNReal.ofReal_le_one.2 ?_) hone
    have : ε / Real.sqrt a ≤ 1 := (div_le_one hroot).2 hle
    linarith
  · -- `a < ε²`: the run reaches a round with `M > ε/√a`, with probability at least `1/2`.
    rw [not_le] at hbig
    have ha1 : a < 1 := by linarith
    set t := ε / Real.sqrt a with ht
    have ht1 : 1 ≤ t := by
      rw [ht, one_le_div hroot]
      exact ((Real.sqrt_lt' hε0).2 hbig).le
    obtain ⟨L, hL1, hL2⟩ := exists_nat_pow_near ht1 hc1
    have hf0 : ∀ i, 0 ≤ failProb U χ (rangeSize c i) := fun i =>
      failProb_nonneg hU χ (rangeSize_pos hc1 i)
    have hf1 : ∀ i, failProb U χ (rangeSize c i) ≤ 1 := fun i =>
      failProb_le_one hU χ (rangeSize_pos hc1 i)
    have hS : ∑ i ∈ Finset.range L, (1 - failProb U χ (rangeSize c i)) ≤ 1 / 2 := by
      have hccm : 0 < c ^ 2 - 1 := by linarith
      calc ∑ i ∈ Finset.range L, (1 - failProb U χ (rangeSize c i))
          ≤ ∑ i ∈ Finset.range L, 28 * a * (c ^ 2) ^ (i + 1) :=
            Finset.sum_le_sum fun i _ => one_sub_failProb_le hU χ ha0 ha1 hc1 i
        _ = 28 * a * ∑ i ∈ Finset.range L, (c ^ 2) ^ (i + 1) := by rw [Finset.mul_sum]
        _ ≤ 28 * a * ((c ^ 2) ^ (L + 1) / (c ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_left (sum_pow_succ_le hcc L) (by positivity)
        _ ≤ 1 / 2 := by
            have htsq : a * t ^ 2 = ε ^ 2 := by
              rw [ht, div_pow, hrootsq]
              field_simp
            have hpow : (c ^ 2) ^ (L + 1) = c ^ 2 * (c ^ L) ^ 2 := by ring
            have hsq : (c ^ L) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) hL1 2
            have hkey : a * (c ^ L) ^ 2 ≤ ε ^ 2 := by
              rw [← htsq]
              exact mul_le_mul_of_nonneg_left hsq ha0.le
            rw [hpow, hεsq] at *
            rw [show 28 * a * (c ^ 2 * (c ^ L) ^ 2 / (c ^ 2 - 1)) =
              28 * c ^ 2 * (a * (c ^ L) ^ 2) / (c ^ 2 - 1) by ring]
            rw [div_le_iff₀ hccm]
            calc 28 * c ^ 2 * (a * (c ^ L) ^ 2)
                ≤ 28 * c ^ 2 * ((c ^ 2 - 1) / (56 * c ^ 2)) :=
                  mul_le_mul_of_nonneg_left hkey (by positivity)
              _ = 1 / 2 * (c ^ 2 - 1) := by
                  field_simp
                  ring
    have hprod : 1 / 2 ≤ ∏ i ∈ Finset.range L, failProb U χ (rangeSize c i) := by
      have := one_sub_sum_le_prod (fun i => failProb U χ (rangeSize c i)) hf0 hf1 L
      linarith
    have hM : t ≤ (rangeSize c L : ℝ) + 2 := by
      have : c ^ (L + 1) ≤ (rangeSize c L : ℝ) := Nat.le_ceil _
      linarith
    have hprodnn : 0 ≤ ∏ i ∈ Finset.range L, failProb U χ (rangeSize c i) := by linarith
    have hterm := (mul_le_mul_right
      (mul_le_lintegral_roundCost hU χ hc1 L) (P (reach χ rounds L))).trans
      (le_lintegral_cost hrun L)
    refine le_trans ?_ hterm
    rw [measure_reach hrun hU hc1,
      ← ENNReal.ofReal_prod_of_nonneg fun i _ => hf0 i, attemptState_zero hU, ← ha,
      show (rangeSize c L : ℝ≥0∞) + 2 = ENNReal.ofReal ((rangeSize c L : ℝ) + 2) by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast]
        norm_num,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hprodnn]
    apply ENNReal.ofReal_le_ofReal
    have hta : 1 / 2 ≤ 1 - a := by linarith
    calc 1 / 4 * t = 1 / 2 * (1 / 2 * t) := by ring
      _ ≤ (∏ i ∈ Finset.range L, failProb U χ (rangeSize c i)) *
          ((1 - a) * ((rangeSize c L : ℝ) + 2)) :=
          mul_le_mul hprod (mul_le_mul hta hM (by positivity) (by linarith)) (by positivity)
            hprodnn

/-- **The statement of item `AAUNK` in full.** -/
theorem statement2 : Statement2.{u} :=
  ⟨statement, theorem3Lower_proof⟩

end

end QCertBench.AAUNK
