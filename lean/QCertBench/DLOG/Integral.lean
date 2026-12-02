import QCertBench.DLOG.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# DLOG: the sum in (6.16) against its integral

Shor replaces `∑_{b=0}^{p−2} cos(π/6 + π|b/(p−2) − 1/2|)` (the lower bound (6.15) on the components)
by `(p − 2)∫_0^1 cos(π/6 + π|u − 1/2|) du = (p − 2)(√3 − 1)/π`, dropping an `O(1)` term. Here, with
`N = p − 2`:
* `integral_hfun`: `∫_0^N cos(π/6 + π|t − N/2|/N) dt = N(√3 − 1)/π`;
* `sum_hfun_ge`: the sum over `b = 0, …, N` is at least that integral minus `3` (the function rises
  on `[0, N/2]` and falls on `[N/2, N]`; Mathlib's sum–integral comparisons);
* `const_gt`: `(√3 − 1)/π ≥ 0.2329`, and `final_ineq`: `(N + 1)²/20 ≤ (0.2329N − 3)²` for
  `N ≥ 398`, the explicit "`p` large enough".
-/

namespace QCertBench.DLOG

open Finset

noncomputable section

/-- `cos(π/6 + π|t − N/2|/N)`, the lower bound of (6.15) on the `b`-th component at `t = b`. -/
def hfun (N : ℕ) (t : ℝ) : ℝ :=
  Real.cos (Real.pi / 6 + Real.pi * |t - N / 2| / N)

lemma hfun_continuous (N : ℕ) : Continuous (hfun N) := by
  unfold hfun
  fun_prop

lemma hfun_arg_nonneg (N : ℕ) (t : ℝ) : 0 ≤ Real.pi / 6 + Real.pi * |t - N / 2| / N := by
  have := Real.pi_pos
  positivity

lemma hfun_arg_le (N : ℕ) (hN : 0 < N) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ N) :
    Real.pi / 6 + Real.pi * |t - N / 2| / N ≤ 2 * Real.pi / 3 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hab : |t - N / 2| ≤ N / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : Real.pi * |t - N / 2| / N ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hN']
    have := mul_le_mul_of_nonneg_left hab Real.pi_pos.le
    linarith
  linarith

lemma hfun_le_cos (N : ℕ) (hN : 0 < N) (t ψ : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ N)
    (hψ : |ψ| ≤ Real.pi / 6 + Real.pi * |t - N / 2| / N) : hfun N t ≤ Real.cos ψ := by
  rw [← Real.cos_abs ψ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ψ)
    (by linarith [hfun_arg_le N hN t h0 h1, Real.pi_pos]) hψ

lemma hfun_monotoneOn (N : ℕ) (hN : 0 < N) : MonotoneOn (hfun N) (Set.Icc 0 ((N : ℝ) / 2)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  intro s hs t ht hst
  unfold hfun
  apply Real.cos_le_cos_of_nonneg_of_le_pi (hfun_arg_nonneg N t)
  · linarith [hfun_arg_le N hN s hs.1 (by linarith [hs.2]), Real.pi_pos]
  · have h : |t - N / 2| ≤ |s - N / 2| := by
      rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith [hs.2])]
      linarith
    have := Real.pi_pos
    gcongr

lemma hfun_antitoneOn (N : ℕ) (hN : 0 < N) :
    AntitoneOn (hfun N) (Set.Icc ((N : ℝ) / 2) N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  intro s hs t ht hst
  unfold hfun
  apply Real.cos_le_cos_of_nonneg_of_le_pi (hfun_arg_nonneg N s)
  · linarith [hfun_arg_le N hN t (by linarith [ht.1]) ht.2, Real.pi_pos]
  · have h : |s - N / 2| ≤ |t - N / 2| := by
      rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith [ht.1])]
      linarith
    have := Real.pi_pos
    gcongr

/-- `∫_0^N cos(π/6 + π|t − N/2|/N) dt = N(√3 − 1)/π`. -/
lemma integral_hfun (N : ℕ) (hN : 0 < N) :
    ∫ t in (0 : ℝ)..N, hfun N t = N * ((Real.sqrt 3 - 1) / Real.pi) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hN'.ne'
  have hpi := Real.pi_pos
  have hpine : Real.pi ≠ 0 := hpi.ne'
  have hc := hfun_continuous N
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (N / 2))
    (hc.intervalIntegrable (N / 2) N)]
  have h1 : ∫ t in (0 : ℝ)..(N / 2), hfun N t =
      ∫ t in (0 : ℝ)..(N / 2), Real.cos (2 * Real.pi / 3 - t * (Real.pi / N)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by positivity)] at ht
    simp only [hfun]
    rw [abs_of_nonpos (by linarith [ht.2])]
    congr 1
    field_simp
    ring
  have h2 : ∫ t in ((N : ℝ) / 2)..N, hfun N t =
      ∫ t in ((N : ℝ) / 2)..N, Real.cos (t * (Real.pi / N) - Real.pi / 3) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [hfun]
    rw [abs_of_nonneg (by linarith [ht.1])]
    congr 1
    field_simp
    ring
  have F1 : ∫ t in (0 : ℝ)..(N / 2), Real.cos (2 * Real.pi / 3 - t * (Real.pi / N)) =
      (-(N / Real.pi)) * Real.sin (2 * Real.pi / 3 - (N / 2) * (Real.pi / N)) -
        (-(N / Real.pi)) * Real.sin (2 * Real.pi / 3 - 0 * (Real.pi / N)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (-(N / Real.pi)) * Real.sin (2 * Real.pi / 3 - x * (Real.pi / N)))
    · intro t _
      have := (((hasDerivAt_mul_const (x := t) (Real.pi / N)).const_sub (2 * Real.pi / 3)).sin).const_mul
        (-(N / Real.pi))
      convert this using 1
      field_simp
    · exact (by fun_prop : Continuous fun t : ℝ =>
        Real.cos (2 * Real.pi / 3 - t * (Real.pi / N))).intervalIntegrable _ _
  have F2 : ∫ t in ((N : ℝ) / 2)..N, Real.cos (t * (Real.pi / N) - Real.pi / 3) =
      (N / Real.pi) * Real.sin (N * (Real.pi / N) - Real.pi / 3) -
        (N / Real.pi) * Real.sin ((N / 2) * (Real.pi / N) - Real.pi / 3) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (N / Real.pi) * Real.sin (x * (Real.pi / N) - Real.pi / 3))
    · intro t _
      have := (((hasDerivAt_mul_const (x := t) (Real.pi / N)).sub_const (Real.pi / 3)).sin).const_mul
        (N / Real.pi)
      convert this using 1
      field_simp
    · exact (by fun_prop : Continuous fun t : ℝ =>
        Real.cos (t * (Real.pi / N) - Real.pi / 3)).intervalIntegrable _ _
  have e1 : 2 * Real.pi / 3 - (N / 2) * (Real.pi / N) = Real.pi / 6 := by
    field_simp
    ring
  have e2 : 2 * Real.pi / 3 - 0 * (Real.pi / N) = Real.pi - Real.pi / 3 := by ring
  have e3 : (N : ℝ) * (Real.pi / N) - Real.pi / 3 = Real.pi - Real.pi / 3 := by
    field_simp
  have e4 : (N / 2) * (Real.pi / N) - Real.pi / 3 = Real.pi / 6 := by
    field_simp
    ring
  rw [h1, h2, F1, F2, e1, e2, e3, e4, Real.sin_pi_sub, Real.sin_pi_div_six, Real.sin_pi_div_three]
  field_simp
  ring

/-- The sum over `b = 0, …, N` is at least the integral minus `3`. -/
lemma sum_hfun_ge (N : ℕ) (hN : 0 < N) :
    (N : ℝ) * ((Real.sqrt 3 - 1) / Real.pi) - 3 ≤ ∑ b ∈ range (N + 1), hfun N b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := hfun_continuous N
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, 2 * M ≤ N ∧ N ≤ 2 * M + 1 := ⟨N / 2, by omega, by omega⟩
  have hMN : M + 1 ≤ N := by omega
  have hM1r : 2 * (M : ℝ) ≤ N := by exact_mod_cast hM1
  have hM2r : (N : ℝ) ≤ 2 * M + 1 := by exact_mod_cast hM2
  have hK : ((N - M - 1 : ℕ) : ℝ) = N - M - 1 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (show N - M - 1 + M + 1 = N by omega)
    push_cast at h
    linarith
  have hsum : ∑ b ∈ range (N + 1), hfun N b =
      hfun N 0 + ∑ i ∈ range M, hfun N ((i : ℝ) + 1) +
        ∑ i ∈ range (N - M - 1), hfun N ((M : ℝ) + 1 + (i : ℝ)) + hfun N N := by
    rw [show N + 1 = (M + 1) + ((N - M - 1) + 1) by omega, Finset.sum_range_add,
      Finset.sum_range_succ', Finset.sum_range_succ, show M + 1 + (N - M - 1) = N by omega]
    push_cast
    ring
  have hmono : ∫ x in (0 : ℝ)..(0 : ℝ) + (M : ℕ), hfun N x ≤
      ∑ i ∈ range M, hfun N ((0 : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
    apply MonotoneOn.integral_le_sum
    apply (hfun_monotoneOn N hN).mono
    intro t ht
    exact ⟨ht.1, by linarith [ht.2]⟩
  simp only [zero_add] at hmono
  push_cast at hmono
  have hanti : ∫ x in ((M : ℝ) + 1)..((M : ℝ) + 1) + ((N - M - 1 : ℕ) : ℝ), hfun N x ≤
      ∑ i ∈ range (N - M - 1), hfun N ((M : ℝ) + 1 + (i : ℝ)) := by
    apply AntitoneOn.integral_le_sum
    apply (hfun_antitoneOn N hN).mono
    intro t ht
    rw [hK] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hK, show (M : ℝ) + 1 + (N - M - 1) = N by ring] at hanti
  have hmid : ∫ x in (M : ℝ)..(M : ℝ) + 1, hfun N x ≤ 1 := by
    calc ∫ x in (M : ℝ)..(M : ℝ) + 1, hfun N x ≤ ∫ _ in (M : ℝ)..(M : ℝ) + 1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) (fun x _ => Real.cos_le_one _)
      _ = 1 := by simp
  have hsplit : ∫ x in (0 : ℝ)..N, hfun N x = (∫ x in (0 : ℝ)..M, hfun N x) +
      (∫ x in (M : ℝ)..(M : ℝ) + 1, hfun N x) + ∫ x in ((M : ℝ) + 1)..N, hfun N x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
  have hlo0 : -1 ≤ hfun N 0 := Real.neg_one_le_cos _
  have hloN : -1 ≤ hfun N N := Real.neg_one_le_cos _
  rw [hsum, ← integral_hfun N hN, hsplit]
  linarith

lemma const_gt : (0.2329 : ℝ) ≤ (Real.sqrt 3 - 1) / Real.pi := by
  have h3 : (1.7317 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hpi := Real.pi_lt_d6
  rw [le_div_iff₀ Real.pi_pos]
  nlinarith

lemma final_ineq (N : ℝ) (hN : 398 ≤ N) (K : ℝ) (hK : 0.2329 ≤ K) :
    (N + 1) ^ 2 / 20 ≤ (N * K - 3) ^ 2 ∧ 0 ≤ N * K - 3 := by
  have h1 : 0.2329 * N - 3 ≤ N * K - 3 := by nlinarith
  have h2 : 0 ≤ 0.2329 * N - 3 := by linarith
  have h3 : (N + 1) ^ 2 / 20 ≤ (0.2329 * N - 3) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hN)]
  exact ⟨h3.trans (pow_le_pow_left₀ h2 h1 2), h2.trans h1⟩

end

end QCertBench.DLOG
