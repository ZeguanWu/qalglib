import QCertBench.MEDIAN.Count
import QCertBench.MEDIAN.Tail

/-!
# MEDIAN: main theorem

`statement : Statement` proves Montanaro Lemma 1 by the argument of JVV Lemma 6.1 (p. 182), with
the constant `C = 1/(2(1/2 - γ)²)`:
* a median more than `ε` from `μ` needs at least `t/2` failed runs (`card_far_of_isMedian`);
* by Hoeffding, that has probability at most `exp(-2t(1/2 - γ)²)` (`prob_half_far_le`);
* `t ≥ C · log(1/δ)` makes this at most `δ`.

With no runs (`t = 0`) the hypothesis `C · log(1/δ) ≤ 0` forces `δ ≥ 1`.
-/

namespace QCertBench.MEDIAN

open MeasureTheory ProbabilityTheory

universe u

theorem statement : Statement.{u} := by
  intro γ hγ
  have hq : 0 < 2 * (1 / 2 - γ) ^ 2 := by
    have : 0 < 1 / 2 - γ := by linarith
    positivity
  refine ⟨1 / (2 * (1 / 2 - γ) ^ 2), ?_⟩
  intro δ hδ t ht Ω _ P _ X μ ε hX hind hfail
  -- the median fails only if at least half of the runs fail
  have hsub : {ω | ∃ m, IsMedian (fun i => X i ω) m ∧ ε < |m - μ|} ⊆
      {ω | t ≤ 2 * (Finset.univ.filter fun i => ε < |X i ω - μ|).card} := by
    rintro ω ⟨m, hm, hfar⟩
    exact card_far_of_isMedian hm hfar
  rcases Nat.eq_zero_or_pos t with h0 | htpos
  · -- no runs: the hypothesis on `t` forces `δ ≥ 1`
    subst h0
    have hδ1 : 1 ≤ δ := by
      by_contra hlt
      push Not at hlt
      have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ).2 hlt)
      have : 0 < 1 / (2 * (1 / 2 - γ) ^ 2) * Real.log (1 / δ) := mul_pos (by positivity) hlog
      simp only [Nat.cast_zero] at ht
      linarith
    exact measureReal_le_one.trans hδ1
  · refine (measureReal_mono hsub).trans
      ((prob_half_far_le P htpos X μ ε γ hγ.le hX hind hfail).trans ?_)
    -- `exp(-2t(1/2 - γ)²) ≤ exp(log δ) = δ`
    have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    rw [hlog] at ht
    have hcancel : 1 / (2 * (1 / 2 - γ) ^ 2) * -Real.log δ * (2 * (1 / 2 - γ) ^ 2) =
        -Real.log δ := by
      rw [mul_comm (1 / _) _, mul_assoc, one_div_mul_cancel hq.ne', mul_one]
    have hmul := mul_le_mul_of_nonneg_right ht hq.le
    rw [hcancel] at hmul
    calc Real.exp (-2 * t * (1 / 2 - γ) ^ 2) ≤ Real.exp (Real.log δ) :=
          Real.exp_le_exp.2 (by linarith)
      _ = δ := Real.exp_log hδ

end QCertBench.MEDIAN
