import QAlgLib.EXACTAMP.Statement
import QAlgLib.QSPREAL.Cor10
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# EXACTAMP: the response polynomial (Lemmas A.1 and A.2 = V.1)

YZZ26 Appendix A. Lemma A.1 is GSLW Corollary 10 (item `QSPREAL`). For Lemma A.2, `Q = 2m + 1` is
the smallest positive odd integer with `sin(π/(2Q)) ≤ c` (A2), which gives (A3). With
`β = sin(π/(2Q))/c ≤ 1`, Lemma A.1 completes `p₀(x) = (−1)^m T_Q(βx)` to `P`, and `p₀(c) = 1` with
`|P(c)| ≤ 1` gives `P(c) = 1`.
-/

namespace QAlgLib.EXACTAMP

open Polynomial
open QAlgLib.QSPCHAR (HasParity)

noncomputable section

/-- **YZZ26 Lemma A.1**, from GSLW Corollary 10. -/
theorem lemmaA1 : LemmaA1 := fun Q hQ p₀ hdeg hpar hb => by
  obtain ⟨P, hre, hP, -⟩ := QSPREAL.corollary10 Q hQ p₀ hdeg hpar hb
  exact ⟨P, hre, hP⟩

/-- (A2)–(A3): the smallest odd `Q = 2m + 1` with `sin(π/(2Q)) ≤ c` has `1/c ≤ Q ≤ π/(2c) + 2`, by
`2x/π ≤ sin x ≤ x` on `[0, π/2]` and minimality at `Q − 2`. -/
theorem exists_degree {c : ℝ} (h0 : 0 < c) :
    ∃ m : ℕ, Real.sin (Real.pi / (2 * ((2 * m + 1 : ℕ) : ℝ))) ≤ c ∧
      1 / c ≤ ((2 * m + 1 : ℕ) : ℝ) ∧ ((2 * m + 1 : ℕ) : ℝ) ≤ Real.pi / (2 * c) + 2 := by
  classical
  have hπ := Real.pi_pos
  have hex : ∃ m : ℕ, Real.sin (Real.pi / (2 * ((2 * m + 1 : ℕ) : ℝ))) ≤ c := by
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.pi / c)
    refine ⟨m, (Real.sin_le (by positivity)).trans ?_⟩
    rw [div_lt_iff₀ h0] at hm
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h0.le]
  have hspec := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, c < Real.sin (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) :=
    fun k hk => not_le.1 (Nat.find_min hex hk)
  generalize Nat.find hex = m at hspec hmin
  have hq : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hq1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (2 * m)
  refine ⟨m, hspec, (one_div_le h0 hq).2 ?_, ?_⟩
  · refine le_trans ?_ ((Real.mul_le_sin (by positivity) ?_).trans hspec)
    · rw [div_mul_div_comm, mul_comm (2 : ℝ) Real.pi, mul_div_mul_left _ _ hπ.ne']
      rw [div_le_div_iff₀ hq (by positivity)]
      linarith
    · rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
  · rcases m with _ | k
    · have : 0 < Real.pi / (2 * c) := by positivity
      norm_num
      linarith
    · have h1 := (hmin k (Nat.lt_succ_self k)).trans_le
        (Real.sin_le (x := Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) (by positivity))
      have hk : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
      rw [lt_div_iff₀ (by positivity)] at h1
      have h2 : ((2 * k + 1 : ℕ) : ℝ) ≤ Real.pi / (2 * c) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h3 : ((2 * (k + 1) + 1 : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [h3]
      linarith

/-- **YZZ26 Lemma V.1 = Lemma A.2.** -/
theorem lemmaV1 : LemmaV1 := by
  intro c h0 h1
  obtain ⟨m, hsin, hlo, hhi⟩ := exists_degree h0
  have hπ := Real.pi_pos
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  generalize hQ : 2 * m + 1 = Q at hsin hlo hhi hodd
  have hQ1 : 1 ≤ Q := by omega
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hQm : (Q : ℝ) = 2 * m + 1 := by rw [← hQ]; push_cast; ring
  have hs0 : 0 < Real.sin (Real.pi / (2 * (Q : ℝ))) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Real.sin (Real.pi / (2 * (Q : ℝ))) / c := ⟨_, rfl⟩
  have hβ0 : 0 < β := hβ ▸ div_pos hs0 h0
  have hβ1 : β ≤ 1 := hβ ▸ (div_le_one h0).2 hsin
  have hβc : β * c = Real.sin (Real.pi / (2 * (Q : ℝ))) := by rw [hβ, div_mul_cancel₀ _ h0.ne']
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ[X],
      p₀ = C ((-1 : ℝ) ^ m) * (Chebyshev.T ℝ (Q : ℤ)).comp (C β * X) := ⟨_, rfl⟩
  have hsign : ((-1 : ℝ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have heval : ∀ x : ℝ, p₀.eval x = (-1) ^ m * (Chebyshev.T ℝ (Q : ℤ)).eval (β * x) := fun x => by
    rw [hp₀, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X]
  have hdeg : p₀.natDegree = Q := by
    rw [hp₀, natDegree_C_mul hsign, natDegree_comp, Chebyshev.natDegree_T,
      natDegree_C_mul_X _ hβ0.ne', mul_one, Int.natAbs_natCast]
  have hpar : HasParity p₀ (Q : ℤ) := by
    refine Or.inr ⟨by exact_mod_cast hodd, fun n hn => ?_⟩
    have hneg : p₀.comp (C (-1) * X) = -p₀ := by
      refine Polynomial.funext fun x => ?_
      rw [eval_comp, eval_mul, eval_C, eval_X, eval_neg, heval, heval, neg_one_mul, mul_neg,
        Chebyshev.T_eval_neg, Int.negOnePow_odd _ (by exact_mod_cast hodd)]
      push_cast
      ring
    have h := congrArg (fun q : ℝ[X] => q.coeff n) hneg
    simp only [comp_C_mul_X_coeff, coeff_neg, hn.neg_one_pow, mul_one] at h
    linarith
  have hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p₀.eval x| ≤ 1 := fun x hx => by
    rw [heval, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine Chebyshev.abs_eval_T_real_le_one _ ?_
    rw [abs_mul, abs_of_pos hβ0]
    exact (mul_le_mul hβ1 (abs_le.2 hx) (abs_nonneg x) zero_le_one).trans_eq (one_mul 1)
  have hc : p₀.eval c = 1 := by
    rw [heval, hβc, ← Real.cos_pi_div_two_sub, Chebyshev.T_real_cos]
    have : ((Q : ℤ) : ℝ) * (Real.pi / 2 - Real.pi / (2 * (Q : ℝ))) = m * Real.pi := by
      have h2 : (Q : ℝ) * (Real.pi / (2 * (Q : ℝ))) = Real.pi / 2 := by field_simp
      rw [Int.cast_natCast, mul_sub, h2, hQm]
      ring
    rw [this, Real.cos_nat_mul_pi, ← mul_pow]
    norm_num
  obtain ⟨P, hre, hP⟩ := lemmaA1 Q hQ1 p₀ hdeg hpar hb
  refine ⟨Q, P, hodd, hlo, hhi, hP, ?_⟩
  have hPre : (P.eval (c : ℂ)).re = 1 := by rw [← QSPCHAR.isRePart_eval hre, hc]
  have hPn := hP.2.2.1 c ⟨by linarith, h1⟩
  have hsq : (P.eval (c : ℂ)).re * (P.eval (c : ℂ)).re +
      (P.eval (c : ℂ)).im * (P.eval (c : ℂ)).im ≤ 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) hPn
  have him : (P.eval (c : ℂ)).im = 0 := by
    rw [hPre] at hsq
    nlinarith [mul_self_nonneg (P.eval (c : ℂ)).im]
  exact Complex.ext (by rw [hPre, Complex.one_re]) (by rw [him, Complex.one_im])

end

end QAlgLib.EXACTAMP
