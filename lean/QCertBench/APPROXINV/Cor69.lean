import QCertBench.APPROXINV.Statement
import QCertBench.APPROXTAYLOR.Main

/-!
# APPROXINV: `GSLW` Corollary 69

The source's proof, with the corrections of R3: Theorem 68 (`QCertBench.APPROXTAYLOR.statement.theorem68`,
accepted) with `J = 2`, `(x₁, r₁, δ₁) = (−1, 1 − δ, δ/2)`, `(x₂, r₂, δ₂) = (1, 1 − δ, δ/2)`, so that Theorem 68's
`δ` is `δ/2`;
* `f(y) = (3/4)(δ/y)`, with the series `f(−1 + u) = −(3δ/4) ∑_k u^k` and `f(1 + u) = (3δ/4) ∑_k (−u)^k` for
  `|u| ≤ 1 − 3δ/4` (`series_left`, `series_right`), of weight `(3δ/4) ∑_k (1 − δ/2)^k = 3/2`, so `B = 3/2`
  (APPROXINV-1; the printed `B = 1` fails, `Sanity.corollary69_printed_weight`);
* Theorem 68 at `ε' = min(ε, 1/6) ≤ 1/(2BJ)` (APPROXINV-2), with `3/ε' ≤ (1/ε)^5` for the degree;
* `|P| ≤ 1` on `[−1, 1]` from Theorem 68's second bound with `M = 1 = sup |f|` over
  `I + [−δ/4, δ/4] ⊆ {|y| ≥ 3δ/4}`;
* "the odd real part" `oddRe P`, the real parts of the odd-index coefficients:
  `2 oddRe P (x) = Re P(x) − Re P(−x)` (`eval_oddRe`); since `f` is real and odd and the domains are symmetric,
  both bounds pass to it.
-/

namespace QCertBench.APPROXINV

open Polynomial QCertBench.QSPCHAR QCertBench.APPROXTAYLOR

noncomputable section

/-! ### The odd real part -/

/-- The odd real part of `P ∈ ℂ[x]`: `∑_{i odd} Re(P_i) x^i`. -/
def oddRe (P : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (if Odd i then (P.coeff i).re else 0) * X ^ i

theorem isOddPoly_oddRe (P : ℂ[X]) : IsOddPoly (oddRe P) := by
  intro k hk
  simp only [oddRe, finsetSum_coeff, coeff_C_mul_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h1 h2
  · subst h1
    exact absurd h2 (Nat.not_odd_iff_even.mpr hk)
  · rfl
  · rfl

theorem natDegree_oddRe_le (P : ℂ[X]) : (oddRe P).natDegree ≤ P.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := Finset.mem_range.mp hi
  omega

/-- `2 · oddRe P (x) = Re P(x) − Re P(−x)` for real `x`. -/
theorem eval_oddRe (P : ℂ[X]) (x : ℝ) :
    2 * (oddRe P).eval x = (P.eval (x : ℂ)).re - (P.eval (-(x : ℂ))).re := by
  rw [eval_eq_sum_range (p := P) (x : ℂ), eval_eq_sum_range (p := P) (-(x : ℂ))]
  simp only [oddRe, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (P.coeff i * (x : ℂ) ^ i).re = (P.coeff i).re * x ^ i := by
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have h2 : (P.coeff i * (-(x : ℂ)) ^ i).re = (P.coeff i).re * (-x) ^ i := by
    rw [show (-(x : ℂ)) = ((-x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_pow,
      Complex.re_mul_ofReal]
  rw [h1, h2]
  split_ifs with hi
  · rw [hi.neg_pow]
    ring
  · rw [(Nat.not_odd_iff_even.mp hi).neg_pow]
    ring

/-! ### The configuration -/

/-- Centres `x₁ = −1`, `x₂ = 1` (indices `0, 1`). -/
def xC : ℕ → ℝ := fun j => if j = 0 then -1 else 1

/-- Radii `1 − δ`. -/
def rC (δ : ℝ) : ℕ → ℝ := fun _ => 1 - δ

/-- `δ_j = δ/2`. -/
def dC (δ : ℝ) : ℕ → ℝ := fun _ => δ / 2

/-- `f(y) = (3/4)(δ/y)` as a complex function. -/
def fC (δ : ℝ) : ℝ → ℂ := fun y => ((3 / 4 * (δ / y) : ℝ) : ℂ)

/-- The Taylor coefficients around `x₁ = −1` (`a_k = −3δ/4`) and `x₂ = 1` (`a_k = (3δ/4)(−1)^k`). -/
def aC (δ : ℝ) : ℕ → ℕ → ℂ := fun j k =>
  if j = 0 then -((3 * δ / 4 : ℝ) : ℂ) else ((3 * δ / 4 : ℝ) : ℂ) * (-1) ^ k

theorem norm_aC (δ : ℝ) (hδ : 0 < δ) (j k : ℕ) : ‖aC δ j k‖ = 3 * δ / 4 := by
  unfold aC
  have h : ‖((3 * δ / 4 : ℝ) : ℂ)‖ = 3 * δ / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  split_ifs
  · rw [norm_neg, h]
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, h]

/-- `f(−1 + u) = −(3δ/4) ∑_k u^k` for `|u| < 1`, at `y = −1 + u`. -/
theorem series_left (δ y : ℝ) (hy : |y + 1| < 1) :
    fC δ y = ∑' k : ℕ, aC δ 0 k * ((y - xC 0 : ℝ) : ℂ) ^ k := by
  have hu : ‖((y + 1 : ℝ) : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h] at hy
    norm_num at hy
  simp only [aC, xC, ite_true, sub_neg_eq_add]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hu]
  unfold fC
  have hy' : (1 : ℂ) - ((y + 1 : ℝ) : ℂ) = -(y : ℂ) := by push_cast; ring
  rw [hy']
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
  push_cast
  field_simp

/-- `f(1 + u) = (3δ/4) ∑_k (−u)^k` for `|u| < 1`, at `y = 1 + u`. -/
theorem series_right (δ y : ℝ) (hy : |y - 1| < 1) :
    fC δ y = ∑' k : ℕ, aC δ 1 k * ((y - xC 1 : ℝ) : ℂ) ^ k := by
  have hu : ‖(-((y - 1 : ℝ) : ℂ))‖ < 1 := by rwa [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h] at hy
    norm_num at hy
  simp only [aC, xC, one_ne_zero, ite_false]
  have e : ∀ k : ℕ, ((3 * δ / 4 : ℝ) : ℂ) * (-1) ^ k * ((y - 1 : ℝ) : ℂ) ^ k =
      ((3 * δ / 4 : ℝ) : ℂ) * (-((y - 1 : ℝ) : ℂ)) ^ k := by
    intro k
    rw [neg_pow]
    ring
  simp only [e]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hu]
  unfold fC
  have hy' : (1 : ℂ) - -((y - 1 : ℝ) : ℂ) = (y : ℂ) := by push_cast; ring
  rw [hy']
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
  push_cast
  field_simp

/-- Theorem 68's `δ` for this configuration is `δ/2`. -/
theorem isLeastC (δ : ℝ) (hδ : 0 < δ) :
    IsLeast (dC δ '' Set.Iio 2 ∪ (fun j => |gapAt xC (rC δ) j|) '' {j | j + 1 < 2}) (δ / 2) := by
  refine ⟨Or.inl ⟨0, by norm_num, rfl⟩, ?_⟩
  rintro y (⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩)
  · simp [dC]
  · have : j = 0 := by simp only [Set.mem_ofPred_eq] at hj; omega
    subst this
    simp only [gapAt, xC, rC]
    norm_num
    rw [abs_of_pos (by linarith)]
    linarith

/-- Membership in `unionIcc 2 xC (rC δ) w`: the two intervals `[−2 + δ − w, −δ + w]` and `[δ − w, 2 − δ + w]`. -/
theorem mem_unionIcc_iff (δ w y : ℝ) :
    y ∈ unionIcc 2 xC (rC δ) w ↔
      y ∈ Set.Icc (-1 - (1 - δ) - w) (-1 + (1 - δ) + w) ∨ y ∈ Set.Icc (1 - (1 - δ) - w) (1 + (1 - δ) + w) := by
  constructor
  · rintro ⟨j, hj, hy⟩
    interval_cases j
    · left; simpa [xC, rC] using hy
    · right; simpa [xC, rC] using hy
  · rintro (hy | hy)
    · exact ⟨0, by norm_num, by simpa [xC, rC] using hy⟩
    · exact ⟨1, by norm_num, by simpa [xC, rC] using hy⟩

/-! ### Corollary 69 -/

theorem corollary69 : Corollary69 := by
  obtain ⟨C68, hC68⟩ := statement.theorem68
  refine ⟨20 * max C68 0, fun ε δ hε hε2 hδ hδ2 => ?_⟩
  set ε' := min ε (1 / 6) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'6 : ε' ≤ 1 / 6 := min_le_right _ _
  -- the series hypotheses with `B = 3/2`
  have hser : ∀ j < 2, Summable (fun k : ℕ => ‖aC δ j k‖ * (rC δ j + dC δ j) ^ k) ∧
      ∑' k : ℕ, ‖aC δ j k‖ * (rC δ j + dC δ j) ^ k ≤ 3 / 2 ∧
      ∀ y ∈ Set.Icc (xC j - rC δ j - dC δ j / 2) (xC j + rC δ j + dC δ j / 2) ∩
          unionIcc 2 xC (rC δ) (δ / 2 / 2),
        fC δ y = ∑' k : ℕ, aC δ j k * ((y - xC j : ℝ) : ℂ) ^ k := by
    intro j hj
    have hρ : rC δ j + dC δ j = 1 - δ / 2 := by simp only [rC, dC]; ring
    have hρ0 : 0 ≤ 1 - δ / 2 := by linarith
    have hρ1 : 1 - δ / 2 < 1 := by linarith
    simp only [norm_aC δ hδ, hρ]
    refine ⟨(summable_geometric_of_lt_one hρ0 hρ1).mul_left _, ?_, ?_⟩
    · rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1,
        show (1 : ℝ) - (1 - δ / 2) = δ / 2 by ring, inv_div]
      field_simp
      norm_num
    · rintro y ⟨hy, -⟩
      simp only [xC, rC, dC] at hy
      interval_cases j
      · refine series_left δ y ?_
        rw [abs_lt]
        norm_num at hy
        constructor <;> linarith [hy.1, hy.2]
      · refine series_right δ y ?_
        rw [abs_lt]
        norm_num at hy
        constructor <;> linarith [hy.1, hy.2]
  obtain ⟨P, hdeg, hI, hM, -⟩ := hC68 2 xC (rC δ) (dC δ) (δ / 2) (by norm_num)
    (fun j hj => by
      interval_cases j <;>
        refine ⟨by norm_num [xC], ⟨by simp only [rC]; linarith, by simp only [rC]; linarith⟩,
          ⟨by simp only [dC]; linarith, by simp only [dC]; linarith⟩, by simp only [dC, rC]; linarith⟩)
    (fun j hj => by
      have : j = 0 := by omega
      subst this
      norm_num [xC])
    (fun i j h1 h2 => by omega)
    (isLeastC δ hδ) (by linarith)
    (fun j hj => by
      have : j = 0 := by omega
      subst this
      simp only [xC, rC]
      norm_num)
    (fC δ) (aC δ) (3 / 2) (by norm_num) hser ε' hε'pos (by norm_num; linarith)
  refine ⟨oddRe P, isOddPoly_oddRe P, ?_, ?_, ?_⟩
  · -- the degree: `3/ε' ≤ (1/ε)^5`
    have hinv : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have h35 : 3 / 2 * ((2 : ℕ) : ℝ) / ε' ≤ (1 / ε) ^ 5 := by
      rw [show (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 3 by norm_num]
      rcases le_or_gt ε (1 / 6) with h | h
      · have : ε' = ε := min_eq_left h
        rw [this]
        have h6 : (6 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
        calc 3 / ε = 3 * (1 / ε) := by ring
          _ ≤ (1 / ε) * (1 / ε) := by gcongr; linarith
          _ = (1 / ε) ^ 2 := by ring
          _ ≤ (1 / ε) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      · have : ε' = 1 / 6 := min_eq_right h.le
        rw [this]
        calc (3 : ℝ) / (1 / 6) ≤ 2 ^ 5 := by norm_num
          _ ≤ (1 / ε) ^ 5 := by gcongr
    have hlog : Real.log (3 / 2 * ((2 : ℕ) : ℝ) / ε') ≤ 5 * Real.log (1 / ε) := by
      calc Real.log (3 / 2 * ((2 : ℕ) : ℝ) / ε') ≤ Real.log ((1 / ε) ^ 5) :=
            Real.log_le_log (by positivity) h35
        _ = 5 * Real.log (1 / ε) := by rw [Real.log_pow]; norm_num
    have hlog1 : 1 ≤ 5 * Real.log (1 / ε) := by
      have := Real.log_two_gt_d9
      have := Real.log_le_log (by norm_num) hinv
      linarith
    have hmax : max 1 (Real.log (3 / 2 * ((2 : ℕ) : ℝ) / ε')) ≤ 5 * Real.log (1 / ε) :=
      max_le hlog1 hlog
    have hC : C68 ≤ max C68 0 := le_max_left _ _
    have hC0 : 0 ≤ max C68 0 := le_max_right _ _
    have hX : 0 ≤ ((2 : ℕ) : ℝ) / (δ / 2) * max 1 (Real.log (3 / 2 * ((2 : ℕ) : ℝ) / ε')) := by
      positivity
    calc ((oddRe P).natDegree : ℝ) ≤ P.natDegree := by exact_mod_cast natDegree_oddRe_le P
      _ ≤ C68 * (((2 : ℕ) : ℝ) / (δ / 2) * max 1 (Real.log (3 / 2 * ((2 : ℕ) : ℝ) / ε'))) := hdeg
      _ ≤ max C68 0 * (((2 : ℕ) : ℝ) / (δ / 2) * max 1 (Real.log (3 / 2 * ((2 : ℕ) : ℝ) / ε'))) := by
          gcongr
      _ ≤ max C68 0 * (((2 : ℕ) : ℝ) / (δ / 2) * (5 * Real.log (1 / ε))) := by gcongr
      _ = 20 * max C68 0 * (1 / δ * Real.log (1 / ε)) := by
          push_cast
          field_simp
          ring
  · -- the approximation on `[−1, 1] ∖ [−δ, δ]`
    intro x hx
    obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
    have hxδ : δ < |x| := by
      by_contra h
      push Not at h
      exact hx3 ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have hmem : ∀ y : ℝ, |y| ≤ 1 → δ < |y| → y ∈ unionIcc 2 xC (rC δ) 0 := by
      intro y hy1 hyδ
      rw [mem_unionIcc_iff]
      rcases le_or_gt 0 y with h | h
      · rw [abs_of_nonneg h] at hy1 hyδ
        right
        constructor <;> linarith
      · rw [abs_of_neg h] at hy1 hyδ
        left
        constructor <;> linarith
    have hpos := hI x (hmem x (abs_le.mpr ⟨hx1, hx2⟩) hxδ)
    have hneg := hI (-x) (hmem (-x) (by rw [abs_neg]; exact abs_le.mpr ⟨hx1, hx2⟩)
      (by rwa [abs_neg]))
    have hre : ∀ y : ℝ, ‖fC δ y - P.eval (y : ℂ)‖ ≤ ε' →
        |3 / 4 * (δ / y) - (P.eval (y : ℂ)).re| ≤ ε' := by
      intro y hy
      refine le_trans ?_ hy
      have := Complex.abs_re_le_norm (fC δ y - P.eval (y : ℂ))
      simpa [fC] using this
    have h1 := hre x hpos
    have h2 := hre (-x) hneg
    push_cast at h2
    have hodd : 3 / 4 * (δ / -x) = -(3 / 4 * (δ / x)) := by rw [div_neg]; ring
    rw [hodd] at h2
    have hQ := eval_oddRe P x
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · -- `|P| ≤ 1` on `[−1, 1]`
    have hf1 : ∀ y ∈ unionIcc 2 xC (rC δ) (δ / 2 / 2), ‖fC δ y‖ ≤ 1 := by
      intro y hy
      rw [mem_unionIcc_iff] at hy
      have hyabs : 3 * δ / 4 ≤ |y| := by
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_neg (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          linarith
      have hy0 : 0 < |y| := lt_of_lt_of_le (by positivity) hyabs
      simp only [fC, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_div, abs_of_pos hδ,
        ← mul_div_assoc, div_le_one hy0]
      linarith
    have hP := hM 1 hf1
    intro x hx
    have hp := hP x hx
    have hn := hP (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    push_cast at hn
    have hQ := eval_oddRe P x
    have r1 := Complex.abs_re_le_norm (P.eval (x : ℂ))
    have r2 := Complex.abs_re_le_norm (P.eval (-(x : ℂ)))
    rw [abs_le] at r1 r2 ⊢
    constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]

end

end QCertBench.APPROXINV
