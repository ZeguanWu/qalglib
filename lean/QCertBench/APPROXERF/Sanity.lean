import QCertBench.APPROXERF.Main
import QCertBench.APPROXEXP.Sanity

/-!
# APPROXERF: sanity checks (not part of the proof)

The hypotheses can hold together on every printed range. The `O` bounds are positive on the whole range, so
they do not force degree `0`, and the error clauses exclude trivial outputs. At `β = 0` the polynomial
`p_{exp,0,n}` is the constant `1`, as `e^{−0·(x+1)}` is. The printed degree formula at `β = 1`, `ε = 1/2` is
`6`. Two coefficients are checked by hand. Two printed claims are refuted: Lemma 13 with (64) as printed,
`e^{−β(x−1)}` (APPROXERF-1), and the integration identity of Corollary 4's proof at odd `j` (APPROXERF-5).

Added after the proof (2026-11-03): Lemmas 13–14 at `β = 1`, `ε = 1/2` (`n = 6`); parity and degree of
`p_{gauss,γ,4}` and `p_{erf,k,5}`; `ε_{exp,β,n} > 0` for `β > 0`; the last equality of (71) off by a factor `2`
(APPROXERF-6); Corollaries 4–5 at `k = 1`, `ε = 1/2`, `δ = ±1`.
-/

namespace QCertBench.APPROXERF

open Polynomial QCertBench.QSPCHAR

noncomputable section

/-! ### The hypotheses can hold -/

/-- Lemma 13, Lemma 14, (63), (68): `β > 0` (or `≥ 0`) and `ε ∈ (0, 1/2]`, at small and large values. -/
example : (0 : ℝ) < 1 / 1000 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 := by norm_num

example : (0 : ℝ) < 1000 ∧ (0 : ℝ) < 1 / 10 ^ 6 ∧ (1 / 10 ^ 6 : ℝ) ≤ 1 / 2 := by norm_num

/-- Corollary 3: `γ ≥ 0` (including `γ = 0`), even `n`. Corollaries 4–5: `k > 0`, odd `n`, `δ ∈ [−1, 1]`
(both endpoints). -/
example : (0 : ℝ) ≤ 0 ∧ Even 0 ∧ (0 : ℝ) < 1 / 100 ∧ Odd 1 ∧ (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
    (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨le_rfl, ⟨0, rfl⟩, by norm_num, odd_one, ⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩

/-- The base of every `O` bound is positive on the whole range, for every `a` (`a = √β`, `γ` or `k`), so an
`O` bound never forces degree `0`. -/
theorem bigO_base_pos (a : ℝ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    0 < Real.sqrt ((a ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) := by
  have h2 : 0 < Real.log (1 / ε) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (APPROXEXP.log_two_le_log h0 h1)
  exact Real.sqrt_pos.2 (mul_pos (by positivity) h2)

/-- The same for Lemma 14's form `β + log(1/ε)`, `β > 0`. -/
theorem bigO_base_pos' {β ε : ℝ} (hβ : 0 < β) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    0 < Real.sqrt ((β + Real.log (1 / ε)) * Real.log (1 / ε)) := by
  have h2 : 0 < Real.log (1 / ε) :=
    lt_of_lt_of_le (Real.log_pos (by norm_num)) (APPROXEXP.log_two_le_log h0 h1)
  exact Real.sqrt_pos.2 (mul_pos (by linarith) h2)

/-! ### The error clauses are not trivial -/

/-- Lemma 13's error clause excludes every constant at `β = 1/2`, `ε = 1/4`: `e^{−β(x+1)}` falls from `1` at
`x = −1` to `e^{−1} < 1/2` at `x = 1`. -/
theorem constant_excluded (c : ℝ) :
    ¬ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(Polynomial.C c : ℝ[X]).eval x - fExp (1 / 2) x| ≤ 1 / 4 := by
  intro h
  have h1 := abs_le.1 (h (-1) (by norm_num))
  have h2 := abs_le.1 (h 1 (by norm_num))
  simp only [eval_C, fExp] at h1 h2
  have h3 : Real.exp (-(1 / 2 : ℝ) * (-1 + 1)) = 1 := by simp
  have h4 : Real.exp (-(1 / 2 : ℝ) * (1 + 1)) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    norm_num
  rw [h3] at h1
  rw [h4] at h2
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hi : (Real.exp 1)⁻¹ < 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- `erf(1) ≥ e^{−1}`: `2/√π ≥ 1` and `e^{−t²} ≥ e^{−1}` on `[0, 1]`. -/
theorem erf_one_ge : Real.exp (-1) ≤ erf 1 := by
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_le_four]
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hc : 1 ≤ 2 / Real.sqrt Real.pi := by rw [le_div_iff₀ hs]; linarith
  have hint : Real.exp (-1) ≤ ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := 1)
      (f := fun _ => Real.exp (-1)) (g := fun t => Real.exp (-t ^ 2)) (by norm_num)
      intervalIntegrable_const ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable 0 1)
      (fun t ht => Real.exp_le_exp.2 (by nlinarith [ht.1, ht.2]))
    simpa using h
  have hp : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  unfold erf
  nlinarith

/-- Corollary 4's error clause is not trivial: at `k = 1`, `ε = 1/4`, the zero polynomial fails at `x = 1`,
since `erf(1) ≥ e^{−1} > 1/3`. -/
theorem zero_excluded :
    ¬ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(0 : ℝ[X]).eval x - erf (1 * x)| ≤ 1 / 4 := by
  intro h
  have h1 := abs_le.1 (h 1 (by norm_num))
  simp only [eval_zero, one_mul, zero_sub] at h1
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : 1 / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) he
  linarith [h1.1, erf_one_ge]

/-! ### `β = 0`: the constant `1` -/

theorem besselI_zero_zero : besselI 0 0 = 1 := by
  unfold besselI
  rw [tsum_eq_single 0]
  · simp
  · intro m hm
    simp [hm]

theorem besselI_succ_zero (j : ℕ) : besselI (j + 1) 0 = 0 := by
  unfold besselI
  simp

/-- At `β = 0`, `p_{exp,0,n} = 1 = e^{−0·(x+1)}`, and `ε_{exp,0,n} = 0`. -/
theorem pExp_zero (n : ℕ) : pExp 0 n = 1 := by
  unfold pExp
  rw [Finset.sum_eq_zero]
  · simp [besselI_zero_zero]
  · intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (Finset.mem_Icc.1 hj).1; omega⟩
    simp [besselI_succ_zero]

theorem fExp_zero (x : ℝ) : fExp 0 x = 1 := by simp [fExp]

theorem epsExp_zero (n : ℕ) : epsExp 0 n = 0 := by
  unfold epsExp
  have : ∀ j : ℕ, |besselI (n + 1 + j) 0| = 0 := fun j => by
    rw [show n + 1 + j = (n + j) + 1 by omega, besselI_succ_zero, abs_zero]
  simp [this]

/-! ### The printed degree formula at one point -/

/-- Lemma 13–14's `n = ⌈√(2⌈max[βe², log(2/ε)]⌉ log(4/ε))⌉` at `β = 1`, `ε = 1/2` is `6`
(`⌈max[e², log 4]⌉ = 8`, `⌈√(16 log 8)⌉ = ⌈5.77…⌉`). -/
example : APPROXEXP.chosenD 1 (1 / 2) = 6 := APPROXEXP.chosenD_one_half

/-! ### Coefficients checked by hand -/

/-- `p_{erf,k,1}(x) = (2k e^{−k²/2}/√π) I_0(k²/2) x`: the sum in (70) is empty for `n = 1`. For small `k` this
is `≈ 2kx/√π`, the first Taylor term of `erf(kx)`. -/
theorem pErf_one (k : ℝ) :
    pErf k 1 = Polynomial.C (2 * k * Real.exp (-k ^ 2 / 2) / Real.sqrt Real.pi *
      besselI 0 (k ^ 2 / 2)) * X := by
  simp [pErf, mul_assoc]

/-- `p_{gauss,γ,2}(x) = e^{−γ²/2}(I_0 + 2I_1) − 4e^{−γ²/2} I_1 x²` with `I_j = I_j(γ²/2)`: the coefficient of
`x²` is `−4e^{−γ²/2} I_1(γ²/2) ≈ −γ²` for small `γ` (`I_1(β) ≈ β/2`), the Taylor coefficient of
`e^{−γ²x²}`. -/
theorem pGauss_two (γ : ℝ) :
    pGauss γ 2 = Polynomial.C (Real.exp (-(γ ^ 2 / 2)) *
        (besselI 0 (γ ^ 2 / 2) + 2 * besselI 1 (γ ^ 2 / 2))) -
      Polynomial.C (4 * Real.exp (-(γ ^ 2 / 2)) * besselI 1 (γ ^ 2 / 2)) * X ^ 2 := by
  simp only [pGauss, pExp, show (2 : ℕ) / 2 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton,
    Nat.cast_one, Chebyshev.T_one, X_comp, neg_comp, mul_comp, add_comp, C_comp, ofNat_comp, map_mul, map_add,
    map_ofNat]
  ring

theorem pGauss_two_coeff (γ : ℝ) :
    (pGauss γ 2).coeff 2 = -(4 * Real.exp (-(γ ^ 2 / 2)) * besselI 1 (γ ^ 2 / 2)) := by
  rw [pGauss_two, coeff_sub, coeff_C_mul_X_pow, coeff_C]
  simp

/-- At `γ = 0`, `p_{gauss,0,n} = 1` for every `n`: "of even degree `n`" cannot mean the exact degree, which is
`0` here (R7). -/
theorem pGauss_zero (n : ℕ) : pGauss 0 n = 1 := by
  simp [pGauss, pExp_zero]

/-! ### The printed `ε ∈ (0, O(1)]` -/

/-- Corollary 4 with the printed range `ε ∈ (0, O(1)]`: some `ε₀ > 0`, chosen with `C` before the parameters. -/
def Corollary4Printed : Prop :=
  ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ k ε : ℝ, 0 < k → 0 < ε → ε ≤ ε₀ →
    ∃ n : ℕ, Odd n ∧
      (n : ℝ) ≤ C * Real.sqrt ((k ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) ∧
      4 * k / (Real.sqrt Real.pi * n) * epsExp (k ^ 2 / 2) ((n - 1) / 2) ≤ ε ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(pErf k n).eval x - erf (k * x)| ≤ ε

/-- The reading R9 (`ε ∈ (0, 1/2]`) implies the printed form, with `ε₀ = 1/2`. -/
theorem corollary4_printed_of (h : Corollary4) : Corollary4Printed := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, 1 / 2, by norm_num, hC⟩

/-! ### Printed claims that are false -/

/-- **Lemma 13 as printed** (64): `e^{−β(x−1)}` in place of `e^{−β(x+1)}`. -/
def Lemma13Printed : Prop :=
  ∀ β ε : ℝ, 0 < β → 0 < ε → ε ≤ 1 / 2 →
    ∃ p : ℝ[X], p.natDegree ≤ APPROXEXP.chosenD β ε ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x - Real.exp (-β * (x - 1))| ≤ ε

/-- The `(N+1)`-th finite difference of a polynomial of degree at most `N` vanishes, at any start `x₀` and step
`h` (Mathlib's `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`, after the substitution `x₀ + h X`). -/
theorem sum_fwd_eq_zero (p : ℝ[X]) (N : ℕ) (hp : p.natDegree ≤ N) (x0 h : ℝ) :
    ∑ k ∈ Finset.range (N + 1 + 1),
      ((-1 : ℝ) ^ (N + 1 - k) * ((N + 1).choose k : ℝ)) * p.eval (x0 + k * h) = 0 := by
  set P := p.comp (Polynomial.C h * X + Polynomial.C x0) with hPdef
  have hlin : (Polynomial.C h * X + Polynomial.C x0).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ?_) ?_)
    · simp
    · simp
  have hP : P.natDegree < N + 1 := by
    calc P.natDegree ≤ p.natDegree * (Polynomial.C h * X + Polynomial.C x0).natDegree :=
          natDegree_comp_le
      _ ≤ N * 1 := Nat.mul_le_mul hp hlin
      _ < N + 1 := by omega
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) 0
  rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  have harg : (Polynomial.C h * X + Polynomial.C x0).eval ((0 : ℝ) + k • (1 : ℝ)) = x0 + k * h := by
    simp only [eval_add, eval_mul, eval_C, eval_X, zero_add, nsmul_eq_mul, mul_one]
    ring
  rw [hPdef, eval_comp, harg, zsmul_eq_mul]
  push_cast
  ring

/-- The same finite difference of `e^{−β(x−1)}` is `e^{−β(x₀−1)}(e^{−βh} − 1)^{N+1}`. -/
theorem sum_fwd_exp (β x0 h : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1 + 1),
      ((-1 : ℝ) ^ (N + 1 - k) * ((N + 1).choose k : ℝ)) * Real.exp (-β * ((x0 + k * h) - 1)) =
      Real.exp (-β * (x0 - 1)) * (Real.exp (-β * h) - 1) ^ (N + 1) := by
  rw [sub_eq_add_neg (Real.exp (-β * h)), add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : Real.exp (-β * ((x0 + k * h) - 1)) = Real.exp (-β * (x0 - 1)) * Real.exp (-β * h) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [this]
  ring

/-- `⌈max[20e², log 4]⌉ ≤ 148`. -/
theorem chosenT_twenty_le : APPROXEXP.chosenT 20 (1 / 2) ≤ 148 := by
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlog : Real.log (2 / (1 / 2)) ≤ 148 := by
    have h4 : Real.log (2 / (1 / 2)) ≤ 2 / (1 / 2) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith [show (2 : ℝ) / (1 / 2) = 4 by norm_num]
  unfold APPROXEXP.chosenT
  rw [Nat.ceil_le]
  push_cast
  refine max_le ?_ hlog
  rw [h2]
  nlinarith

/-- At `β = 20`, `ε = 1/2`, the printed degree is at most `25`. -/
theorem chosenD_twenty_le : APPROXEXP.chosenD 20 (1 / 2) ≤ 25 := by
  have ht : (APPROXEXP.chosenT 20 (1 / 2) : ℝ) ≤ 148 := by exact_mod_cast chosenT_twenty_le
  have h3 : (4 : ℝ) / (1 / 2) = 8 := by norm_num
  have hl : Real.log 8 < 2.08 := by
    have := Real.log_two_lt_d9
    rw [APPROXEXP.log_eight]
    linarith
  have hl0 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  unfold APPROXEXP.chosenD
  rw [Nat.ceil_le, h3]
  push_cast
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have hT0 : (0 : ℝ) ≤ APPROXEXP.chosenT 20 (1 / 2) := Nat.cast_nonneg _
  nlinarith

/-- **Lemma 13's printed (64) is false** (APPROXERF-1). At `β = 20`, `ε = 1/2`, the printed degree is at most
`25`. A polynomial `p` of degree at most `25` has a vanishing 26th finite difference on the nodes
`−1 + k/13`, `k = 0, …, 26`, in `[−1, 1]`; if `|p − e^{−20(x−1)}| ≤ 1/2` there, the same difference of
`e^{−20(x−1)}`, which is `e^{40}(e^{−20/13} − 1)^{26} ≥ e^{40}/2^{26}`, would be at most `2^{26}/2`; but
`e^{40} > 2.7^{40} > 2^{51}`. -/
theorem lemma13_printed_false : ¬ Lemma13Printed := by
  intro h
  obtain ⟨p, hdeg, hp⟩ := h 20 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hdeg' : p.natDegree ≤ 25 := hdeg.trans chosenD_twenty_le
  have hz := sum_fwd_eq_zero p 25 hdeg' (-1) (1 / 13)
  have he := sum_fwd_exp 20 (-1) (1 / 13) 25
  have hdiff : ∑ k ∈ Finset.range (25 + 1 + 1),
      ((-1 : ℝ) ^ (25 + 1 - k) * ((25 + 1).choose k : ℝ)) *
        (Real.exp (-20 * ((-1 + (k : ℝ) * (1 / 13)) - 1)) - p.eval (-1 + (k : ℝ) * (1 / 13))) =
      Real.exp (-20 * (-1 - 1)) * (Real.exp (-20 * (1 / 13)) - 1) ^ (25 + 1) := by
    rw [Finset.sum_congr rfl (fun k _ => mul_sub _ _ _), Finset.sum_sub_distrib, he, hz, sub_zero]
  have habs : |∑ k ∈ Finset.range (25 + 1 + 1),
      ((-1 : ℝ) ^ (25 + 1 - k) * ((25 + 1).choose k : ℝ)) *
        (Real.exp (-20 * ((-1 + (k : ℝ) * (1 / 13)) - 1)) - p.eval (-1 + (k : ℝ) * (1 / 13)))| ≤
      2 ^ 26 * (1 / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (25 + 1 + 1),
        |((-1 : ℝ) ^ (25 + 1 - k) * ((25 + 1).choose k : ℝ)) *
          (Real.exp (-20 * ((-1 + (k : ℝ) * (1 / 13)) - 1)) - p.eval (-1 + (k : ℝ) * (1 / 13)))| ≤
        ((25 + 1).choose k : ℝ) * (1 / 2) := by
      intro k hk
      have hk' : k ≤ 26 := by have := Finset.mem_range.1 hk; omega
      have hmem : (-1 + (k : ℝ) * (1 / 13)) ∈ Set.Icc (-1 : ℝ) 1 := by
        have : (k : ℝ) ≤ 26 := by exact_mod_cast hk'
        have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        constructor <;> linarith
      have h1 := hp _ hmem
      rw [abs_mul, abs_sub_comm]
      have hck : |(-1 : ℝ) ^ (25 + 1 - k) * ((25 + 1).choose k : ℝ)| = ((25 + 1).choose k : ℝ) := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      rw [hck]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast Nat.sum_range_choose 26
  rw [hdiff] at habs
  -- `e^{−20/13} ≤ e^{−1} < 1/2`, so `1 − e^{−20/13} ≥ 1/2`
  have hq : Real.exp (-20 * (1 / 13)) ≤ 1 / 2 := by
    have h1 : Real.exp (-20 * (1 / 13)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by norm_num)
    have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) he2
    linarith
  have hpow : (1 / 2 : ℝ) ^ 26 ≤ (Real.exp (-20 * (1 / 13)) - 1) ^ (25 + 1) := by
    rw [show (25 + 1 : ℕ) = 2 * 13 by norm_num, pow_mul, show (26 : ℕ) = 2 * 13 by norm_num, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 13
    nlinarith [Real.exp_pos (-20 * (1 / 13))]
  have h40 : Real.exp (-20 * (-1 - 1)) = Real.exp 1 ^ 40 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hbig : (2.7 : ℝ) ^ 40 ≤ Real.exp 1 ^ 40 :=
    pow_le_pow_left₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9).le 40
  have hnn : 0 ≤ Real.exp 1 ^ 40 := by positivity
  rw [h40, abs_of_nonneg (mul_nonneg hnn (by
    rw [show (25 + 1 : ℕ) = 2 * 13 by norm_num, pow_mul]; positivity))] at habs
  have : (2.7 : ℝ) ^ 40 * (1 / 2) ^ 26 ≤ 2 ^ 26 * (1 / 2) := by
    calc (2.7 : ℝ) ^ 40 * (1 / 2) ^ 26 ≤ Real.exp 1 ^ 40 * (Real.exp (-20 * (1 / 13)) - 1) ^ (25 + 1) :=
          mul_le_mul hbig hpow (by positivity) hnn
      _ ≤ 2 ^ 26 * (1 / 2) := habs
  norm_num at this

/-- **The integration identity of Corollary 4's proof, `∫₀ˣ T_j = ½(T_{j+1}(x)/(j+1) − T_{j−1}(x)/(j−1))`, is false
at odd `j`** (APPROXERF-5): at `j = 3`, `x = 0` the left side is `0` and the right side is
`½(T_4(0)/4 − T_2(0)/2) = ½(1/4 + 1/2) = 3/8`. (For odd `j` it is an antiderivative, off by a constant; the
proof uses it only at even `j = 2i ≥ 2`, where it holds.) -/
theorem integral_identity_odd_false :
    ¬ ∀ x : ℝ, ∫ t in (0 : ℝ)..x, (Chebyshev.T ℝ 3).eval t =
      1 / 2 * ((Chebyshev.T ℝ 4).eval x / 4 - (Chebyshev.T ℝ 2).eval x / 2) := by
  intro h
  have h0 := h 0
  have h4 : (Chebyshev.T ℝ 4).eval 0 = 1 := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num, Chebyshev.T_mul, eval_comp, Chebyshev.T_two]; norm_num
  have h2 : (Chebyshev.T ℝ 2).eval 0 = -1 := by
    rw [Chebyshev.T_two]; norm_num
  rw [intervalIntegral.integral_same, h4, h2] at h0
  norm_num at h0

/-! ### After the proof: instances of the main theorem (added 2026-11-03) -/

/-- Lemma 14 at `β = 1`, `ε = 1/2`, where the printed `n` is `6`: `ε_{exp,1,6} ≤ 1/2`. -/
example : epsExp 1 6 ≤ 1 / 2 := by
  have h := lemma14 1 (1 / 2) one_pos (by norm_num) le_rfl
  rwa [APPROXEXP.chosenD_one_half] at h

/-- Lemma 13 at `β = 1`, `ε = 1/2`: a polynomial of degree at most `6` within `1/2` of `e^{−(x+1)}`. -/
example : ∃ p : ℝ[X], p.natDegree ≤ 6 ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x - fExp 1 x| ≤ 1 / 2 := by
  have h := lemma13 1 (1 / 2) one_pos (by norm_num) le_rfl
  rwa [APPROXEXP.chosenD_one_half] at h

/-- Parity: `p_{gauss,γ,4}` is even, of degree at most `4`; `p_{erf,k,5}` is odd, of degree at most `5`. -/
example (γ : ℝ) : IsEvenPoly (pGauss γ 4) ∧ (pGauss γ 4).natDegree ≤ 4 := gaussShape γ 4 ⟨2, rfl⟩

example (k : ℝ) : IsOddPoly (pErf k 5) ∧ (pErf k 5).natDegree ≤ 5 := erfShape k 5 ⟨2, rfl⟩

/-- The error bounds are not vacuous: `ε_{exp,β,n} > 0` for `β > 0`, so no truncation is exact. -/
theorem epsExp_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) : 0 < epsExp β n := by
  unfold epsExp
  have : 0 < ∑' j : ℕ, |besselI (n + 1 + j) β| :=
    (summable_abs_tail β n).tsum_pos (fun _ => abs_nonneg _) 0
      (by rw [abs_of_pos (besselI_pos _ hβ)]; exact besselI_pos _ hβ)
  positivity

/-- **The last equality of (71) is off by a factor `2`** (APPROXERF-6): for `k > 0` and `n = 2N + 1`,
`(4k e^{−k²/2}/(√π n)) ∑_{j≥(n+1)/2} |I_j(k²/2)| = (2k/(√π n)) ε_{gauss,k,n−1}` (with
`ε_{gauss,k,n−1} = ε_{exp,k²/2,N}`, `GaussError`), which is not the printed `(4k/(√π n)) ε_{gauss,k,n−1}`. The
printed inequality `ε_{erf,k,n} ≤ (4k/(√π n)) ε_{gauss,k,n−1}` still holds (`Eq71`). -/
theorem eq71_last_equality (k : ℝ) (hk : 0 < k) (N : ℕ) :
    4 * k * Real.exp (-k ^ 2 / 2) / (Real.sqrt Real.pi * (2 * N + 1)) *
        ∑' i : ℕ, |besselI (N + 1 + i) (k ^ 2 / 2)| =
      2 * k / (Real.sqrt Real.pi * (2 * N + 1)) * epsExp (k ^ 2 / 2) N ∧
    4 * k * Real.exp (-k ^ 2 / 2) / (Real.sqrt Real.pi * (2 * N + 1)) *
        ∑' i : ℕ, |besselI (N + 1 + i) (k ^ 2 / 2)| ≠
      4 * k / (Real.sqrt Real.pi * (2 * N + 1)) * epsExp (k ^ 2 / 2) N := by
  have he : Real.exp (-(k ^ 2 / 2)) = Real.exp (-k ^ 2 / 2) := by congr 1; ring
  have hpos := epsExp_pos (β := k ^ 2 / 2) (by positivity) N
  have h1 : 4 * k * Real.exp (-k ^ 2 / 2) / (Real.sqrt Real.pi * (2 * N + 1)) *
        ∑' i : ℕ, |besselI (N + 1 + i) (k ^ 2 / 2)| =
      2 * k / (Real.sqrt Real.pi * (2 * N + 1)) * epsExp (k ^ 2 / 2) N := by
    rw [epsExp, he]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  intro h
  have hs : 0 < Real.sqrt Real.pi * (2 * N + 1) := by positivity
  have hlt : 2 * k / (Real.sqrt Real.pi * (2 * N + 1)) < 4 * k / (Real.sqrt Real.pi * (2 * N + 1)) :=
    (div_lt_div_iff_of_pos_right hs).2 (by linarith)
  have := mul_lt_mul_of_pos_right hlt hpos
  linarith

/-- Corollaries 4–5 at `k = 1`, `ε = 1/2`, and at both ends `δ = ±1`. -/
example : ∃ n : ℕ, Odd n ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(pErf 1 n).eval x - erf (1 * x)| ≤ 1 / 2 := by
  obtain ⟨C, hC⟩ := corollary4
  obtain ⟨n, hn, -, -, h⟩ := hC 1 (1 / 2) one_pos (by norm_num) le_rfl
  exact ⟨n, hn, h⟩

example (δ : ℝ) (hδ : δ = 1 ∨ δ = -1) : ∃ n : ℕ, Odd n ∧
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(pErfShift 1 δ n).eval x - erf (1 * (x - δ))| ≤ 1 / 2 := by
  obtain ⟨C, hC⟩ := corollary5
  have hδ' : δ ∈ Set.Icc (-1 : ℝ) 1 := by rcases hδ with rfl | rfl <;> norm_num
  obtain ⟨n, hn, -, -, -, h⟩ := hC 1 δ (1 / 2) one_pos hδ' (by norm_num) le_rfl
  exact ⟨n, hn, h⟩

end

end QCertBench.APPROXERF
