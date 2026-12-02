import QCertBench.APPROXERF.Gauss

/-!
# APPROXERF: Corollaries 4 and 5, the error function

The source integrates (69) term by term with `∫₀ˣ T_{2j} = ½(T_{2j+1}(x)/(2j+1) − T_{2j−1}(x)/(2j−1))`, `j ≥ 1`.
Here, the same identity in derivative form: `d/dx (T_{2j+1}/(2j+1) − T_{2j−1}/(2j−1)) = U_{2j} − U_{2j−2} = 2T_{2j}`
(Mathlib's `T_derivative_eq_U`, `two_mul_T_eq_U_sub_U`), so `p_{erf,k,2N+1}' = (2k/√π) p_{gauss,k,2N}` and, as
`p_{erf}(0) = 0`, `p_{erf,k,2N+1}(x) = (2k/√π) ∫₀ˣ p_{gauss,k,2N}` (the proof's
"`p_{erf,k,n+1}(x) = k ∫₀ˣ p_{gauss,k,n}`", with its missing `2/√π`, APPROXERF-4).

The bound (71), "the error of the remaining terms": the infinite sum of the remaining terms is reached as a
limit. For `L ≥ 0`, `p_{erf,k,2(N+L)+1} − p_{erf,k,2N+1}` is the finite sum of the terms `j = N+1, …, N+L` of
(70), each at most `|I_j|(1/(2j+1) + 1/(2j−1)) ≤ |I_j| · 2/n` on `[−1, 1]`; and
`|erf(kx) − p_{erf,k,2(N+L)+1}(x)| ≤ (2k/√π) ε_{gauss,k,2(N+L)} → 0` as `L → ∞` (Corollary 3 and (63)).
So `ε_{erf,k,n} ≤ (2k/(√π n)) ε_{gauss,k,n−1} ≤ (4k/(√π n)) ε_{gauss,k,n−1}` (APPROXERF-6).
-/

namespace QCertBench.APPROXERF

open Polynomial QCertBench.QSPCHAR Filter Topology
open scoped Nat

noncomputable section

/-! ### The terms of (70) -/

/-- The `j`-th term of (70), without the prefactor. -/
def erfTerm (k : ℝ) (j : ℕ) : ℝ[X] :=
  Polynomial.C (besselI j (k ^ 2 / 2) * (-1) ^ j) *
    (Polynomial.C (1 / (2 * (j : ℝ) + 1)) * Chebyshev.T ℝ (2 * (j : ℤ) + 1) -
      Polynomial.C (1 / (2 * (j : ℝ) - 1)) * Chebyshev.T ℝ (2 * (j : ℤ) - 1))

theorem pErf_eq (k : ℝ) (n : ℕ) :
    pErf k n = Polynomial.C (2 * k * Real.exp (-k ^ 2 / 2) / Real.sqrt Real.pi) *
      (Polynomial.C (besselI 0 (k ^ 2 / 2)) * X + ∑ j ∈ Finset.Icc 1 ((n - 1) / 2), erfTerm k j) := rfl

theorem two_j_sub_one_pos {j : ℕ} (hj : 1 ≤ j) : (0 : ℝ) < 2 * (j : ℝ) - 1 := by
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

/-! ### Parity and degree -/

theorem coeff_erfTerm {k : ℝ} {j m : ℕ} (hm : Even m) : (erfTerm k j).coeff m = 0 := by
  rcases hm with ⟨c, rfl⟩
  rw [erfTerm, coeff_C_mul, coeff_sub, coeff_C_mul, coeff_C_mul,
    coeff_T_int _ _ ⟨j + c, by push_cast; ring⟩, coeff_T_int _ _ ⟨j + c - 1, by push_cast; ring⟩]
  ring

theorem natDegree_erfTerm_le (k : ℝ) {j : ℕ} (hj : 1 ≤ j) : (erfTerm k j).natDegree ≤ 2 * j + 1 := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [Chebyshev.natDegree_T]
    omega
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [Chebyshev.natDegree_T]
    omega

/-- **`LC17a` Corollary 4:** for odd `n`, `p_{erf,k,n}` is odd, of degree at most `n`. -/
theorem erfShape : ErfShape := by
  intro k n hn
  rw [pErf_eq]
  refine ⟨fun m hm => ?_, ?_⟩
  · have hm1 : m ≠ 1 := by rintro rfl; exact Nat.not_even_one hm
    have hne : ¬ (1 = m) := Ne.symm hm1
    rw [coeff_C_mul, coeff_add, coeff_C_mul, coeff_X, finsetSum_coeff,
      Finset.sum_eq_zero fun j _ => coeff_erfTerm hm]
    simp only [hne, ↓reduceIte]
    ring
  · obtain ⟨N, rfl⟩ := hn
    refine (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
    · refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      have hj' := Finset.mem_Icc.1 hj
      refine (natDegree_erfTerm_le k hj'.1).trans ?_
      have : (2 * N + 1 - 1) / 2 = N := by omega
      omega

theorem eval_pErf_zero {k : ℝ} {n : ℕ} (hn : Odd n) : (pErf k n).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero]
  exact (erfShape k n hn).1 0 ⟨0, rfl⟩

/-! ### The derivative of (70) -/

theorem derivative_erfTerm (k : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    derivative (erfTerm k j) =
      Polynomial.C (besselI j (k ^ 2 / 2) * (-1) ^ j) * (2 * Chebyshev.T ℝ (2 * (j : ℤ))) := by
  rw [erfTerm, derivative_C_mul, derivative_sub, derivative_C_mul, derivative_C_mul,
    Chebyshev.T_derivative_eq_U, Chebyshev.T_derivative_eq_U]
  have hb : Polynomial.C (1 / (2 * (j : ℝ) + 1)) * (((2 * (j : ℤ) + 1 : ℤ)) : ℝ[X]) = 1 := by
    rw [← Polynomial.C_eq_intCast, ← map_mul]
    push_cast
    rw [one_div, inv_mul_cancel₀ (by positivity), map_one]
  have hc : Polynomial.C (1 / (2 * (j : ℝ) - 1)) * (((2 * (j : ℤ) - 1 : ℤ)) : ℝ[X]) = 1 := by
    rw [← Polynomial.C_eq_intCast, ← map_mul]
    push_cast
    rw [one_div, inv_mul_cancel₀ (two_j_sub_one_pos hj).ne', map_one]
  have hU : Chebyshev.U ℝ (2 * (j : ℤ) + 1 - 1) - Chebyshev.U ℝ (2 * (j : ℤ) - 1 - 1) =
      2 * Chebyshev.T ℝ (2 * (j : ℤ)) := by
    have h := Chebyshev.two_mul_T_eq_U_sub_U ℝ (2 * (j : ℤ) - 2)
    rw [show 2 * (j : ℤ) - 2 + 2 = 2 * (j : ℤ) by ring] at h
    rw [show 2 * (j : ℤ) + 1 - 1 = 2 * (j : ℤ) by ring, show 2 * (j : ℤ) - 1 - 1 = 2 * (j : ℤ) - 2 by ring,
      h]
  calc Polynomial.C (besselI j (k ^ 2 / 2) * (-1) ^ j) *
        (Polynomial.C (1 / (2 * (j : ℝ) + 1)) *
            (((2 * (j : ℤ) + 1 : ℤ) : ℝ[X]) * Chebyshev.U ℝ (2 * (j : ℤ) + 1 - 1)) -
          Polynomial.C (1 / (2 * (j : ℝ) - 1)) *
            (((2 * (j : ℤ) - 1 : ℤ) : ℝ[X]) * Chebyshev.U ℝ (2 * (j : ℤ) - 1 - 1)))
      = Polynomial.C (besselI j (k ^ 2 / 2) * (-1) ^ j) *
        ((Polynomial.C (1 / (2 * (j : ℝ) + 1)) * (((2 * (j : ℤ) + 1 : ℤ)) : ℝ[X])) *
            Chebyshev.U ℝ (2 * (j : ℤ) + 1 - 1) -
          (Polynomial.C (1 / (2 * (j : ℝ) - 1)) * (((2 * (j : ℤ) - 1 : ℤ)) : ℝ[X])) *
            Chebyshev.U ℝ (2 * (j : ℤ) - 1 - 1)) := by ring
    _ = _ := by rw [hb, hc, one_mul, one_mul, hU]

/-- `p_{erf,k,2N+1}' = (2k/√π) p_{gauss,k,2N}`. -/
theorem derivative_pErf (k : ℝ) (N : ℕ) :
    derivative (pErf k (2 * N + 1)) = Polynomial.C (2 * k / Real.sqrt Real.pi) * pGauss k (2 * N) := by
  rw [eq69 k (2 * N) ⟨N, by ring⟩, pErf_eq, show (2 * N + 1 - 1) / 2 = N by omega,
    show 2 * N / 2 = N by omega, derivative_C_mul, derivative_add, derivative_C_mul, derivative_X,
    derivative_sum, Finset.sum_congr rfl fun j hj => derivative_erfTerm k (Finset.mem_Icc.1 hj).1]
  have hs : ∑ j ∈ Finset.Icc 1 N, Polynomial.C (besselI j (k ^ 2 / 2) * (-1) ^ j) *
      (2 * Chebyshev.T ℝ (2 * (j : ℤ))) =
      2 * ∑ j ∈ Finset.Icc 1 N, Polynomial.C (besselI j (k ^ 2 / 2) * (-1) ^ j) *
        Chebyshev.T ℝ (2 * (j : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hc : Polynomial.C (2 * k * Real.exp (-k ^ 2 / 2) / Real.sqrt Real.pi) =
      Polynomial.C (2 * k / Real.sqrt Real.pi) * Polynomial.C (Real.exp (-k ^ 2 / 2)) := by
    rw [← map_mul]
    congr 1
    ring
  rw [hs, hc]
  ring

/-- `p_{erf,k,2N+1}(x) = ∫₀ˣ (2k/√π) p_{gauss,k,2N}(t) dt`. -/
theorem integral_pGauss (k : ℝ) (N : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, 2 * k / Real.sqrt Real.pi * (pGauss k (2 * N)).eval t =
      (pErf k (2 * N + 1)).eval x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := fun t => (pErf k (2 * N + 1)).eval t)
    (f' := fun t => (derivative (pErf k (2 * N + 1))).eval t)
    (fun t _ => Polynomial.hasDerivAt _ t) ((Polynomial.continuous _).intervalIntegrable 0 x)
  rw [eval_pErf_zero ⟨N, rfl⟩, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [derivative_pErf]

/-! ### `erf` -/

/-- `erf(kx) = (2k/√π) ∫₀ˣ e^{−(kt)²} dt`. -/
theorem erf_mul (k x : ℝ) (hk : k ≠ 0) :
    erf (k * x) = 2 * k / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-(k * t) ^ 2) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := x)
    (fun s : ℝ => Real.exp (-s ^ 2)) hk
  simp only [mul_zero, smul_eq_mul] at h
  rw [h, erf]
  field_simp

theorem continuous_pErf_gauss (k : ℝ) (N : ℕ) :
    Continuous fun t => 2 * k / Real.sqrt Real.pi * (pGauss k (2 * N)).eval t :=
  continuous_const.mul (Polynomial.continuous _)

/-- `erf(kx) − p_{erf,k,2N+1}(x) = (2k/√π) ∫₀ˣ (e^{−(kt)²} − p_{gauss,k,2N}(t)) dt`. -/
theorem erf_sub_pErf (k x : ℝ) (hk : k ≠ 0) (N : ℕ) :
    erf (k * x) - (pErf k (2 * N + 1)).eval x =
      2 * k / Real.sqrt Real.pi *
        ∫ t in (0 : ℝ)..x, (Real.exp (-(k * t) ^ 2) - (pGauss k (2 * N)).eval t) := by
  rw [erf_mul k x hk, ← integral_pGauss k N x, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t => Real.exp (-(k * t) ^ 2)).intervalIntegrable 0 x)
    ((Polynomial.continuous _).intervalIntegrable 0 x), intervalIntegral.integral_const_mul, mul_sub]

/-- `|erf(kx) − p_{erf,k,2N+1}(x)| ≤ (2k/√π) ε_{exp,k²/2,N}` on `[−1, 1]`. -/
theorem abs_erf_sub_pErf_le {k x : ℝ} (hk : 0 < k) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (N : ℕ) :
    |erf (k * x) - (pErf k (2 * N + 1)).eval x| ≤
      2 * k / Real.sqrt Real.pi * epsExp (k ^ 2 / 2) N := by
  rw [erf_sub_pErf k x hk.ne' N, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) x,
      ‖Real.exp (-(k * t) ^ 2) - (pGauss k (2 * N)).eval t‖ ≤ epsExp (k ^ 2 / 2) N := by
    intro t ht
    have ht1 : t ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases Set.mem_uIoc.1 ht with h | h
      · exact ⟨by linarith [h.1], h.2.trans hx.2⟩
      · exact ⟨by linarith [h.1, hx.1], by linarith [h.2]⟩
    have h := (gaussError k (2 * N) hk.le ⟨N, by ring⟩).2 ⟨t, ht1, rfl⟩
    rw [show 2 * N / 2 = N by omega] at h
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact h
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  have hx1 : |x - 0| ≤ 1 := by rw [sub_zero, abs_le]; exact ⟨hx.1, hx.2⟩
  have he : 0 ≤ epsExp (k ^ 2 / 2) N := by
    unfold epsExp
    have : 0 ≤ ∑' j : ℕ, |besselI (N + 1 + j) (k ^ 2 / 2)| := tsum_nonneg fun j => abs_nonneg _
    positivity
  calc epsExp (k ^ 2 / 2) N * |x - 0| ≤ epsExp (k ^ 2 / 2) N * 1 := mul_le_mul_of_nonneg_left hx1 he
    _ = _ := mul_one _

/-! ### The remaining terms -/

theorem sum_Icc_add (f : ℕ → ℝ[X]) (N L : ℕ) :
    ∑ j ∈ Finset.Icc 1 (N + L), f j = ∑ j ∈ Finset.Icc 1 N, f j + ∑ i ∈ Finset.range L, f (N + 1 + i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show N + (L + 1) = N + L + 1 by ring, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_range_succ, show N + 1 + L = N + L + 1 by ring, add_assoc]

theorem abs_eval_erfTerm_le (k : ℝ) {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(erfTerm k j).eval x| ≤ |besselI j (k ^ 2 / 2)| * (1 / (2 * (j : ℝ) + 1) + 1 / (2 * (j : ℝ) - 1)) := by
  have hx' : |x| ≤ 1 := abs_le.2 ⟨hx.1, hx.2⟩
  have h1 := Chebyshev.abs_eval_T_real_le_one (2 * (j : ℤ) + 1) hx'
  have h2 := Chebyshev.abs_eval_T_real_le_one (2 * (j : ℤ) - 1) hx'
  have hp1 : (0 : ℝ) < 1 / (2 * (j : ℝ) + 1) := by positivity
  have hp2 : (0 : ℝ) < 1 / (2 * (j : ℝ) - 1) := one_div_pos.2 (two_j_sub_one_pos hj)
  simp only [erfTerm, eval_mul, eval_C, eval_sub]
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul, abs_mul, abs_of_pos hp1, abs_of_pos hp2]
  exact add_le_add (mul_le_of_le_one_right hp1.le h1) (mul_le_of_le_one_right hp2.le h2)

/-- The terms `j = N+1, …, N+L` of (70): at most `(2k/(√π n)) ε_{exp,k²/2,N}` on `[−1, 1]`, `n = 2N+1`. -/
theorem abs_pErf_sub_le {k x : ℝ} (hk : 0 < k) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (N L : ℕ) :
    |(pErf k (2 * (N + L) + 1)).eval x - (pErf k (2 * N + 1)).eval x| ≤
      2 * k / (Real.sqrt Real.pi * ((2 * N + 1 : ℕ) : ℝ)) * epsExp (k ^ 2 / 2) N := by
  set c := 2 * k * Real.exp (-k ^ 2 / 2) / Real.sqrt Real.pi with hcdef
  have hc : 0 < c := by positivity
  have hn : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  rw [pErf_eq, pErf_eq, show (2 * (N + L) + 1 - 1) / 2 = N + L by omega,
    show (2 * N + 1 - 1) / 2 = N by omega, sum_Icc_add, eval_mul, eval_mul, eval_add, eval_add,
    eval_add, eval_C, ← mul_sub, eval_finsetSum]
  simp only [add_sub_add_left_eq_sub, add_sub_cancel_left]
  rw [abs_mul, abs_of_pos hc, eval_finsetSum]
  -- each term is at most `|I_j| · 2/n`
  have hterm : ∀ i ∈ Finset.range L, |(erfTerm k (N + 1 + i)).eval x| ≤
      |besselI (N + 1 + i) (k ^ 2 / 2)| * (2 / ((2 * N + 1 : ℕ) : ℝ)) := by
    intro i _
    refine (abs_eval_erfTerm_le k (by omega) hx).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    push_cast
    have h1 : 1 / (2 * ((N + 1 + i : ℕ) : ℝ) + 1) ≤ 1 / (2 * (N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have h2 : 1 / (2 * ((N + 1 + i : ℕ) : ℝ) - 1) ≤ 1 / (2 * (N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    push_cast at h1 h2
    have : (2 : ℝ) / (2 * N + 1) = 1 / (2 * N + 1) + 1 / (2 * N + 1) := by ring
    rw [this]
    exact add_le_add h1 h2
  have hsum : |∑ i ∈ Finset.range L, (erfTerm k (N + 1 + i)).eval x| ≤
      (2 / ((2 * N + 1 : ℕ) : ℝ)) * ∑' i : ℕ, |besselI (N + 1 + i) (k ^ 2 / 2)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (summable_abs_tail _ N).sum_le_tsum _ fun i _ => abs_nonneg _
  calc c * |∑ i ∈ Finset.range L, (erfTerm k (N + 1 + i)).eval x|
      ≤ c * ((2 / ((2 * N + 1 : ℕ) : ℝ)) * ∑' i : ℕ, |besselI (N + 1 + i) (k ^ 2 / 2)|) :=
        mul_le_mul_of_nonneg_left hsum hc.le
    _ = 2 * k / (Real.sqrt Real.pi * ((2 * N + 1 : ℕ) : ℝ)) * epsExp (k ^ 2 / 2) N := by
        rw [hcdef, epsExp, show Real.exp (-(k ^ 2 / 2)) = Real.exp (-k ^ 2 / 2) by congr 1; ring]
        field_simp

theorem tendsto_epsExp (β : ℝ) (N : ℕ) : Tendsto (fun L => epsExp β (N + L)) atTop (𝓝 0) := by
  have h := tendsto_sum_nat_add fun j => |besselI (N + 1 + j) β|
  have h2 := h.const_mul (2 * Real.exp (-β))
  rw [mul_zero] at h2
  refine h2.congr fun L => ?_
  rw [epsExp]
  congr 1
  refine tsum_congr fun j => ?_
  rw [show N + 1 + (j + L) = N + L + 1 + j by ring]

/-- **`LC17a` (71):** `ε_{erf,k,n} ≤ (4k/(√π n)) ε_{gauss,k,n−1}` (in fact `≤ (2k/(√π n)) ε_{gauss,k,n−1}`). -/
theorem eq71 : Eq71 := by
  intro k n hk hn x hx
  obtain ⟨N, rfl⟩ := hn
  rw [show (2 * N + 1 - 1) / 2 = N by omega]
  set A := 2 * k / (Real.sqrt Real.pi * ((2 * N + 1 : ℕ) : ℝ)) * epsExp (k ^ 2 / 2) N with hA
  have hbound : ∀ L : ℕ, |(pErf k (2 * N + 1)).eval x - erf (k * x)| ≤
      2 * k / Real.sqrt Real.pi * epsExp (k ^ 2 / 2) (N + L) + A := by
    intro L
    have h1 := abs_erf_sub_pErf_le hk hx (N + L)
    have h2 := abs_pErf_sub_le hk hx N L
    calc |(pErf k (2 * N + 1)).eval x - erf (k * x)|
        = |(erf (k * x) - (pErf k (2 * (N + L) + 1)).eval x) +
            ((pErf k (2 * (N + L) + 1)).eval x - (pErf k (2 * N + 1)).eval x)| := by
          rw [abs_sub_comm]; ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hlim : Tendsto (fun L : ℕ => 2 * k / Real.sqrt Real.pi * epsExp (k ^ 2 / 2) (N + L) + A)
      atTop (𝓝 (2 * k / Real.sqrt Real.pi * 0 + A)) :=
    ((tendsto_epsExp _ N).const_mul _).add_const A
  rw [mul_zero, zero_add] at hlim
  have hle := ge_of_tendsto' hlim hbound
  refine hle.trans ?_
  have he : 0 ≤ epsExp (k ^ 2 / 2) N := by
    unfold epsExp
    have : 0 ≤ ∑' j : ℕ, |besselI (N + 1 + j) (k ^ 2 / 2)| := tsum_nonneg fun j => abs_nonneg _
    positivity
  rw [hA]
  refine mul_le_mul_of_nonneg_right ?_ he
  push_cast
  have : (0 : ℝ) < Real.sqrt Real.pi * (2 * N + 1) := by positivity
  rw [div_le_div_iff_of_pos_right this]
  linarith

/-! ### Corollary 4 -/

/-- The printed `n` of Lemma 14 is at least `2k` at `β = k²/2`: `n = Ω(k log^{1/2}(1/ε))`, the last line of
the proof of Corollary 4. -/
theorem two_k_le_chosenD {k ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    2 * k ≤ (APPROXEXP.chosenD (k ^ 2 / 2) ε : ℝ) := by
  have hT : (k ^ 2 / 2) * Real.exp 2 ≤ (APPROXEXP.chosenT (k ^ 2 / 2) ε : ℝ) :=
    APPROXEXP.le_chosenT_left
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hl : 1 ≤ Real.log (4 / ε) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
    have : (8 : ℝ) ≤ 4 / ε := by rw [le_div_iff₀ h0]; linarith
    linarith
  have hT0 : 0 ≤ (APPROXEXP.chosenT (k ^ 2 / 2) ε : ℝ) := Nat.cast_nonneg _
  have hs : 2 * k ≤ Real.sqrt (2 * (APPROXEXP.chosenT (k ^ 2 / 2) ε : ℝ) * Real.log (4 / ε)) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  exact hs.trans (Nat.le_ceil _)

/-- **`LC17a` Corollary 4**, with `C = 42`: `n = 2⌈√(2⌈max[k²e²/2, log(2/ε)]⌉ log(4/ε))⌉ + 1` (Lemma 14 at
`β = k²/2`); then `n ≥ 4k`, so `4k/(√π n) ≤ 1`. -/
theorem corollary4 : Corollary4 := by
  refine ⟨42, fun k ε hk h0 h1 => ?_⟩
  have hβ : 0 < k ^ 2 / 2 := by positivity
  set N := APPROXEXP.chosenD (k ^ 2 / 2) ε with hN
  have hL : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ h0]; linarith)
  have hL0 : 0 < Real.log (1 / ε) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set S := Real.sqrt ((k ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) with hS
  have hS1 : Real.log (1 / ε) ≤ S := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg k]
  have hd := APPROXEXP.chosenD_le_max hβ h0 h1
  have hs : Real.sqrt (max (k ^ 2 / 2) (Real.log (1 / ε)) * Real.log (1 / ε)) ≤ S :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (max_le (by nlinarith [sq_nonneg k]) (by nlinarith [sq_nonneg k])) hL0.le)
  have heps : epsExp (k ^ 2 / 2) N ≤ ε := lemma14 _ ε hβ h0 h1
  have he : 0 ≤ epsExp (k ^ 2 / 2) N := by
    unfold epsExp
    have : 0 ≤ ∑' j : ℕ, |besselI (N + 1 + j) (k ^ 2 / 2)| := tsum_nonneg fun j => abs_nonneg _
    positivity
  have hfac : 4 * k / (Real.sqrt Real.pi * ((2 * N + 1 : ℕ) : ℝ)) ≤ 1 := by
    have h2k := two_k_le_chosenD (k := k) h0 h1
    have hpi : 1 ≤ Real.sqrt Real.pi := by
      rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
    have hpos : (0 : ℝ) < Real.sqrt Real.pi * ((2 * N + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_one hpos]
    push_cast
    nlinarith
  have hfinal : 4 * k / (Real.sqrt Real.pi * ((2 * N + 1 : ℕ) : ℝ)) *
      epsExp (k ^ 2 / 2) ((2 * N + 1 - 1) / 2) ≤ ε := by
    rw [show (2 * N + 1 - 1) / 2 = N by omega]
    calc _ ≤ 1 * epsExp (k ^ 2 / 2) N := mul_le_mul_of_nonneg_right hfac he
      _ ≤ ε := by rw [one_mul]; exact heps
  refine ⟨2 * N + 1, ⟨N, rfl⟩, ?_, hfinal, fun x hx => (eq71 k _ hk ⟨N, rfl⟩ x hx).trans hfinal⟩
  push_cast
  linarith

/-! ### Corollary 5 -/

/-- **`LC17a` (72), the first inequality:** the change of variables `y = (x − δ)/2`. -/
theorem eq72 : Eq72 := by
  intro k δ n B _ hδ _ hB x hx
  have hy : (1 / 2 : ℝ) * (x - δ) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hx.1, hδ.2], by linarith [hx.2, hδ.1]⟩
  have h := hB _ hy
  simp only [pErfShift, eval_comp, eval_mul, eval_C, eval_sub, eval_X]
  rw [show k * (x - δ) = 2 * k * ((1 / 2) * (x - δ)) by ring]
  exact h

/-- **`LC17a` Corollary 5**, with `C = 84`: Corollary 4 at `2k`. -/
theorem corollary5 : Corollary5 := by
  obtain ⟨C, hC⟩ := corollary4
  refine ⟨2 * |C|, fun k δ ε hk hδ h0 h1 => ?_⟩
  obtain ⟨n, hn, hdeg, -, herr⟩ := hC (2 * k) ε (by positivity) h0 h1
  have hL0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  refine ⟨n, hn, ?_, ?_, herr, eq72 k δ n ε hk hδ hn herr⟩
  · have h4 : Real.sqrt (((2 * k) ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) ≤
        2 * Real.sqrt ((k ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k])
    have hs0 : 0 ≤ Real.sqrt (((2 * k) ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) := Real.sqrt_nonneg _
    calc (n : ℝ) ≤ C * Real.sqrt (((2 * k) ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) := hdeg
      _ ≤ |C| * Real.sqrt (((2 * k) ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hs0
      _ ≤ |C| * (2 * Real.sqrt ((k ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε))) :=
          mul_le_mul_of_nonneg_left h4 (abs_nonneg C)
      _ = 2 * |C| * Real.sqrt ((k ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) := by ring
  · refine natDegree_comp_le.trans ?_
    have h1 : (Polynomial.C (1 / 2 : ℝ) * (X - Polynomial.C δ)).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp)))
    have h2 := (erfShape (2 * k) n hn).2
    calc _ ≤ n * 1 := Nat.mul_le_mul h2 h1
      _ = n := mul_one n

end

end QCertBench.APPROXERF
