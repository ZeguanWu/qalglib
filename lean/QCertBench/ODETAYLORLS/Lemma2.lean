import QCertBench.ODETAYLORLS.Scalar

/-!
# ODETAYLORLS: Lemma 2 (the explicit columns and their bounds)

Case 1, `l = a(k+1)+b` with `a < m`, `b ≤ k`: `X_block_a` (Eq. (37)), `X_next` (Eq. (38)), `X_taylor`
(Eq. (39)), `X_steps` (Eqs. (40)–(41)), `X_idle1` (Eq. (42)). Case 2, `l = m(k+1)+b`: `X_idle2`
(Eq. (54)). Then the bounds (43)–(49) and (55): `X_sq_le` (Eq. (28)) and `col_sq_le` (Eq. (27)).
-/

namespace QCertBench.ODETAYLORLS

open Matrix Finset
open scoped Nat

noncomputable section

variable (m k p : ℕ) (z : ℂ) (l : Fin (dim m k p))

lemma succ_mul_eq (a k : ℕ) : (a + 1) * (k + 1) = a * (k + 1) + (k + 1) := by ring

lemma mul_le_of_lt {a i k : ℕ} (h : a < i) : a * (k + 1) + (k + 1) ≤ i * (k + 1) := by
  rw [← succ_mul_eq]; exact Nat.mul_le_mul_right _ h

/-! ## Case 1: `l = a(k+1)+b < m(k+1)` -/

section Case1

variable {a b : ℕ} (hL : (l : ℕ) = a * (k + 1) + b) (ha : a < m) (hb : b ≤ k)
include hL ha hb

/-- `X` at `l` is `1`. -/
lemma X_at_l : X m k p z l l = 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have hl0 : (l : ℕ) = 0 := by simpa using hL
      rw [hl0, srow_zero, r, ite_eq_left hl0.symm]
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hL' : (l : ℕ) = (a' + 1) * (k + 1) := by simpa using hL
      rw [hL', srow_step m k p z l (by omega), ← hL', r_eq]
      rw [Finset.sum_eq_zero fun j hj => X_below m k p z l (by
        rw [Finset.mem_range] at hj; rw [hL', succ_mul_eq]; omega)]
      simp
  · rw [hL, srow_taylor m k p z l ha hb0 hb, ← hL, r_eq,
      X_below m k p z l (by rw [hL]; omega)]
    simp

/-- **Eq. (37)**: `x_{a,j} = b!λ^{j−b}/j!` for `b ≤ j ≤ k`. -/
lemma X_block_a : ∀ j, b ≤ j → j ≤ k →
    X m k p z l (a * (k + 1) + j) = (b ! : ℂ) * z ^ (j - b) / (j ! : ℂ) := by
  intro j hbj
  induction j, hbj using Nat.le_induction with
  | base =>
    intro _
    rw [← hL, X_at_l m k p z l hL ha hb, Nat.sub_self, pow_zero, mul_one,
      div_self (by exact_mod_cast (Nat.factorial_pos b).ne')]
  | succ j hbj ih =>
    intro hjk
    rw [srow_taylor m k p z l ha (by omega) hjk, r_ne m k p l (by rw [hL]; omega),
      show a * (k + 1) + (j + 1) - 1 = a * (k + 1) + j by omega, ih (by omega),
      show j + 1 - b = (j - b) + 1 by omega, pow_succ, Nat.factorial_succ]
    push_cast
    have : (j ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    field_simp
    ring

/-- **Eq. (38)**: `x_{a+1,0} = T_{b,k}(λ)`. -/
lemma X_next : X m k p z l ((a + 1) * (k + 1)) = taylorTb b k z := by
  rw [srow_step m k p z l ha, r_ne m k p l (by rw [hL, succ_mul_eq]; omega), zero_add,
    ← Finset.sum_range_add_sum_Ico _ (show b ≤ k + 1 by omega)]
  rw [Finset.sum_eq_zero fun j hj => X_below m k p z l (by
    rw [Finset.mem_range] at hj; rw [hL]; omega), zero_add, taylorTb, Icc_eq_Ico_succ]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  exact X_block_a m k p z l hL ha hb j hj.1 (by omega)

omit ha in
/-- **Eq. (39)**: `x_{i,j} = (λ^j/j!) x_{i,0}` for `a < i < m`. -/
lemma X_taylor {i : ℕ} (hai : a < i) (him : i < m) : ∀ j ≤ k,
    X m k p z l (i * (k + 1) + j) = z ^ j / (j ! : ℂ) * X m k p z l (i * (k + 1)) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hle := mul_le_of_lt (k := k) hai
    rw [srow_taylor m k p z l him (by omega) hj, r_ne m k p l (by rw [hL]; omega),
      show i * (k + 1) + (j + 1) - 1 = i * (k + 1) + j by omega, ih (by omega), pow_succ,
      Nat.factorial_succ]
    push_cast
    have : (j ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    field_simp
    ring

/-- **Eqs. (40)–(41)**: `x_{i+1,0} = T_k(λ) x_{i,0}`, so `x_{a+1+n,0} = T_k(λ)^n T_{b,k}(λ)`. -/
lemma X_steps : ∀ n, a + 1 + n ≤ m →
    X m k p z l ((a + 1 + n) * (k + 1)) = taylorT k z ^ n * taylorTb b k z := by
  intro n
  induction n with
  | zero => intro _; simpa using X_next m k p z l hL ha hb
  | succ n ih =>
    intro hn
    have hi : a < a + 1 + n := by omega
    have hle := mul_le_of_lt (k := k) hi
    rw [show a + 1 + (n + 1) = (a + 1 + n) + 1 by ring, srow_step m k p z l (by omega),
      r_ne m k p l (by rw [hL, succ_mul_eq]; omega), zero_add]
    rw [Finset.sum_congr rfl fun j hj => X_taylor m k p z l hL hb hi (by omega) j
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), ← Finset.sum_mul, ← taylorT_eq,
      ih (by omega), pow_succ]
    ring

/-- **Eq. (42)**: `x_{m,j} = x_{m,0}`. -/
lemma X_idle1 : ∀ j ≤ p, X m k p z l (m * (k + 1) + j) = X m k p z l (m * (k + 1)) := by
  have hLm : (l : ℕ) < m * (k + 1) := by
    have := mul_le_of_lt (k := k) ha; rw [hL]; omega
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [srow_idle m k p z l (by omega) hj, r_ne m k p l (by omega),
      show m * (k + 1) + (j + 1) - 1 = m * (k + 1) + j by omega, ih (by omega), zero_add]

end Case1

/-! ## Case 2: `l = m(k+1)+b` -/

/-- **Eq. (54)**: `x_{m,j} = 1` for `b ≤ j ≤ p`. -/
lemma X_idle2 {b : ℕ} (hm : 0 < m) (hL : (l : ℕ) = m * (k + 1) + b) :
    ∀ j, b ≤ j → j ≤ p → X m k p z l (m * (k + 1) + j) = 1 := by
  intro j hbj
  induction j, hbj using Nat.le_induction with
  | base =>
    intro hbp
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hL' : (l : ℕ) = (m' + 1) * (k + 1) := by simpa using hL
      rw [add_zero, srow_step _ k p z l (by omega), ← hL', r_eq]
      rw [Finset.sum_eq_zero fun j hj => X_below _ _ _ z l (by
        rw [Finset.mem_range] at hj; rw [hL', succ_mul_eq]; omega)]
      simp
    · rw [srow_idle m k p z l hb0 hbp, ← hL, r_eq, X_below m k p z l (by omega)]
      simp
  | succ j hbj ih =>
    intro hjp
    rw [srow_idle m k p z l (by omega) hjp, r_ne m k p l (by omega),
      show m * (k + 1) + (j + 1) - 1 = m * (k + 1) + j by omega, ih (by omega), zero_add]

/-! ## The bounds -/

lemma one_le_104e : (1 : ℝ) ≤ 1.04 * Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); nlinarith

lemma decomp (n k : ℕ) : ∃ i j, n = i * (k + 1) + j ∧ j ≤ k :=
  ⟨n / (k + 1), n % (k + 1), by
    have := Nat.div_add_mod n (k + 1); rw [mul_comm] at this; omega,
    Nat.lt_succ_iff.1 (Nat.mod_lt _ (Nat.succ_pos k))⟩

lemma lt_of_pos_lt {i j m k : ℕ} (h : i * (k + 1) + j < m * (k + 1)) : i < m := by
  by_contra hc
  have := Nat.mul_le_mul_right (k + 1) (not_lt.1 hc)
  omega

lemma le_of_pos_le {a b i j k : ℕ} (hj : j ≤ k) (h : a * (k + 1) + b ≤ i * (k + 1) + j) : a ≤ i := by
  by_contra hc
  have := mul_le_of_lt (k := k) (not_le.1 hc)
  omega

lemma block_a_sq_le (hz1 : ‖z‖ ≤ 1) {a b j : ℕ} (hL : (l : ℕ) = a * (k + 1) + b) (ha : a < m)
    (hb : b ≤ k) (hbj : b ≤ j) (hj : j ≤ k) :
    ‖X m k p z l (a * (k + 1) + j)‖ ^ 2 ≤ ((b ! : ℝ) / j !) ^ 2 := by
  rw [X_block_a m k p z l hL ha hb j hbj hj, norm_div, norm_mul, norm_pow,
    Complex.norm_natCast, Complex.norm_natCast]
  have hfj : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
  have : (b ! : ℝ) * ‖z‖ ^ (j - b) / j ! ≤ b ! / j ! := by
    rw [div_le_div_iff_of_pos_right hfj]
    calc (b ! : ℝ) * ‖z‖ ^ (j - b) ≤ b ! * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hz1
      _ = b ! := by ring
  gcongr

lemma taylor_coeff_le (hz1 : ‖z‖ ≤ 1) (j : ℕ) : ‖z ^ j / (j ! : ℂ)‖ ≤ 1 / (j ! : ℝ) := by
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz1) (by positivity)

section Bounds

variable {m k p z}
variable (hz1 : ‖z‖ ≤ 1) (hz : z.re ≤ 0) (hm : 0 < m) (hk : 5 ≤ k) (hfac : 2 * m ≤ (k + 1)!)
include hz1 hz hm hk hfac

/-- `|x_{i,0}|² ≤ 1.04e` for `a < i ≤ m` (Eq. (46)). -/
lemma X_step_sq_le {a b : ℕ} (hL : (l : ℕ) = a * (k + 1) + b) (ha : a < m) (hb : b ≤ k)
    {i : ℕ} (hai : a < i) (him : i ≤ m) :
    ‖X m k p z l (i * (k + 1))‖ ^ 2 ≤ 1.04 * Real.exp 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = a + 1 + n := ⟨i - a - 1, by omega⟩
  rw [X_steps m k p z l hL ha hb n him, norm_mul, norm_pow]
  have hT := (lemma10 k z (by omega) hz1 hz).2
  have hTb := lemma11 b k z hk hb hz1 hz
  have h2m : (1 : ℝ) / (k + 1)! ≤ 1 / (2 * m) := by
    have : (2 * m : ℝ) ≤ (k + 1)! := by exact_mod_cast hfac
    exact one_div_le_one_div_of_le (by positivity) this
  have hT' : ‖taylorT k z‖ ≤ 1 + 1 / (2 * m : ℝ) := hT.trans (by linarith)
  have hpow : ‖taylorT k z‖ ^ n ≤ (1 + 1 / (2 * m : ℝ)) ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) hT' n).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega))
  have hsq := one_add_half_inv_pow_sq_le m hm
  have h104 : ‖taylorTb b k z‖ ^ 2 ≤ 1.04 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hTb 2
    rwa [Real.sq_sqrt (by norm_num)] at this
  calc (‖taylorT k z‖ ^ n * ‖taylorTb b k z‖) ^ 2
      = (‖taylorT k z‖ ^ n) ^ 2 * ‖taylorTb b k z‖ ^ 2 := by ring
    _ ≤ ((1 + 1 / (2 * m : ℝ)) ^ m) ^ 2 * 1.04 := by gcongr
    _ ≤ Real.exp 1 * 1.04 := by gcongr
    _ = 1.04 * Real.exp 1 := by ring

/-- **Eq. (28)**: every entry of the column has `|x_n|² ≤ 1.04e`. -/
lemma X_sq_le (n : ℕ) : ‖X m k p z l n‖ ^ 2 ≤ 1.04 * Real.exp 1 := by
  have h1 := one_le_104e
  by_cases hnl : n < (l : ℕ)
  · rw [X_below m k p z l hnl]; simp; linarith
  by_cases hnd : dim m k p ≤ n
  · rw [X_ge_dim m k p z l hnd]; simp; linarith
  rw [not_lt] at hnl
  rw [not_le] at hnd
  by_cases hLm : (l : ℕ) < m * (k + 1)
  · -- Case 1.
    obtain ⟨a, b, hL, hb⟩ := decomp (l : ℕ) k
    have ha : a < m := lt_of_pos_lt (by rw [← hL]; exact hLm)
    by_cases hn1 : n < m * (k + 1)
    · obtain ⟨i, j, hn, hj⟩ := decomp n k
      have hi : i < m := lt_of_pos_lt (by rw [← hn]; exact hn1)
      have hai : a ≤ i := le_of_pos_le hj (by rw [← hL, ← hn]; exact hnl)
      rcases eq_or_lt_of_le hai with rfl | hai
      · -- the block `a`
        have hbj : b ≤ j := by omega
        rw [hn]
        have hb' := block_a_sq_le m k p z l hz1 hL ha hb hbj hj
        have hd : (b ! : ℝ) / j ! ≤ 1 := by
          rw [div_le_one (by exact_mod_cast Nat.factorial_pos j)]
          exact_mod_cast Nat.factorial_le hbj
        have : ((b ! : ℝ) / j !) ^ 2 ≤ 1 := by
          have h0 : (0 : ℝ) ≤ (b ! : ℝ) / j ! := by positivity
          nlinarith
        linarith
      · -- a block `a < i < m`
        rw [hn, X_taylor m k p z l hL hb hai hi j hj, norm_mul]
        have hc : ‖z ^ j / (j ! : ℂ)‖ ≤ 1 :=
          (taylor_coeff_le z hz1 j).trans (by
            rw [div_le_one (by exact_mod_cast Nat.factorial_pos j)]
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_pos j).ne')
        have hs := X_step_sq_le l hz1 hz hm hk hfac hL ha hb hai hi.le
        calc (‖z ^ j / (j ! : ℂ)‖ * ‖X m k p z l (i * (k + 1))‖) ^ 2
            ≤ (1 * ‖X m k p z l (i * (k + 1))‖) ^ 2 := by gcongr
          _ ≤ 1.04 * Real.exp 1 := by simpa using hs
    · -- the idle block
      rw [not_lt] at hn1
      obtain ⟨j, rfl⟩ : ∃ j, n = m * (k + 1) + j := ⟨n - m * (k + 1), by omega⟩
      have hj : j ≤ p := by unfold dim at hnd; omega
      rw [X_idle1 m k p z l hL ha hb j hj]
      exact X_step_sq_le l hz1 hz hm hk hfac hL ha hb ha le_rfl
  · -- Case 2.
    rw [not_lt] at hLm
    obtain ⟨b, hL⟩ : ∃ b, (l : ℕ) = m * (k + 1) + b := ⟨(l : ℕ) - m * (k + 1), by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = m * (k + 1) + j := ⟨n - m * (k + 1), by omega⟩
    have hj : j ≤ p := by unfold dim at hnd; omega
    rw [X_idle2 m k p z l hm hL j (by omega) hj]
    simpa using h1

/-- The block of step `i < m`: at most `1.04e I_0(2)` (Eqs. (49)–(51)). -/
lemma block_sq_le {i : ℕ} (hi : i < m) :
    ∑ j ∈ range (k + 1), ‖X m k p z l (i * (k + 1) + j)‖ ^ 2 ≤ 1.04 * Real.exp 1 * I0two := by
  have h1 := one_le_104e
  have hI2 := two_le_I0two
  have hle := mul_le_of_lt (k := k) hi
  by_cases hLm : (l : ℕ) < m * (k + 1)
  · obtain ⟨a, b, hL, hb⟩ := decomp (l : ℕ) k
    have ha : a < m := lt_of_pos_lt (by rw [← hL]; exact hLm)
    rcases lt_trichotomy i a with hia | rfl | hia
    · -- before `l`: zero
      have hle' := mul_le_of_lt (k := k) hia
      rw [Finset.sum_eq_zero fun j hj => by
        rw [X_below m k p z l (by rw [Finset.mem_range] at hj; omega)]
        simp]
      positivity
    · -- the block `a`
      calc ∑ j ∈ range (k + 1), ‖X m k p z l (i * (k + 1) + j)‖ ^ 2
          ≤ ∑ j ∈ range (k + 1), (if b ≤ j then ((b ! : ℝ) / j !) ^ 2 else 0) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_range] at hj
            split_ifs with hbj
            · exact block_a_sq_le m k p z l hz1 hL ha hb hbj (by omega)
            · rw [X_below m k p z l (by omega)]; simp
        _ = ∑ j ∈ Finset.Icc b k, ((b ! : ℝ) / j !) ^ 2 := by
            rw [← Finset.sum_filter, Icc_eq_Ico_succ]
            congr 1
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        _ ≤ I0two := sum_factorial_div_sq_le b k
        _ ≤ 1.04 * Real.exp 1 * I0two := by nlinarith
    · -- after the block `a`
      have hs := X_step_sq_le l hz1 hz hm hk hfac hL ha hb hia hi.le
      calc ∑ j ∈ range (k + 1), ‖X m k p z l (i * (k + 1) + j)‖ ^ 2
          ≤ ∑ j ∈ range (k + 1), (1 / (j ! : ℝ)) ^ 2 * (1.04 * Real.exp 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [X_taylor m k p z l hL hb hia hi j (by rw [Finset.mem_range] at hj; omega),
              norm_mul, mul_pow]
            gcongr
            exact taylor_coeff_le z hz1 j
        _ = (∑ j ∈ range (k + 1), (1 / (j ! : ℝ)) ^ 2) * (1.04 * Real.exp 1) := by
            rw [Finset.sum_mul]
        _ ≤ I0two * (1.04 * Real.exp 1) := by
            gcongr; exact sum_invFactSq_le_I0two _
        _ = 1.04 * Real.exp 1 * I0two := by ring
  · -- Case 2: the step blocks vanish.
    rw [not_lt] at hLm
    rw [Finset.sum_eq_zero fun j hj => by
      rw [X_below m k p z l (by rw [Finset.mem_range] at hj; omega)]
      simp]
    positivity

/-- **Eq. (27)**: `‖C(λ)⁻¹|l⟩‖² ≤ 1.04e I_0(2)(m+p)`. -/
lemma col_sq_le (hp : 0 < p) :
    ∑ n ∈ range (dim m k p), ‖X m k p z l n‖ ^ 2 ≤ 1.04 * Real.exp 1 * I0two * (m + p) := by
  have h1 := one_le_104e
  have hI2 := two_le_I0two
  rw [sum_positions]
  have hidle : ∑ j ∈ range (p + 1), ‖X m k p z l (m * (k + 1) + j)‖ ^ 2 ≤
      1.04 * Real.exp 1 * I0two * p := by
    calc ∑ j ∈ range (p + 1), ‖X m k p z l (m * (k + 1) + j)‖ ^ 2
        ≤ ∑ j ∈ range (p + 1), 1.04 * Real.exp 1 := Finset.sum_le_sum fun j _ =>
          X_sq_le l hz1 hz hm hk hfac _
      _ = (p + 1) * (1.04 * Real.exp 1) := by simp
      _ ≤ 1.04 * Real.exp 1 * I0two * p := by
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
          have : ((p : ℝ) + 1) ≤ I0two * p := by nlinarith
          nlinarith
  calc ∑ i ∈ range m, ∑ j ∈ range (k + 1), ‖X m k p z l (i * (k + 1) + j)‖ ^ 2 +
        ∑ j ∈ range (p + 1), ‖X m k p z l (m * (k + 1) + j)‖ ^ 2
      ≤ ∑ i ∈ range m, 1.04 * Real.exp 1 * I0two + 1.04 * Real.exp 1 * I0two * p := by
        gcongr with i hi
        exact block_sq_le l hz1 hz hm hk hfac (Finset.mem_range.1 hi)
    _ = 1.04 * Real.exp 1 * I0two * (m + p) := by simp; ring

end Bounds

/-- **Lemma 2** (BCOW17 p. 5). -/
theorem lemma2 : Lemma2 := by
  refine ⟨I0two_lt, fun z m k p hz1 hz hm hk hp hfac n l => ?_⟩
  have hX : ∀ n' : Fin (dim m k p), (cScalar m k p z)⁻¹ n' l = X m k p z l n' := by
    intro n'
    simp [cScalar_inv_apply, X, bv]
  constructor
  · apply Real.sqrt_le_sqrt
    have := col_sq_le l hz1 hz hm hk hfac hp
    rw [← Fin.sum_univ_eq_sum_range (fun n => ‖X m k p z l n‖ ^ 2)] at this
    simpa only [hX] using this
  · rw [hX]
    exact Real.le_sqrt_of_sq_le (X_sq_le l hz1 hz hm hk hfac n)

end

end QCertBench.ODETAYLORLS
