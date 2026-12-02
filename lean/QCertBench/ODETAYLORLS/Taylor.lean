import QCertBench.ODETAYLORLS.Statement
import QCertBench.MPFSIM.Taylor

/-!
# ODETAYLORLS: truncated Taylor series of `exp` (Appendix A, Lemmas 10–12) and numeric bounds

* `norm_exp_sub_taylor_le`: for `Re(z) ≤ 0`, `|exp(z) − Σ_{j≤n} z^j/j!| ≤ |z|^{n+1}/(n+1)!`. BCOW17 uses
  the integral form of the remainder with `|exp(e^{iφ}t)| ≤ 1` (Eqs. (129)–(131)); here item MPFSIM's
  Taylor theorem with the constant `1/(N+1)!` (`norm_taylorRem_le_of_nonneg`) is applied to
  `s ↦ exp(s u)`, `u = z/|z|`, on `[0, |z|]`, whose derivatives have norm `|exp(s u)| ≤ 1` there.
* `lemma10`, `lemma11`, `lemma12`. For Lemma 11 with `1 ≤ b ≤ k − 2`,
  `z^b T_{b,k}(z) = b! (R_{b−1}(z) − R_k(z))` with `R_n(z) = exp(z) − T_n(z)` (Eq. (137) without the
  integrals).
* Numeric facts: `I_0(2) < 2.28` (`I0two_lt`), partial sums of `Σ (1/j!)²`, `Σ_{j=b}^k (b!/j!)² ≤ I_0(2)`
  (`sum_factorial_div_sq_le`; Eq. (51) bounds this sum by `4/3` for `b ≥ 1`, and `I_0(2)` gives Lemma 2's constant
  for every `b`), `(1 + 1/2m)^m ≤ √e`.
-/

namespace QCertBench.ODETAYLORLS

open Finset
open scoped Nat ContDiff

noncomputable section

/-! ## The sharp remainder for `Re(z) ≤ 0` -/

lemma hasDerivAt_expLine (u : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * u)) (u * Complex.exp ((s : ℂ) * u)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const u
  have := h1.cexp
  simpa [mul_comm] using this

lemma iteratedDeriv_expLine (u : ℂ) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ => Complex.exp ((s : ℂ) * u)) =
      fun s : ℝ => u ^ n * Complex.exp ((s : ℂ) * u) := by
  induction n with
  | zero => funext s; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    rw [((hasDerivAt_expLine u s).const_mul (u ^ n)).deriv, pow_succ]
    ring

lemma contDiff_expLine (u : ℂ) : ContDiff ℝ ∞ (fun s : ℝ => Complex.exp ((s : ℂ) * u)) :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- **The sharp remainder of `exp` for `Re(z) ≤ 0`**: `|exp(z) − Σ_{j≤n} z^j/j!| ≤ |z|^{n+1}/(n+1)!`. -/
theorem norm_exp_sub_taylor_le (n : ℕ) (z : ℂ) (hz : z.re ≤ 0) :
    ‖Complex.exp z - ∑ j ∈ range (n + 1), z ^ j / (j ! : ℂ)‖ ≤ ‖z‖ ^ (n + 1) / (n + 1)! := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [Finset.sum_range_succ', zero_pow]
  set x := ‖z‖ with hxdef
  have hx : 0 < x := norm_pos_iff.2 hz0
  set u : ℂ := z / (x : ℂ) with hudef
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hzu : z = (x : ℂ) * u := by rw [hudef]; field_simp
  have hu1 : ‖u‖ = 1 := by
    rw [hudef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, div_self hx.ne']
  have hure : u.re ≤ 0 := by
    rw [hudef, Complex.div_ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg hz hx.le
  have key := MPFSIM.norm_taylorRem_le_of_nonneg (contDiff_expLine u) n hx.le (M := 1)
    (fun y hy => by
      rw [iteratedDeriv_expLine, norm_mul, norm_pow, hu1, one_pow, one_mul, Complex.norm_exp]
      have : ((y : ℂ) * u).re = y * u.re := by simp
      rw [this, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hy.1 hure)
  have hT : taylorWithinEval (fun s : ℝ => Complex.exp ((s : ℂ) * u)) n Set.univ 0 x =
      ∑ j ∈ range (n + 1), z ^ j / (j ! : ℂ) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDerivWithin_univ, iteratedDeriv_expLine, hzu]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero, Complex.real_smul]
    push_cast
    rw [mul_pow]
    field_simp
  rw [hT, one_mul] at key
  simpa [hzu.symm] using key

/-! ## Lemmas 10–12 -/

lemma taylorT_eq (k : ℕ) (z : ℂ) : taylorT k z = ∑ j ∈ range (k + 1), z ^ j / (j ! : ℂ) := rfl

lemma norm_exp_le_one {z : ℂ} (hz : z.re ≤ 0) : ‖Complex.exp z‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  exact hz

lemma one_div_factorial_succ_le (k : ℕ) {z : ℂ} (hz1 : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z‖ ^ n / ((k + 1)! : ℝ) ≤ 1 / (k + 1)! := by
  have h0 : (0 : ℝ) < (k + 1)! := by exact_mod_cast Nat.factorial_pos _
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz1) h0.le

/-- **Lemma 10** (BCOW17 p. 17). -/
theorem lemma10 : Lemma10 := by
  intro k z _ hz1 hz
  have h := norm_exp_sub_taylor_le k z hz
  have h1 : ‖taylorT k z - Complex.exp z‖ ≤ 1 / (k + 1)! := by
    rw [taylorT_eq, norm_sub_rev]
    exact h.trans (one_div_factorial_succ_le k hz1 _)
  refine ⟨h1, ?_⟩
  calc ‖taylorT k z‖ = ‖Complex.exp z + (taylorT k z - Complex.exp z)‖ := by ring_nf
    _ ≤ ‖Complex.exp z‖ + ‖taylorT k z - Complex.exp z‖ := norm_add_le _ _
    _ ≤ 1 + 1 / (k + 1)! := add_le_add (norm_exp_le_one hz) h1

lemma one_add_le_sqrt104 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 120) : 1 + x ≤ √(1.04 : ℝ) := by
  rw [show (1 + x) = √((1 + x) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
  apply Real.sqrt_le_sqrt
  nlinarith

/-- `b! · 120 ≤ (k+1)!` for `b ≤ k − 2` and `k ≥ 5`. -/
lemma factorial_mul_120_le {b k : ℕ} (hk : 5 ≤ k) (hb : b + 2 ≤ k) : b ! * 120 ≤ (k + 1)! := by
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 2 := ⟨k - 2, by omega⟩
  have h1 : b ! ≤ c ! := Nat.factorial_le (by omega)
  have h2 : (c + 2 + 1)! = (c + 3) * (c + 2) * (c + 1) * c ! := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
  rw [h2]
  have h3 : 120 ≤ (c + 3) * (c + 2) * (c + 1) :=
    le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (show 6 ≤ c + 3 by omega)
      (show 5 ≤ c + 2 by omega)) (show 4 ≤ c + 1 by omega))
  calc b ! * 120 ≤ c ! * ((c + 3) * (c + 2) * (c + 1)) := Nat.mul_le_mul h1 h3
    _ = (c + 3) * (c + 2) * (c + 1) * c ! := by ring

lemma Icc_eq_Ico_succ (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

/-- `z^b T_{b,k}(z) = b! (Σ_{j≤k} z^j/j! − Σ_{j<b} z^j/j!)`. -/
lemma pow_mul_taylorTb {b k : ℕ} (hb : b ≤ k) (z : ℂ) :
    z ^ b * taylorTb b k z =
      (b ! : ℂ) * (∑ j ∈ range (k + 1), z ^ j / (j ! : ℂ) - ∑ j ∈ range b, z ^ j / (j ! : ℂ)) := by
  rw [← Finset.sum_Ico_eq_sub _ (show b ≤ k + 1 by omega), taylorTb, Finset.mul_sum,
    Finset.mul_sum, Icc_eq_Ico_succ]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  rw [show z ^ j = z ^ b * z ^ (j - b) by rw [← pow_add]; congr 1; omega]
  ring

lemma taylorTb_self (k : ℕ) (z : ℂ) : taylorTb k k z = 1 := by
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  simp [taylorTb, hk]

lemma taylorTb_pred (b : ℕ) (z : ℂ) : taylorTb b (b + 1) z = 1 + z / ((b + 1 : ℕ) : ℂ) := by
  have hI : Finset.Icc b (b + 1) = {b, b + 1} := by ext j; simp; omega
  have hb : (b ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos b).ne'
  have hb1 : ((b + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  rw [taylorTb, hI, Finset.sum_insert (by simp), Finset.sum_singleton, Nat.sub_self,
    show b + 1 - b = 1 by omega, Nat.factorial_succ]
  push_cast
  field_simp

lemma taylorTb_zero_left (k : ℕ) (z : ℂ) : taylorTb 0 k z = taylorT k z := by
  rw [taylorTb, taylorT, Icc_eq_Ico_succ, ← Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

lemma taylorTb_at_zero {b k : ℕ} (hb : b ≤ k) : taylorTb b k 0 = 1 := by
  rw [taylorTb, Finset.sum_eq_single b]
  · have : (b ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos b).ne'
    simp [this]
  · intro j hj hjb
    rw [Finset.mem_Icc] at hj
    rw [zero_pow (by omega)]
    simp
  · intro h; exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hb⟩) h

/-- **Lemma 11** (BCOW17 p. 18). -/
theorem lemma11 : Lemma11 := by
  intro b k z hk hb hz1 hz
  have h104 : (1 : ℝ) ≤ √(1.04 : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  rcases Nat.lt_or_ge (b + 1) k with hlt | hge
  · rcases Nat.eq_zero_or_pos b with rfl | hb0
    · -- `b = 0`: `T_{0,k} = T_k`, `|T_k| ≤ 1 + 1/(k+1)!`.
      rw [taylorTb_zero_left]
      have h := (lemma10 k z (by omega) hz1 hz).2
      refine h.trans (one_add_le_sqrt104 (by positivity) ?_)
      have : (120 : ℝ) ≤ (k + 1)! := by
        have := Nat.factorial_le (show 5 ≤ k + 1 by omega)
        exact_mod_cast le_trans (by decide : 120 ≤ (5 : ℕ)!) this
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · -- `1 ≤ b ≤ k − 2`.
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [taylorTb_at_zero hb, norm_one]; exact h104
      have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hfacb : (0 : ℝ) < b ! := by exact_mod_cast Nat.factorial_pos b
      have hfack : (0 : ℝ) < (k + 1)! := by exact_mod_cast Nat.factorial_pos _
      have hrb := norm_exp_sub_taylor_le (b - 1) z hz
      rw [show b - 1 + 1 = b by omega] at hrb
      have hrk := norm_exp_sub_taylor_le k z hz
      have hid := pow_mul_taylorTb hb z
      have hsplit : (∑ j ∈ range (k + 1), z ^ j / (j ! : ℂ) - ∑ j ∈ range b, z ^ j / (j ! : ℂ)) =
          (Complex.exp z - ∑ j ∈ range b, z ^ j / (j ! : ℂ)) -
            (Complex.exp z - ∑ j ∈ range (k + 1), z ^ j / (j ! : ℂ)) := by ring
      rw [hsplit] at hid
      have hnorm' : ‖z ^ b * taylorTb b k z‖ ≤
          (b ! : ℝ) * (‖z‖ ^ b / b ! + ‖z‖ ^ (k + 1) / (k + 1)!) := by
        rw [hid, norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hrb hrk))
          hfacb.le
      have hnorm : ‖z‖ ^ b * ‖taylorTb b k z‖ ≤
          (b ! : ℝ) * (‖z‖ ^ b / b ! + ‖z‖ ^ (k + 1) / (k + 1)!) := by
        rw [norm_mul, norm_pow] at hnorm'
        exact hnorm'
      have hpow : ‖z‖ ^ (k + 1) ≤ ‖z‖ ^ b := pow_le_pow_of_le_one (norm_nonneg _) hz1 (by omega)
      have h120 : (b ! : ℝ) * 120 ≤ (k + 1)! := by exact_mod_cast factorial_mul_120_le hk (by omega)
      have hzb : 0 < ‖z‖ ^ b := pow_pos hzpos b
      have hT : ‖taylorTb b k z‖ ≤ 1 + 1 / 120 := by
        have e1 : (b ! : ℝ) * (‖z‖ ^ b / b ! + ‖z‖ ^ (k + 1) / (k + 1)!) =
            ‖z‖ ^ b + (b ! : ℝ) * ‖z‖ ^ (k + 1) / (k + 1)! := by
          field_simp
        rw [e1] at hnorm
        have e2 : (b ! : ℝ) * ‖z‖ ^ (k + 1) / (k + 1)! ≤ ‖z‖ ^ b / 120 := by
          rw [div_le_div_iff₀ hfack (by norm_num)]
          calc (b ! : ℝ) * ‖z‖ ^ (k + 1) * 120 ≤ (b ! : ℝ) * ‖z‖ ^ b * 120 := by gcongr
            _ = ‖z‖ ^ b * ((b ! : ℝ) * 120) := by ring
            _ ≤ ‖z‖ ^ b * (k + 1)! := by gcongr
        have : ‖z‖ ^ b * ‖taylorTb b k z‖ ≤ ‖z‖ ^ b * (1 + 1 / 120) := by linarith
        exact le_of_mul_le_mul_left this hzb
      exact hT.trans (one_add_le_sqrt104 (by norm_num) le_rfl)
  · rcases Nat.lt_or_ge b k with hbk | hbk
    · -- `b = k − 1`: `T_{k−1,k}(z) = 1 + z/k`.
      obtain rfl : k = b + 1 := by omega
      rw [taylorTb_pred]
      have hk5 : (5 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      set K : ℝ := ((b + 1 : ℕ) : ℝ)
      have hK : 0 < K := by linarith
      have hzz : z.re * z.re + z.im * z.im ≤ 1 := by
        have h := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply] at h
        nlinarith [norm_nonneg z]
      rw [show (((b + 1 : ℕ) : ℂ)) = (K : ℂ) by simp [K]]
      apply Real.le_sqrt_of_sq_le
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (1 + z / (K : ℂ)).re = 1 + z.re / K := by simp [Complex.div_ofReal_re]
      have him : (1 + z / (K : ℂ)).im = z.im / K := by simp [Complex.div_ofReal_im]
      rw [hre, him]
      have h1 : z.re / K ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz hK.le
      have h2 : (z.re / K) * (z.re / K) + (z.im / K) * (z.im / K) ≤ 1 / 25 := by
        rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_le_div_iff₀ (by positivity)
          (by norm_num)]
        nlinarith
      nlinarith
    · -- `b = k`.
      obtain rfl : b = k := le_antisymm hb hbk
      rw [taylorTb_self, norm_one]
      exact h104

lemma taylorS_mul (k : ℕ) (z : ℂ) : taylorS k z * z = taylorT k z - 1 := by
  rw [taylorS, Finset.sum_mul, taylorT, Finset.sum_range_succ', Icc_eq_Ico_succ,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.factorial_zero, pow_zero, Nat.cast_one, div_one, add_sub_cancel_right,
    show k + 1 - 1 = k by omega]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 1 + j - 1 = j by omega, show 1 + j = j + 1 by omega, pow_succ]
  ring

/-- **Lemma 12, as its proof supports it** (BCOW17 p. 19, with `Re(z) ≤ 0`). -/
theorem lemma12 : Lemma12 := by
  intro k z hk hz0 hz1 hz
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hid : taylorS k z - (Complex.exp z - 1) * z⁻¹ = (taylorT k z - Complex.exp z) * z⁻¹ := by
    have h := taylorS_mul k z
    field_simp
    rw [h]
    ring
  rw [hid, norm_mul, norm_inv, taylorT_eq, norm_sub_rev]
  have h := norm_exp_sub_taylor_le k z hz
  have hfac : (0 : ℝ) < (k + 1)! := by exact_mod_cast Nat.factorial_pos _
  calc ‖Complex.exp z - ∑ j ∈ range (k + 1), z ^ j / (j ! : ℂ)‖ * ‖z‖⁻¹
      ≤ ‖z‖ ^ (k + 1) / (k + 1)! * ‖z‖⁻¹ := by gcongr
    _ = ‖z‖ ^ k / (k + 1)! := by rw [pow_succ]; field_simp
    _ ≤ 1 / (k + 1)! := one_div_factorial_succ_le k hz1 k

/-! ## Numeric bounds -/

lemma summable_invFactSq : Summable (fun j : ℕ => (1 / (j ! : ℝ)) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    (Real.summable_pow_div_factorial 1)
  have h1 : 1 / (j ! : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Nat.factorial_pos j)]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_pos j).ne'
  rw [one_pow, sq]
  exact mul_le_of_le_one_left (by positivity) h1

lemma sum_invFactSq_le_I0two (s : Finset ℕ) : ∑ j ∈ s, (1 / (j ! : ℝ)) ^ 2 ≤ I0two :=
  summable_invFactSq.sum_le_tsum s (fun _ _ => by positivity)

lemma two_le_I0two : 2 ≤ I0two := by
  have := sum_invFactSq_le_I0two (range 2)
  simp [Finset.sum_range_succ] at this
  linarith

lemma factorial_add_five_ge (j : ℕ) : (120 : ℝ) * 6 ^ j ≤ ((j + 5)! : ℝ) := by
  induction j with
  | zero => norm_num [Nat.factorial]
  | succ j ih =>
    rw [show j + 1 + 5 = (j + 5) + 1 by ring, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    nlinarith [show (0 : ℝ) ≤ 120 * 6 ^ j by positivity]

/-- **`I_0(2) < 2.28`** (Lemma 2: `I_0(2) = Σ_{j≥0}(1/j!)² < 2.28`). -/
theorem I0two_lt : I0two < 2.28 := by
  have hsplit := summable_invFactSq.sum_add_tsum_nat_add 5
  rw [I0two, ← hsplit]
  have htail : ∑' j : ℕ, (1 / ((j + 5)! : ℝ)) ^ 2 ≤ ∑' j : ℕ, (1 / 14400 : ℝ) * (1 / 36) ^ j := by
    refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff 5).2 summable_invFactSq)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    have h := factorial_add_five_ge j
    have hp : (0 : ℝ) < 120 * 6 ^ j := by positivity
    have : 1 / ((j + 5)! : ℝ) ≤ 1 / (120 * 6 ^ j) := one_div_le_one_div_of_le hp h
    calc (1 / ((j + 5)! : ℝ)) ^ 2 ≤ (1 / (120 * 6 ^ j)) ^ 2 := by gcongr
      _ = (1 / 14400 : ℝ) * (1 / 36) ^ j := by
        have h36 : (36 : ℝ) ^ j = (6 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [one_div_pow, one_div_pow, h36]
        field_simp
        ring
  have hgeo : ∑' j : ℕ, (1 / 14400 : ℝ) * (1 / 36) ^ j = (1 / 14400) * (36 / 35) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hgeo] at htail
  have hfirst : ∑ j ∈ range 5, (1 / (j ! : ℝ)) ^ 2 = 1 + 1 + 1 / 4 + 1 / 36 + 1 / 576 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hfirst]
  linarith

/-- `((1 + 1/(2m))^m)² ≤ e`. -/
lemma one_add_half_inv_pow_sq_le (m : ℕ) (hm : 0 < m) : ((1 + 1 / (2 * m : ℝ)) ^ m) ^ 2 ≤ Real.exp 1 := by
  have hx : (0 : ℝ) ≤ 1 / (2 * m) := by positivity
  have h1 : 1 + 1 / (2 * m : ℝ) ≤ Real.exp (1 / (2 * m)) := by
    have := Real.add_one_le_exp (1 / (2 * m : ℝ)); linarith
  have h2 : (1 + 1 / (2 * m : ℝ)) ^ m ≤ Real.exp (1 / (2 * m)) ^ m :=
    pow_le_pow_left₀ (by positivity) h1 m
  rw [← Real.exp_nat_mul] at h2
  have h3 : (m : ℝ) * (1 / (2 * m)) = 1 / 2 := by field_simp
  rw [h3] at h2
  calc ((1 + 1 / (2 * m : ℝ)) ^ m) ^ 2 ≤ Real.exp (1 / 2) ^ 2 := by gcongr
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num

/-- `b!/j! ≤ 1/(j−b)!` for `b ≤ j`. -/
lemma factorial_div_le {b j : ℕ} (hbj : b ≤ j) :
    (b ! : ℝ) / (j ! : ℝ) ≤ 1 / ((j - b)! : ℝ) := by
  have hd : b ! * (j - b)! ≤ j ! :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial hbj)
  have hj : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos _
  have hjb : (0 : ℝ) < (j - b)! := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_div_iff₀ hj hjb, one_mul]
  exact_mod_cast hd

/-- `Σ_{j=b}^k (b!/j!)² ≤ I_0(2)` (Eqs. (50)–(51)). -/
lemma sum_factorial_div_sq_le (b k : ℕ) :
    ∑ j ∈ Finset.Icc b k, ((b ! : ℝ) / (j ! : ℝ)) ^ 2 ≤ I0two := by
  calc ∑ j ∈ Finset.Icc b k, ((b ! : ℝ) / (j ! : ℝ)) ^ 2
      ≤ ∑ j ∈ Finset.Icc b k, (1 / ((j - b)! : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        exact pow_le_pow_left₀ (by positivity) (factorial_div_le hj.1) 2
    _ = ∑ s ∈ range (k + 1 - b), (1 / (s ! : ℝ)) ^ 2 := by
        rw [Icc_eq_Ico_succ, Finset.sum_Ico_eq_sum_range]
        simp
    _ ≤ I0two := sum_invFactSq_le_I0two _

end

end QCertBench.ODETAYLORLS
