import QCertBench.PDEFDM.Coeff
import QCertBench.HYBRID.Basic

/-!
# PDEFDM: the circulant `L`, its eigenpairs and its norm

CLO20 (3.7), (3.10)–(3.13) and p. 8:
* `S` moves index `j` to `j + 1 (mod 2n)`: `(Sv)_i = v_{i−1}`, `(Sᴴv)_i = v_{i+1}`; `SᴴS = SSᴴ = I`, so `S` is
  unitary and `S^{−j} = (Sᴴ)^j` (`shift_zpow_neg`);
* on `v_l = (m ↦ ω^{lm})`, with `ζ = ω^l` and `ζ^{2n} = 1`: `Sv_l = ζ⁻¹v_l` and `Sᴴv_l = ζv_l`, so
  `Lv_l = (r₀ + ∑_j r_j(ζ^{−j} + ζ^j))v_l` (`eigenpairs`, (3.12)), and `ω^m + ω^{−m} = 2cos(πm/n)`
  gives (3.13);
* `L𝟙 = 0` (`v_0 = 𝟙`, `λ_0 = r₀ + 2∑r_j = 0`);
* `‖L‖ ≤ |r₀| + ∑_j |r_j|(‖S^j‖ + ‖S^{−j}‖) ≤ 4∑|r_j| ≤ 4π²/3` (R10: the triangle inequality, with
  CLO20's estimates (3.10)–(3.11)).
-/

namespace QCertBench.PDEFDM

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The successor `j ↦ j + 1 (mod 2n)` on the grid. -/
def succF (hn : 1 ≤ n) (j : Fin (2 * n)) : Fin (2 * n) :=
  ⟨((j : ℕ) + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩

/-- The predecessor `j ↦ j − 1 (mod 2n)` on the grid. -/
def predF (hn : 1 ≤ n) (j : Fin (2 * n)) : Fin (2 * n) :=
  ⟨((j : ℕ) + (2 * n - 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩

theorem succ_mod {N x : ℕ} (hx : x < N) : (x + 1) % N = if x + 1 < N then x + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show x + 1 = N by omega, Nat.mod_self]

theorem pred_mod {N x : ℕ} (hx : x < N) :
    (x + (N - 1)) % N = if x = 0 then N - 1 else x - 1 := by
  split_ifs with h
  · subst h; rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show x + (N - 1) = (x - 1) + N by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem shift_cond_iff (hn : 1 ≤ n) (i j : Fin (2 * n)) :
    (i : ℕ) = ((j : ℕ) + 1) % (2 * n) ↔ j = predF hn i := by
  rw [Fin.ext_iff]
  show (i : ℕ) = ((j : ℕ) + 1) % (2 * n) ↔ (j : ℕ) = ((i : ℕ) + (2 * n - 1)) % (2 * n)
  rw [succ_mod j.isLt, pred_mod i.isLt]
  have := i.isLt; have := j.isLt
  split_ifs <;> omega

theorem shiftH_cond_iff (hn : 1 ≤ n) (i j : Fin (2 * n)) :
    (j : ℕ) = ((i : ℕ) + 1) % (2 * n) ↔ j = succF hn i := by
  rw [Fin.ext_iff, succF]

theorem mulVec_shift (hn : 1 ≤ n) (v : Fin (2 * n) → ℂ) (i : Fin (2 * n)) :
    (shift n *ᵥ v) i = v (predF hn i) := by
  simp only [mulVec, dotProduct, shift, of_apply, ite_mul, one_mul, zero_mul]
  simp_rw [shift_cond_iff hn i]
  simp

theorem mulVec_shiftH (hn : 1 ≤ n) (v : Fin (2 * n) → ℂ) (i : Fin (2 * n)) :
    ((shift n)ᴴ *ᵥ v) i = v (succF hn i) := by
  simp only [mulVec, dotProduct, shift, conjTranspose_apply, of_apply]
  simp_rw [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  simp_rw [shiftH_cond_iff hn i]
  simp

theorem succF_predF (hn : 1 ≤ n) (i : Fin (2 * n)) : succF hn (predF hn i) = i := by
  ext
  simp only [succF, predF]
  rw [pred_mod i.isLt]
  have := i.isLt
  split_ifs with h
  · rw [show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem predF_succF (hn : 1 ≤ n) (i : Fin (2 * n)) : predF hn (succF hn i) = i := by
  ext
  simp only [succF, predF]
  rw [succ_mod i.isLt]
  have := i.isLt
  split_ifs with h
  · rw [show i.val + 1 + (2 * n - 1) = i.val + 2 * n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  · rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega

theorem shiftH_mul_shift (hn : 1 ≤ n) : (shift n)ᴴ * shift n = 1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, one_mulVec]
  funext i
  rw [mulVec_shiftH hn, mulVec_shift hn, predF_succF]

theorem shift_mul_shiftH (hn : 1 ≤ n) : shift n * (shift n)ᴴ = 1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, one_mulVec]
  funext i
  rw [mulVec_shift hn, mulVec_shiftH hn, succF_predF]

theorem shift_mem_unitaryGroup (hn : 1 ≤ n) : shift n ∈ unitaryGroup (Fin (2 * n)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact shift_mul_shiftH hn

theorem shift_zpow_natCast (j : ℕ) : shift n ^ (j : ℤ) = shift n ^ j :=
  zpow_natCast _ j

/-- `S^{−j} = (Sᴴ)^j`. -/
theorem shift_zpow_neg (hn : 1 ≤ n) (j : ℕ) : shift n ^ (-(j : ℤ)) = (shift n)ᴴ ^ j := by
  rw [Matrix.zpow_neg (isUnit_det_of_left_inverse (shiftH_mul_shift hn)), zpow_natCast]
  apply inv_eq_left_inv
  rw [← conjTranspose_pow, ← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff'.1 (pow_mem (shift_mem_unitaryGroup hn) j)

/-- `ω^{2n} = 1`. -/
theorem omega_pow_two_n (hn : 1 ≤ n) : omega n ^ (2 * n) = 1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [omega, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp

theorem omega_ne_zero : omega n ≠ 0 := Complex.exp_ne_zero _

theorem fourierVec_eq (l : ℕ) (m : Fin (2 * n)) : fourierVec n l m = (omega n ^ l) ^ (m : ℕ) := by
  rw [fourierVec, ← pow_mul]

theorem zeta_pow_two_n (hn : 1 ≤ n) (l : ℕ) : (omega n ^ l) ^ (2 * n) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, omega_pow_two_n hn, one_pow]

theorem fourierVec_succF (hn : 1 ≤ n) (l : ℕ) (i : Fin (2 * n)) :
    fourierVec n l (succF hn i) = omega n ^ l * fourierVec n l i := by
  rw [fourierVec_eq, fourierVec_eq, succF, Fin.val_mk,
    ← pow_eq_pow_mod _ (zeta_pow_two_n hn l), pow_succ, mul_comm]

theorem fourierVec_predF (hn : 1 ≤ n) (l : ℕ) (i : Fin (2 * n)) :
    fourierVec n l (predF hn i) = (omega n ^ l)⁻¹ * fourierVec n l i := by
  have h := fourierVec_succF hn l (predF hn i)
  rw [succF_predF] at h
  have hz : omega n ^ l ≠ 0 := pow_ne_zero _ omega_ne_zero
  rw [h, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

theorem shift_mulVec_fourier (hn : 1 ≤ n) (l : ℕ) :
    shift n *ᵥ fourierVec n l = (omega n ^ l)⁻¹ • fourierVec n l := by
  funext i
  rw [mulVec_shift hn, fourierVec_predF, Pi.smul_apply, smul_eq_mul]

theorem shiftH_mulVec_fourier (hn : 1 ≤ n) (l : ℕ) :
    (shift n)ᴴ *ᵥ fourierVec n l = omega n ^ l • fourierVec n l := by
  funext i
  rw [mulVec_shiftH hn, fourierVec_succF, Pi.smul_apply, smul_eq_mul]

theorem pow_mulVec_eigen {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) (c : ℂ)
    (h : A *ᵥ v = c • v) (j : ℕ) : A ^ j *ᵥ v = c ^ j • v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

/-- `Lv_l = (r₀ + ∑_j r_j(ω^{lj} + ω^{−lj})) v_l`. -/
theorem lap_mulVec_fourier (hn : 1 ≤ n) (k l : ℕ) :
    lap n k *ᵥ fourierVec n l = ((coeff0 k : ℂ) +
      ∑ j ∈ Icc 1 k, (coeff k j : ℂ) *
        (omega n ^ ((l * j : ℕ) : ℤ) + omega n ^ (-((l * j : ℕ) : ℤ)))) • fourierVec n l := by
  rw [lap, add_mulVec, smul_mulVec, one_mulVec, sum_mulVec, add_smul, sum_smul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mulVec, add_mulVec, shift_zpow_natCast, shift_zpow_neg hn,
    pow_mulVec_eigen _ _ _ (shift_mulVec_fourier hn l),
    pow_mulVec_eigen _ _ _ (shiftH_mulVec_fourier hn l), ← add_smul, smul_smul]
  congr 1
  rw [_root_.zpow_neg, zpow_natCast, pow_mul, inv_pow, add_comm]

/-- `ω^m + ω^{−m} = 2cos(πm/n)`. -/
theorem omega_add_inv (m : ℕ) :
    omega n ^ (m : ℤ) + omega n ^ (-(m : ℤ)) = 2 * Complex.cos (Real.pi * m / n) := by
  rw [Complex.two_cos, _root_.zpow_neg, zpow_natCast, omega, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1 <;> congr 1 <;> ring

/-- **CLO20 (3.12)–(3.13).** -/
theorem eigenpairs : Eigenpairs := by
  intro n k l hn
  have hval : (eigval n k l : ℂ) = (coeff0 k : ℂ) +
      ∑ j ∈ Icc 1 k, (coeff k j : ℂ) *
        (omega n ^ ((l * j : ℕ) : ℤ) + omega n ^ (-((l * j : ℕ) : ℤ))) := by
    rw [eigval, Complex.ofReal_add, Complex.ofReal_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [omega_add_inv (l * j)]
    push_cast
    ring_nf
  exact ⟨by rw [hval]; exact lap_mulVec_fourier hn k l, hval⟩

/-- **CLO20 p. 8**: `L𝟙 = 0`. -/
theorem zeroRowSums : ZeroRowSums := by
  intro n k hn
  have h1 : fourierVec n 0 = fun _ => 1 := by funext m; simp [fourierVec]
  have h0 : eigval n k 0 = 0 := by
    simp only [eigval, coeff0, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
    rw [← mul_sum]; ring
  have := (eigenpairs n k 0 hn).1
  rw [h1, h0] at this
  rw [this]
  simp

theorem norm_shift_pow_le (hn : 1 ≤ n) (j : ℕ) : ‖shift n ^ (j : ℤ)‖ ≤ 1 := by
  rw [shift_zpow_natCast]
  exact QCertBench.HYBRID.norm_le_one_of_mem_unitaryGroup (pow_mem (shift_mem_unitaryGroup hn) j)

theorem shiftH_mem_unitaryGroup (hn : 1 ≤ n) : (shift n)ᴴ ∈ unitaryGroup (Fin (2 * n)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact shiftH_mul_shift hn

theorem norm_shift_neg_pow_le (hn : 1 ≤ n) (j : ℕ) : ‖shift n ^ (-(j : ℤ))‖ ≤ 1 := by
  rw [shift_zpow_neg hn]
  exact QCertBench.HYBRID.norm_le_one_of_mem_unitaryGroup (pow_mem (shiftH_mem_unitaryGroup hn) j)

/-- **CLO20 (3.10)–(3.11)**: `‖L‖ ≤ 4π²/3`. -/
theorem normBound : NormBound := by
  intro n k hn
  have h1 : ‖(1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)‖ ≤ 1 :=
    QCertBench.HYBRID.norm_le_one_of_mem_unitaryGroup (one_mem _)
  calc ‖lap n k‖
      ≤ ‖(coeff0 k : ℂ) • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)‖ +
          ∑ j ∈ Icc 1 k, ‖(coeff k j : ℂ) • (shift n ^ (j : ℤ) + shift n ^ (-(j : ℤ)))‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ |coeff0 k| * 1 + ∑ j ∈ Icc 1 k, |coeff k j| * (1 + 1) := by
        gcongr with j hj
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
            (add_le_add (norm_shift_pow_le hn j) (norm_shift_neg_pow_le hn j))) (abs_nonneg _)
    _ ≤ 2 * ∑ j ∈ Icc 1 k, |coeff k j| + 2 * ∑ j ∈ Icc 1 k, |coeff k j| := by
        have h := abs_coeff0_le k
        have h2 : ∑ j ∈ Icc 1 k, |coeff k j| * (1 + 1) = 2 * ∑ j ∈ Icc 1 k, |coeff k j| := by
          rw [← sum_mul]; ring
        rw [h2, mul_one]
        linarith
    _ ≤ 4 * Real.pi ^ 2 / 3 := by
        have := sum_abs_coeff_le k
        nlinarith [Real.pi_pos]

end QCertBench.PDEFDM
