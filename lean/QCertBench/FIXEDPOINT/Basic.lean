import QCertBench.FIXEDPOINT.Statement
import QCertBench.QFT.Basic
import QCertBench.ADDERS.Basic

/-!
# FIXEDPOINT: the representation, truncation and precision

Proofs of `Representation` (Lin Lin Eqs. (1.85)–(1.87)), `Truncation` (Eq. (1.88)) and
`Precision` (the sentence after Eq. (1.88), read as `⌈log₂ ε⁻¹⌉`).
-/

namespace QCertBench.FIXEDPOINT

open QCertBench.CIRCUIT

variable {n : ℕ}

/-! ## Labels and integers -/

lemma toNat_lt (x : Qubits n) : toNat x < 2 ^ n := by
  rw [← QFT.labelEquiv_apply]
  exact (QFT.labelEquiv n x).isLt

lemma toNat_injective : Function.Injective (CIRCUIT.toNat (n := n)) := by
  intro x y h
  apply (QFT.labelEquiv n).injective
  apply Fin.ext
  rw [QFT.labelEquiv_apply, QFT.labelEquiv_apply, h]

lemma toNat_labelEquiv_symm (k : Fin (2 ^ n)) : toNat ((QFT.labelEquiv n).symm k) = k := by
  rw [← QFT.labelEquiv_apply, Equiv.apply_symm_apply]

/-- The bit on wire `i` is digit `n - 1 - i` of the integer `toNat x`. -/
lemma bit_eq (x : Qubits n) (i : Fin n) : (x i : ℕ) = toNat x / 2 ^ (n - 1 - (i : ℕ)) % 2 := by
  have h := finFunctionFinEquiv_symm_apply_val (m := 2) (n := n)
    (finFunctionFinEquiv (x ∘ Fin.rev)) i.rev
  rw [Equiv.symm_apply_apply] at h
  simp only [Function.comp_apply, Fin.rev_rev] at h
  rw [h, ADDERS.toNat_eq_regVal, ADDERS.regVal_eq, Fin.val_rev]
  congr 3
  omega

lemma fracVal_eq (x : Qubits n) : fracVal x = (toNat x : ℝ) / 2 ^ n := rfl

/-! ## Representation (Eqs. (1.85)–(1.87)) -/

lemma toNat_eq_sum_rev (x : Qubits n) : toNat x = ∑ i : Fin n, (x i.rev : ℕ) * 2 ^ (i : ℕ) := by
  unfold CIRCUIT.toNat
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

lemma fixVal_eq_sum (m : ℕ) (x : Qubits n) :
    fixVal m x = ∑ i : Fin n, ((x i.rev : ℕ) : ℝ) * (2 : ℝ) ^ ((i : ℤ) - m) := by
  unfold fixVal
  rw [toNat_eq_sum_rev, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  push_cast
  ring

lemma fracVal_eq_sum (x : Qubits n) :
    fracVal x = ∑ i : Fin n, ((x i : ℕ) : ℝ) / 2 ^ ((i : ℕ) + 1) := by
  rw [fracVal_eq]
  unfold CIRCUIT.toNat
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpow : (2 : ℝ) ^ n = 2 ^ (n - 1 - (i : ℕ)) * 2 ^ ((i : ℕ) + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  push_cast
  field_simp

lemma fracVal_eq_binFrac (x : Qubits n) : fracVal x = QFT.binFrac x n := by
  rw [fracVal_eq_sum]
  unfold QFT.binFrac
  rw [Finset.filter_true_of_mem (fun i _ => by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

lemma fracVal_nonneg (x : Qubits n) : 0 ≤ fracVal x := by
  rw [fracVal_eq]
  positivity

lemma fracVal_lt_one (x : Qubits n) : fracVal x < 1 := by
  rw [fracVal_eq, div_lt_one (by positivity)]
  exact_mod_cast toNat_lt x

lemma fracVal_injective : Function.Injective (fracVal (n := n)) := by
  intro x y h
  rw [fracVal_eq, fracVal_eq, div_left_inj' (by positivity)] at h
  exact toNat_injective (by exact_mod_cast h)

lemma exists_fracVal {j : ℕ} (hj : j < 2 ^ n) : ∃ x : Qubits n, fracVal x = (j : ℝ) / 2 ^ n :=
  ⟨(QFT.labelEquiv n).symm ⟨j, hj⟩, by rw [fracVal_eq, toNat_labelEquiv_symm]⟩

theorem representation : Representation :=
  ⟨fun _ x => toNat_eq_sum_rev x, fun _ m x _ => fixVal_eq_sum m x, fun _ x => fracVal_eq_sum x,
    fun _ x => fracVal_eq_binFrac x, fun _ x => ⟨fracVal_nonneg x, fracVal_lt_one x⟩,
    fun _ => fracVal_injective, fun _ _ hj => exists_fracVal hj⟩

/-! ## Truncation (Eq. (1.88)) -/

lemma floor_lt_two_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : ⌊(2 : ℝ) ^ n * a⌋₊ < 2 ^ n := by
  rw [Nat.floor_lt (by positivity)]
  push_cast
  exact mul_lt_of_lt_one_right (by positivity) ha1

lemma toNat_trunc {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : toNat (trunc n a) = ⌊(2 : ℝ) ^ n * a⌋₊ := by
  rw [trunc, toNat_labelEquiv_symm]
  exact Nat.mod_eq_of_lt (floor_lt_two_pow ha0 ha1)

lemma fracVal_trunc {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    fracVal (trunc n a) = (⌊(2 : ℝ) ^ n * a⌋₊ : ℝ) / 2 ^ n := by
  rw [fracVal_eq, toNat_trunc ha0 ha1]

lemma fracVal_trunc_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : fracVal (trunc n a) ≤ a := by
  rw [fracVal_trunc ha0 ha1, div_le_iff₀ (by positivity), mul_comm]
  exact Nat.floor_le (by positivity)

lemma lt_fracVal_trunc_add {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    a < fracVal (trunc n a) + 1 / 2 ^ n := by
  rw [fracVal_trunc ha0 ha1, ← add_div, lt_div_iff₀ (by positivity), mul_comm]
  exact Nat.lt_floor_add_one _

lemma eq_trunc {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (x : Qubits n) (h₁ : fracVal x ≤ a)
    (h₂ : a < fracVal x + 1 / 2 ^ n) : x = trunc n a := by
  apply toNat_injective
  rw [toNat_trunc ha0 ha1]
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  rw [fracVal_eq, div_le_iff₀ (by positivity)] at h₁
  rw [fracVal_eq, ← add_div, lt_div_iff₀ (by positivity)] at h₂
  constructor <;> linarith

lemma trunc_bit {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (i : Fin n) :
    ((trunc n a i : Fin 2) : ℕ) = ⌊(2 : ℝ) ^ ((i : ℕ) + 1) * a⌋₊ % 2 := by
  rw [bit_eq, toNat_trunc ha0 ha1]
  congr 1
  rw [← Nat.floor_div_natCast]
  congr 1
  have hpow : (2 : ℝ) ^ n = 2 ^ (n - 1 - (i : ℕ)) * 2 ^ ((i : ℕ) + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  push_cast
  field_simp

theorem truncation : Truncation := fun _ _ ha0 ha1 =>
  ⟨fun i => trunc_bit ha0 ha1 i, fracVal_trunc_le ha0 ha1, lt_fracVal_trunc_add ha0 ha1,
    fun x h₁ h₂ => eq_trunc ha0 ha1 x h₁ h₂⟩

/-! ## Precision -/

lemma trunc_error_lt {a ε : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hε : 1 / 2 ^ n ≤ ε) :
    a - fracVal (trunc n a) < ε := by
  have := lt_fracVal_trunc_add (n := n) ha0 ha1
  linarith

theorem precision : Precision := by
  intro ε hε n
  have hb : (1 : ℝ) < 2 := by norm_num
  have hinv : 0 < ε⁻¹ := inv_pos.2 hε
  constructor
  · intro H
    by_contra hlt
    rw [not_le, Int.lt_toNat, Int.lt_ceil] at hlt
    push_cast at hlt
    rw [Real.lt_logb_iff_rpow_lt hb hinv, Real.rpow_natCast] at hlt
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have hlt' : 2 ^ n * ε < 1 := by
      rw [lt_inv_comm₀ h2 hε] at hlt
      rw [← lt_div_iff₀' h2]
      simpa using hlt
    have hε1 : ε < 1 := by
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    have H' := H ε hε.le hε1
    have h0 : fracVal (trunc n ε) = 0 := by
      rw [fracVal_trunc hε.le hε1, Nat.floor_eq_zero.2 hlt']
      simp
    rw [h0] at H'
    linarith
  · intro hn a ha0 ha1
    apply trunc_error_lt ha0 ha1
    rw [Int.toNat_le, Int.ceil_le] at hn
    push_cast at hn
    rw [Real.logb_le_iff_le_rpow hb hinv, Real.rpow_natCast] at hn
    rw [one_div]
    exact (inv_le_comm₀ (by positivity : (0 : ℝ) < 2 ^ n) hε).2 hn

end QCertBench.FIXEDPOINT
