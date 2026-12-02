import QCertBench.ORDERFIND.Statement
import QCertBench.QFT.Basic

/-!
# ORDERFIND: sanity checks

* `bits` is the inverse of `toNat` below `2^ℓ` (`toNat_bits`); `symRes q v` is the residue of `v`
  modulo `q` in `(−q/2, q/2]` (`symRes_spec`).
* **The setting holds for every `n ≥ 2`** (`setting_exists`): `N` the `n`-bit label of `n`, `x = b = 1`,
  and `L = ⌈log₂ n²⌉`, the unique `L` with `n² ≤ 2^L < 2n²` (`exists_L`). So the claims with a
  threshold `N₀` are not vacuous above any `N₀`.
* **Shor's example of a nontrivial order**: `n = 21`, `x = 2`, `b = 11`, `L = 9` (`q = 512`), with
  order `6` (`example21`).
-/

namespace QCertBench.ORDERFIND

open QCertBench.CIRCUIT QCertBench.MODEXP

noncomputable section

theorem toNat_bits (ℓ v : ℕ) : toNat (bits ℓ v) = v % 2 ^ ℓ := by
  rw [← QFT.labelEquiv_apply, bits, Equiv.apply_symm_apply]

theorem symRes_spec (q : ℕ) (hq : 0 < q) (v : ℤ) :
    -(q : ℤ) < 2 * symRes q v ∧ 2 * symRes q v ≤ q ∧ symRes q v ≡ v [ZMOD q] := by
  have h0 := Int.emod_nonneg v (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos v (by exact_mod_cast hq : (0 : ℤ) < q)
  unfold symRes
  split_ifs with h
  · exact ⟨by omega, h, Int.emod_emod_of_dvd v dvd_rfl⟩
  · refine ⟨by omega, by omega, ?_⟩
    have : v % (q : ℤ) - q ≡ v % q [ZMOD q] := by
      rw [Int.ModEq, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ dvd_rfl]
    exact this.trans (Int.mod_modEq v q)

/-- For every `n ≥ 1` there is `L` with `n² ≤ 2^L < 2n²`. -/
theorem exists_L (n : ℕ) (hn : 1 ≤ n) : ∃ L : ℕ, n ^ 2 ≤ 2 ^ L ∧ 2 ^ L < 2 * n ^ 2 := by
  refine ⟨Nat.clog 2 (n ^ 2), Nat.le_pow_clog (by norm_num) _, ?_⟩
  have hpos : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  rcases Nat.eq_or_lt_of_le hpos with h | h
  · rw [← h, Nat.clog_one_right]; omega
  · have h2 : 2 ^ (Nat.clog 2 (n ^ 2) - 1) < n ^ 2 := by
      simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have hc : 0 < Nat.clog 2 (n ^ 2) := Nat.clog_pos (by norm_num) h
    calc 2 ^ Nat.clog 2 (n ^ 2) = 2 * 2 ^ (Nat.clog 2 (n ^ 2) - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ < 2 * n ^ 2 := by omega

/-- **The setting holds for every `n ≥ 2`.** -/
theorem setting_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ), toNat N = n ∧ InSetting ℓ L N x b := by
  obtain ⟨L, hL1, hL2⟩ := exists_L n (by omega)
  have hN : toNat (bits n n) = n := by
    rw [toNat_bits, Nat.mod_eq_of_lt (Nat.lt_two_pow_self)]
  refine ⟨n, L, bits n n, 1, 1, hN, ?_⟩
  rw [InSetting, hN]
  exact ⟨hn, by simp [Nat.ModEq], hL1, hL2⟩

/-- Shor's example (p. 19): factoring `33` with `x = 5` gives `r = 10`; here the smaller `n = 21`,
`x = 2` (inverse `11`), `q = 512`, with order `6`. -/
theorem example21 :
    InSetting 5 9 (bits 5 21) 2 11 ∧ toNat (bits 5 21) = 21 ∧ ord 21 2 = 6 := by
  have hN : toNat (bits 5 21) = 21 := by rw [toNat_bits]; norm_num
  refine ⟨?_, hN, ?_⟩
  · rw [InSetting, hN]
    refine ⟨by norm_num, by decide, by norm_num, by norm_num⟩
  · unfold ord
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide

end

end QCertBench.ORDERFIND
