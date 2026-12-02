import QCertBench.LKSPREP.Lookup

/-!
# LKSPREP: Table 2's qubit column and the minimum `O(√(bN))`

`qubit_count`: `⌈log₂ ⌈N/2^k⌉⌉ + k = ⌈log₂ N⌉` for `k ≤ ⌈log₂ N⌉`. `sqrt_cost`: with
`λ = 2^⌊log₂⌊N/b⌋ / 2⌋` (so `λ² ≤ N/b < 4λ²`), Fig. 1d's T count is at most `44 √(bN)`; for `N < b`,
`λ = 1`.
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT

lemma numQ_le_pow_iff (N k m : ℕ) : numQ N k ≤ 2 ^ m ↔ N ≤ 2 ^ (m + k) := by
  have hd : 0 < 2 ^ k := by positivity
  rw [numQ, pow_add, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd]
  have e : (2 ^ m).succ * 2 ^ k = 2 ^ m * 2 ^ k + 2 ^ k := Nat.succ_mul _ _
  rw [e]
  omega

/-- **`QubitCount`** (Table 2's qubit column). -/
theorem qubit_count : QubitCount := by
  intro N k hk
  have h : ∀ m, Nat.clog 2 (numQ N k) ≤ m ↔ Nat.clog 2 N - k ≤ m := by
    intro m
    rw [Nat.clog_le_iff_le_pow one_lt_two, numQ_le_pow_iff, ← Nat.clog_le_iff_le_pow one_lt_two]
    omega
  have h1 := (h _).1 le_rfl
  have h2 := (h (Nat.clog 2 N - k)).2 le_rfl
  omega

lemma numQ_sub_one_mul_le (N k : ℕ) : (numQ N k - 1) * 2 ^ k ≤ N := by
  have h1 : numQ N k * 2 ^ k ≤ N + 2 ^ k - 1 := Nat.div_mul_le_self _ _
  rw [Nat.sub_mul, one_mul]
  have hd : 0 < 2 ^ k := by positivity
  generalize numQ N k * 2 ^ k = Y at h1 ⊢
  generalize 2 ^ k = d at h1 hd ⊢
  omega

/-- **`SqrtCost` with `λ = 2^k ≤ N`**, the source's range `λ ∈ [1, N]` (Table 2's caption: `O(√(bN))`
at `λ = O(√(N/b))`), with `C = 44`. Added after Astra's note N2 (2026-11-07): the frozen `SqrtCost` caps
`k` by `⌈log₂ N⌉`, which allows `2^k > N`; the witness of the proof is in the source's range. -/
theorem sqrt_cost_in_range : ∃ C : ℝ, ∀ N b : ℕ, 1 ≤ N → 1 ≤ b → ∃ k : ℕ, 2 ^ k ≤ N ∧
    k ≤ Nat.clog 2 N ∧
    ((8 * (numQ N k - 1) + 28 * b * (2 ^ k - 1) : ℕ) : ℝ) ≤ C * Real.sqrt ((b : ℝ) * N) := by
  refine ⟨44, fun N b hN hb => ?_⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hs0 : 0 ≤ Real.sqrt ((b : ℝ) * N) := Real.sqrt_nonneg _
  by_cases hNb : N < b
  · refine ⟨0, by simpa using hN, Nat.zero_le _, ?_⟩
    have hq : numQ N 0 = N := by simp [numQ]
    rw [hq, pow_zero, Nat.sub_self, mul_zero, add_zero]
    have h1 : (N : ℝ) ≤ Real.sqrt (b * N) := by
      rw [Real.le_sqrt hNr.le (by positivity)]
      have : (N : ℝ) ≤ b := by exact_mod_cast hNb.le
      nlinarith
    have h2 : ((8 * (N - 1) : ℕ) : ℝ) ≤ 8 * N := by
      push_cast [Nat.cast_sub hN]
      linarith
    linarith
  · replace hNb := not_lt.1 hNb
    have hq : 1 ≤ N / b := (Nat.le_div_iff_mul_le hb).2 (by simpa using hNb)
    set L := Nat.log 2 (N / b) with hL
    set k := L / 2 with hk
    refine ⟨k, ?_, ?_, ?_⟩
    · calc 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ N / b := Nat.pow_log_le_self 2 (by omega)
        _ ≤ N := Nat.div_le_self _ _
    · have h1 : L ≤ Nat.log 2 N := Nat.log_mono_right (Nat.div_le_self _ _)
      have h2 := Nat.log_le_clog 2 N
      omega
    · -- `λ² ≤ N/b < 4λ²`
      have hlow : 2 ^ (2 * k) ≤ N / b :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_log_le_self 2 (by omega))
      have hhigh : N / b < 2 ^ (2 * k + 2) :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hsq : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
      have hsq4 : 2 ^ (2 * k + 2) = 4 * (2 ^ k * 2 ^ k) := by rw [pow_add, hsq]; ring
      -- in `ℕ`: `b λ² ≤ N < 4 b λ²`
      have hA : 2 ^ k * 2 ^ k * b ≤ N := by
        rw [← hsq]
        exact (Nat.le_div_iff_mul_le hb).1 hlow
      have hB : N < 4 * (2 ^ k * 2 ^ k) * b := by
        rw [← hsq4]
        exact (Nat.div_lt_iff_lt_mul hb).1 hhigh
      have hlam : (0 : ℝ) < 2 ^ k := by positivity
      set lam : ℝ := 2 ^ k with hlam_def
      have hAr : lam * lam * b ≤ N := by
        have := (Nat.cast_le (α := ℝ)).2 hA
        push_cast at this
        exact this
      have hBr : (N : ℝ) ≤ 4 * (lam * lam) * b := by
        have := (Nat.cast_lt (α := ℝ)).2 hB
        push_cast at this
        linarith
      -- `b λ ≤ √(bN)`
      have hT1 : (b : ℝ) * lam ≤ Real.sqrt (b * N) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        nlinarith
      -- `N/λ ≤ 2 √(bN)`
      have hT2 : (N : ℝ) / lam ≤ 2 * Real.sqrt (b * N) := by
        rw [div_le_iff₀ hlam]
        have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ b * N by positivity)
        have hsn := Real.sqrt_nonneg ((b : ℝ) * N)
        have h : (N : ℝ) ≤ 2 * lam * Real.sqrt (b * N) := by
          by_contra hc
          rw [not_le] at hc
          have h1 : (2 * lam * Real.sqrt (b * N)) ^ 2 < (N : ℝ) ^ 2 :=
            pow_lt_pow_left₀ hc (by positivity) two_ne_zero
          have h2 : (2 * lam * Real.sqrt (b * N)) ^ 2 = 4 * (lam * lam) * b * N := by
            rw [mul_pow, hs2]
            ring
          rw [h2] at h1
          nlinarith
        linarith
      -- `⌈N/λ⌉ - 1 ≤ N/λ`
      have hQ : ((numQ N k - 1 : ℕ) : ℝ) ≤ N / lam := by
        rw [le_div_iff₀ hlam]
        have := (Nat.cast_le (α := ℝ)).2 (numQ_sub_one_mul_le N k)
        push_cast at this
        exact this
      have hL1 : ((2 ^ k - 1 : ℕ) : ℝ) ≤ lam := by
        rw [Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        linarith
      push_cast
      have hbL : (b : ℝ) * ((2 ^ k - 1 : ℕ) : ℝ) ≤ b * lam := mul_le_mul_of_nonneg_left hL1 hbr.le
      nlinarith

/-- **`SqrtCost`** (Table 2's caption), from `sqrt_cost_in_range`. -/
theorem sqrt_cost : SqrtCost := by
  obtain ⟨C, hC⟩ := sqrt_cost_in_range
  exact ⟨C, fun N b hN hb => by
    obtain ⟨k, -, hk, hT⟩ := hC N b hN hb
    exact ⟨k, hk, hT⟩⟩

end QCertBench.LKSPREP
