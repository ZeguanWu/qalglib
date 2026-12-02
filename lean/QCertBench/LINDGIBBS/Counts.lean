import QCertBench.LINDGIBBS.Basic

/-!
# LINDGIBBS: the counts of Lemma I.2

From the circuit's instruction list: one use each of `Prep_f`, `V_jump`, `QFT_N` and `W`, two
controlled evolutions, each of time `max |t̄| = ⌊N/2⌋ t₀ = ⌈(N−1)/2⌉ t₀` (`maxTime_eq`: the label
`−⌈(N−1)/2⌉` is on the grid), and the register dimension.
-/

namespace QCertBench.LINDGIBBS

noncomputable section

theorem abs_sgn_le (N : ℕ) (k : Fin N) : |(sgn N k : ℝ)| ≤ ((N / 2 : ℕ) : ℝ) := by
  have hk := k.isLt
  have hz : |sgn N k| ≤ ((N / 2 : ℕ) : ℤ) := by
    rw [abs_le]
    unfold sgn
    constructor <;> split_ifs <;> omega
  have h2 : ((|sgn N k| : ℤ) : ℝ) ≤ (((N / 2 : ℕ) : ℤ) : ℝ) := Int.cast_le.2 hz
  rwa [Int.cast_abs, Int.cast_natCast] at h2

/-- The time of one controlled evolution: `max_{t̄} |t̄| = ⌊N/2⌋ t₀`. -/
theorem maxTime_eq (N : ℕ) [NeZero N] (t₀ : ℝ) (ht : 0 ≤ t₀) :
    maxTime N t₀ = ((N / 2 : ℕ) : ℝ) * t₀ := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k _
    rw [tbar, abs_mul, abs_of_nonneg ht, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_sgn_le N k) ht
  · have hN := NeZero.pos N
    by_cases h1 : N = 1
    · subst h1
      simp only [Nat.reduceDiv, Nat.cast_zero, zero_mul]
      exact (abs_nonneg _).trans (Finset.le_sup' (fun k : Fin 1 => |tbar 1 t₀ k|)
        (Finset.mem_univ 0))
    · let k : Fin N := ⟨N - N / 2, by omega⟩
      have hs : sgn N k = -((N / 2 : ℕ) : ℤ) := by
        unfold sgn
        simp only [k]
        split_ifs with h <;> omega
      have hk : |tbar N t₀ k| = ((N / 2 : ℕ) : ℝ) * t₀ := by
        rw [tbar, hs, Int.cast_neg, Int.cast_natCast, abs_mul, abs_of_nonneg ht, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
      rw [← hk]
      exact Finset.le_sup' (fun k : Fin N => |tbar N t₀ k|) (Finset.mem_univ k)

/-- **Lemma I.2's counts.** -/
theorem counts : Counts := by
  intro N _ t₀ ht
  have hT : simTime N t₀ circuit = 2 * ((N / 2 : ℕ) : ℝ) * t₀ := by
    rw [simTime, maxTime_eq N t₀ ht.le]
    have : evolveCount circuit = 2 := by decide
    rw [this]
    push_cast
    ring
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, hT, ?_, ?_⟩
  · rw [hT]
    have h2 : ((2 * (N / 2) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 2
    push_cast at h2
    nlinarith
  · intro B J X _ _ _
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring

end

end QCertBench.LINDGIBBS
