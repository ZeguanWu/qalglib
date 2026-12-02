import QCertBench.KPTOMO.Runs

/-!
# KPTOMO: tools for the proof of Lemma 4.2 and Theorem 4.3

Counts and empirical frequencies, the number of runs, the set `S` and its size, the conversion of
`exp(−c ln d)` into powers of `d`, the combined Chernoff bound for `0 < β ≤ 1`, and the two-stage
bound `jointProb ≥ c · Pr[stage 1 ∈ G]` when stage 2 succeeds with probability `≥ c` from `G`.
-/

set_option linter.unusedSectionVars false

namespace QCertBench.KPTOMO

open QCertBench.CIRCUIT QCertBench.Query Matrix Finset Real

noncomputable section

/-! ## Counts -/

section Counts

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

lemma sum_countIn_singleton (T : Finset A) (ω : Fin N → A) :
    ∑ a ∈ T, (countIn {a} ω : ℝ) = countIn T ω := by
  simp_rw [countIn_eq_sum, mem_singleton]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq]

lemma countIn_univ (ω : Fin N → A) : countIn univ ω = N := by
  simp [countIn]

lemma countIn_eq_zero_of_forall {T : Finset A} {ω : Fin N → A} (h : ∀ j, ω j ∉ T) :
    countIn T ω = 0 := by
  simp [countIn, h]

end Counts

/-! ## The number of runs and the empirical frequencies -/

variable {n : ℕ}

lemma one_le_sampleCount (d : ℕ) (δ : ℝ) : 1 ≤ sampleCount d δ :=
  le_max_left _ _

lemma le_sampleCount (d : ℕ) (δ : ℝ) : 36 * (d : ℝ) * Real.log d / δ ^ 2 ≤ sampleCount d δ := by
  have h1 := Nat.le_ceil (36 * (d : ℝ) * Real.log d / δ ^ 2)
  have h2 : ⌈36 * (d : ℝ) * Real.log d / δ ^ 2⌉₊ ≤ sampleCount d δ := le_max_right _ _
  exact h1.trans (by exact_mod_cast h2)

lemma empirical_nonneg {N : ℕ} (ω : Fin N → Qubits n) (i : Qubits n) : 0 ≤ empirical ω i := by
  unfold empirical; positivity

lemma empirical_mul {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → Qubits n) (i : Qubits n) :
    empirical ω i * N = countIn {i} ω := by
  unfold empirical
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp

lemma sum_empirical_set {N : ℕ} (ω : Fin N → Qubits n) (T : Finset (Qubits n)) :
    ∑ i ∈ T, empirical ω i = countIn T ω / N := by
  unfold empirical
  rw [← sum_div, sum_countIn_singleton]

lemma empirical_isDist {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → Qubits n) : GR.IsDist (empirical ω) := by
  refine ⟨empirical_nonneg ω, ?_⟩
  rw [sum_empirical_set, countIn_univ]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp

/-! ## The set `S` and `[d]` -/

/-- Lemma 4.2's `S = {i | x_i² ≥ δ²/d}`. -/
def bigSet (d : ℕ) (δ : ℝ) (x : Qubits n → ℝ) : Finset (Qubits n) :=
  univ.filter fun i => δ ^ 2 / d ≤ x i ^ 2

/-- The labels of `[d]`. -/
def dSet (d : ℕ) : Finset (Qubits n) :=
  univ.filter fun i => toNat i < d

lemma card_dSet_le (d : ℕ) : (dSet d : Finset (Qubits n)).card ≤ d := by
  have h : (dSet d : Finset (Qubits n)).card ≤ (range d).card := by
    refine card_le_card_of_injOn toNat (fun i hi => ?_) ?_
    · simp only [dSet] at hi
      simpa using hi
    · intro a _ b _ hab
      exact toNat_bijOn.injOn (Set.mem_univ a) (Set.mem_univ b) hab
  simpa using h

lemma mem_dSet_of_ne {d : ℕ} {x : Qubits n → ℝ} (hsupp : ∀ i, d ≤ toNat i → x i = 0)
    {i : Qubits n} (hi : x i ≠ 0) : i ∈ dSet d := by
  simp only [dSet, mem_filter, mem_univ, true_and]
  by_contra h
  exact hi (hsupp i (not_lt.mp h))

lemma bigSet_subset {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (hd : 1 ≤ d) {x : Qubits n → ℝ}
    (hsupp : ∀ i, d ≤ toNat i → x i = 0) : bigSet d δ x ⊆ dSet d := by
  intro i hi
  simp only [bigSet, mem_filter, mem_univ, true_and] at hi
  refine mem_dSet_of_ne hsupp fun h0 => ?_
  have : 0 < δ ^ 2 / d := div_pos (by positivity) (by exact_mod_cast hd)
  rw [h0] at hi
  linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]

lemma card_bigSet_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (hd : 1 ≤ d) {x : Qubits n → ℝ}
    (hsupp : ∀ i, d ≤ toNat i → x i = 0) : ((bigSet d δ x).card : ℝ) ≤ d := by
  exact_mod_cast (card_le_card (bigSet_subset hδ hd hsupp)).trans (card_dSet_le d)

/-- `∑_{i ∉ S} x_i² ≤ δ²`: each term is below `δ²/d`, and at most `d` are not `0`. -/
lemma sum_small_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (hd : 1 ≤ d) {x : Qubits n → ℝ}
    (hsupp : ∀ i, d ≤ toNat i → x i = 0) :
    ∑ i ∈ (bigSet d δ x)ᶜ, x i ^ 2 ≤ δ ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∑ i ∈ (bigSet d δ x)ᶜ, x i ^ 2 =
      ∑ i ∈ (bigSet d δ x)ᶜ.filter (· ∈ dSet d), x i ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · have : x i = 0 := by
        by_contra h0
        exact h (mem_dSet_of_ne hsupp h0)
      simp [this]
  rw [h1]
  have hcard : (((bigSet d δ x)ᶜ.filter (· ∈ dSet d)).card : ℝ) ≤ d := by
    have := (card_le_card (show (bigSet d δ x)ᶜ.filter (· ∈ dSet d) ⊆ dSet d from
      fun i hi => (mem_filter.mp hi).2)).trans (card_dSet_le (n := n) d)
    exact_mod_cast this
  calc ∑ i ∈ (bigSet d δ x)ᶜ.filter (· ∈ dSet d), x i ^ 2
      ≤ ∑ _i ∈ (bigSet d δ x)ᶜ.filter (· ∈ dSet d), δ ^ 2 / d := by
        refine sum_le_sum fun i hi => ?_
        have h := (mem_filter.mp hi).1
        simp only [bigSet, mem_compl, mem_filter, mem_univ, true_and, not_le] at h
        exact h.le
    _ = (((bigSet d δ x)ᶜ.filter (· ∈ dSet d)).card : ℝ) * (δ ^ 2 / d) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ d * (δ ^ 2 / d) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = δ ^ 2 := by field_simp

end

end QCertBench.KPTOMO
