import QCertBench.AQFT.Formula

/-!
# AQFT: Coppersmith's entrywise error and the extreme cases (`Entrywise`, `Extremes`)

Coppersmith (arXiv:quant-ph/0201067v1, pp. 2–3). In his bit indexing `ac = ∑_{j,k} a_j c_k
2^{j+k}`; the terms with `j + k ≥ L` are multiples of `2^L` and drop out of `ω^{ac}`, so the FFT's
exponent is `(FFT)`'s `∑_{j+k ≤ L-1}`, and `AFFT_m` leaves out the terms `j + k < L - m`: "The
argument of 'exp' in AFFT differs from that of FFT by `(2πi/2^L) ∑_{j+k<L-m} a_j c_k 2^{j+k}`.
The magnitude of this difference is bounded by `(2π/2^L) L 2^{L-m}`." The bound: for each `j`,
`∑_{k : j+k < L-m} 2^{j+k} < 2^{L-m}` (distinct powers of 2 below `2^{L-m}`).
-/

namespace QCertBench.AQFT

open QCertBench.CIRCUIT QCertBench.QFT Matrix

noncomputable section

variable {n : ℕ}

lemma bit_le_one (x : Qubits n) (j : Fin n) : bit x j ≤ 1 := by
  have := (x (Fin.rev j)).isLt
  unfold bit
  omega

/-- Coppersmith's `a = ∑_i a_i 2^i` on CIRCUIT's labels. -/
lemma toNat_eq_sum_bit (x : Qubits n) : toNat x = ∑ j : Fin n, bit x j * 2 ^ (j : ℕ) := by
  unfold CIRCUIT.toNat
  refine Fintype.sum_equiv Fin.revPerm _ _ fun ℓ => ?_
  simp only [Fin.revPerm_apply, bit, Fin.rev_rev, Fin.val_rev]
  congr 2
  have := ℓ.isLt
  omega

/-- The terms with `j + k ≥ n`, divided by `2^n`. -/
def highQ (n : ℕ) (a c : Qubits n) : ℕ :=
  ∑ j : Fin n, ∑ k : Fin n,
    if n ≤ (j : ℕ) + k then bit a j * bit c k * 2 ^ ((j : ℕ) + k - n) else 0

/-- `ca = ∑_{j+k<n-m} + ∑_{n-m ≤ j+k ≤ n-1} + 2^n · (∑_{j+k ≥ n} …/2^n)`. -/
lemma toNat_mul_split (m : ℕ) (a c : Qubits n) :
    toNat c * toNat a = lowSum n m a c + afftSum n m a c + 2 ^ n * highQ n a c := by
  rw [toNat_eq_sum_bit, toNat_eq_sum_bit, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [lowSum, afftSum, highQ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : (j : ℕ) + k < n - m
  · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), pow_add]
    ring
  · by_cases h2 : n - m ≤ (j : ℕ) + k ∧ (j : ℕ) + k ≤ n - 1
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega), pow_add]
      ring
    · have h3 : n ≤ (j : ℕ) + k := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, zero_add, zero_add,
        show 2 ^ n * (bit a j * bit c k * 2 ^ ((j : ℕ) + k - n)) =
          bit a j * bit c k * (2 ^ n * 2 ^ ((j : ℕ) + k - n)) by ring,
        ← pow_add, show n + ((j : ℕ) + k - n) = (j : ℕ) + k by omega, pow_add]
      ring

/-- `F_{2^n}`'s entry is `AFFT_m`'s times the left-out factor `exp((2πi/2^n) ∑_{j+k<n-m} …)`. -/
lemma qftOp_apply_eq (m : ℕ) (c a : Qubits n) :
    qftOp n c a = afftOp n m c a *
      Complex.exp (2 * Real.pi * Complex.I * (lowSum n m a c : ℂ) / 2 ^ n) := by
  have hX : (((lowSum n m a c + afftSum n m a c + 2 ^ n * highQ n a c : ℕ) : ℂ) *
      (2 * Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ))) =
      (2 * Real.pi * Complex.I * (afftSum n m a c : ℂ) / 2 ^ n +
        2 * Real.pi * Complex.I * (lowSum n m a c : ℂ) / 2 ^ n) +
      (highQ n a c : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [qftOp_apply, DFT.root, ← Complex.exp_nat_mul, toNat_mul_split m a c, hX, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.exp_add]
  simp only [afftOp, Matrix.of_apply]
  ring

/-- For each `j`, `∑_{k : j+k < N} a_j c_k 2^{j+k} ≤ 2^N - 1`. -/
lemma inner_low_le (N : ℕ) (a c : Qubits n) (j : Fin n) :
    ∑ k : Fin n, (if (j : ℕ) + k < N then bit a j * bit c k * 2 ^ ((j : ℕ) + k) else 0) ≤
      2 ^ N - 1 := by
  have h1 : ∑ k : Fin n, (if (j : ℕ) + k < N then bit a j * bit c k * 2 ^ ((j : ℕ) + k) else 0) ≤
      ∑ k : Fin n, (if (j : ℕ) + k < N then 2 ^ ((j : ℕ) + k) else 0) := by
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs
    · have ha := bit_le_one a j
      have hc := bit_le_one c k
      calc bit a j * bit c k * 2 ^ ((j : ℕ) + k) ≤ 1 * 1 * 2 ^ ((j : ℕ) + k) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hc)
        _ = 2 ^ ((j : ℕ) + k) := by ring
    · exact le_rfl
  have h2 : ∑ k : Fin n, (if (j : ℕ) + k < N then 2 ^ ((j : ℕ) + k) else 0) =
      ∑ s ∈ (Finset.univ.filter fun k : Fin n => (j : ℕ) + k < N).image
        (fun k : Fin n => (j : ℕ) + k), 2 ^ s := by
    rw [Finset.sum_image fun x _ y _ h => Fin.ext (by simpa using h), Finset.sum_filter]
  have h3 : ∑ s ∈ (Finset.univ.filter fun k : Fin n => (j : ℕ) + k < N).image
      (fun k : Fin n => (j : ℕ) + k), 2 ^ s < 2 ^ N := by
    refine Nat.geomSum_lt le_rfl fun s hs => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
    exact (Finset.mem_filter.1 hk).2
  omega

/-- Coppersmith's `∑_{j+k<L-m} a_j c_k 2^{j+k} ≤ L(2^{L-m} - 1)`. -/
lemma lowSum_le (m : ℕ) (a c : Qubits n) : lowSum n m a c ≤ n * (2 ^ (n - m) - 1) := by
  unfold lowSum
  calc _ ≤ ∑ _j : Fin n, (2 ^ (n - m) - 1) :=
        Finset.sum_le_sum fun j _ => inner_low_le (n - m) a c j
    _ = n * (2 ^ (n - m) - 1) := by simp

/-- **Cop p. 3**: `(2π/2^L) ∑_{j+k<L-m} a_j c_k 2^{j+k} ≤ 2πL2^{-m}`. -/
lemma lowSum_bound (m : ℕ) (a c : Qubits n) :
    2 * Real.pi * (lowSum n m a c : ℝ) / 2 ^ n ≤ 2 * Real.pi * n / 2 ^ m := by
  have hL := lowSum_le m a c
  rcases le_or_gt m n with h | h
  · have h2 : (2 : ℝ) ^ n = 2 ^ (n - m) * 2 ^ m := by
      rw [← pow_add]
      congr 1
      omega
    have hl : (lowSum n m a c : ℝ) ≤ n * 2 ^ (n - m) := by
      have : lowSum n m a c ≤ n * 2 ^ (n - m) :=
        hL.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      exact_mod_cast this
    rw [h2, ← div_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc 2 * Real.pi * (lowSum n m a c : ℝ) ≤ 2 * Real.pi * (n * 2 ^ (n - m)) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 2 * Real.pi * n * 2 ^ (n - m) := by ring
  · have h0 : n - m = 0 := by omega
    rw [h0, pow_zero, Nat.sub_self, mul_zero] at hL
    have : lowSum n m a c = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero, zero_div]
    positivity

/-- **Cop pp. 2–3; BEST p. 4.** -/
theorem entrywise : Entrywise := by
  intro n m hm c a
  constructor
  · rw [formula n m hm, qftOp_apply_eq m c a, mul_assoc, ← Complex.exp_add]
    have h0 : 2 * Real.pi * Complex.I * (lowSum n m a c : ℂ) / 2 ^ n +
        (((-(2 * Real.pi * (lowSum n m a c : ℝ) / 2 ^ n)) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [h0, Complex.exp_zero, mul_one]
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    exact lowSum_bound m a c

/-- With `m = 1` only the terms `j + k = n - 1` stay: `∑ = 2^{n-1} ∑_j a_j c_{n-1-j}`. -/
lemma afftSum_one (a c : Qubits n) :
    afftSum n 1 a c = 2 ^ (n - 1) * ∑ j : Fin n, bit a j * bit c (Fin.rev j) := by
  rw [afftSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  rw [Finset.sum_eq_single (Fin.rev j)]
  · have he : (j : ℕ) + (Fin.rev j : ℕ) = n - 1 := by
      rw [Fin.val_rev]
      omega
    rw [ite_eq_left (by omega), he]
    ring
  · intro k _ hk
    refine ite_eq_right fun h => absurd (Fin.ext ?_) hk
    rw [Fin.val_rev]
    omega
  · simp

/-- For `m ≥ n` nothing is left out: `lowSum = 0`. -/
lemma lowSum_of_le {m : ℕ} (h : n ≤ m) (a c : Qubits n) : lowSum n m a c = 0 := by
  unfold lowSum
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ite_eq_right ?_
  omega

/-- **Cop p. 2; BEST p. 3.** -/
theorem extremes : Extremes := by
  refine ⟨fun n c a => ?_, fun n m h => ⟨aqftCircuit_of_le h, ?_⟩⟩
  · simp only [afftOp, Matrix.of_apply]
    congr 1
    rw [afftSum_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h2 : (2 : ℂ) ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [show 2 * (Real.pi : ℂ) * Complex.I *
            (((2 ^ (n - 1) * ∑ j : Fin n, bit a j * bit c (Fin.rev j) : ℕ)) : ℂ) / 2 ^ n =
          ((∑ j : Fin n, bit a j * bit c (Fin.rev j) : ℕ) : ℂ) * (Real.pi * Complex.I) by
        rw [h2]
        push_cast
        field_simp,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  · ext c a
    rw [qftOp_apply_eq m c a, lowSum_of_le h, Nat.cast_zero, mul_zero, zero_div,
      Complex.exp_zero, mul_one]

end

end QCertBench.AQFT
