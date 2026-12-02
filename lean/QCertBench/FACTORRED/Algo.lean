import QCertBench.FACTORRED.Count

/-!
# FACTORRED: NC's algorithm "Reduction of factoring to order-finding"

NC (p. 234): "Steps 1 and 2 of the algorithm either return a factor, or else ensure that `N` is an
odd integer with more than one prime factor … Step 3 either returns a factor, or produces a
randomly chosen element `x` of `{0, 1, 2, …, N − 1}`. Step 4 calls the order-finding subroutine …
Step 5 completes the algorithm, since Theorem 5.3 guarantees that with probability at least
one-half `r` will be even and `x^{r/2} ≠ −1 (mod N)`, and then Theorem 5.2 guarantees that either
`gcd(x^{r/2} − 1, N)` or `gcd(x^{r/2} + 1, N)` is a non-trivial factor of `N`."

* `powBase_spec`, `powBase_ne_zero_of`, `powBase_eq_zero_of`: step 2;
* `reduce_correct`: every nonzero output is a nontrivial factor;
* `two_le_numPrimeFactors`: an odd composite `N` that is not a perfect power has at least two prime
  factors;
* `successFrac_ge`: for odd `N` that is not a perfect power, only the bad units fail
  (`OrderFactor`), so the probability is at least `1 − 1/2^{k−1}` (`card_bad_le`);
* `algorithm`: the claim `Algorithm`.
-/

namespace QCertBench.FACTORRED

open QCertBench.ORDERFIND Finset

lemma powBase_spec {N : ℕ} (h : powBase N ≠ 0) :
    2 ≤ powBase N ∧ ∃ b : ℕ, 2 ≤ b ∧ powBase N ^ b = N := by
  classical
  unfold powBase at h ⊢
  split_ifs at h ⊢ with h'
  · exact Nat.find_spec h'
  · exact absurd rfl h

lemma powBase_ne_zero_of {N : ℕ} (h : ∃ a : ℕ, 2 ≤ a ∧ ∃ b : ℕ, 2 ≤ b ∧ a ^ b = N) :
    powBase N ≠ 0 := by
  classical
  unfold powBase
  rw [dite_eq_left h]
  have := (Nat.find_spec h).1
  omega

lemma powBase_eq_zero_of {N : ℕ} (h : ¬ ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a ^ b = N) : powBase N = 0 := by
  classical
  unfold powBase
  rw [dite_eq_right fun ⟨a, ha, b, hb, hab⟩ => h ⟨a, b, ha, hb, hab⟩]

/-- **Every nonzero output is a nontrivial factor** (NC's steps 1, 2, 3 and 5). -/
theorem reduce_correct {N x : ℕ} (hN : 1 < N) (hnp : ¬ N.Prime) (hx1 : 1 ≤ x) (hxN : x < N)
    (hne : reduce N x ≠ 0) : NontrivialFactor N (reduce N x) := by
  unfold reduce at hne ⊢
  split_ifs at hne ⊢ with hE hP hg hG h₁ h₂
  · -- step 1: `N` even and not prime, so `N ≥ 4`
    have hN2 : N ≠ 2 := by
      rintro rfl
      exact hnp Nat.prime_two
    exact ⟨even_iff_two_dvd.1 hE, by norm_num, by omega⟩
  · -- step 2: `N = a^b`, `a ≥ 2`, `b ≥ 2`
    obtain ⟨ha, b, hb, hab⟩ := powBase_spec hP
    refine ⟨⟨powBase N ^ (b - 1), ?_⟩, by omega, ?_⟩
    · rw [← pow_succ', show b - 1 + 1 = b by omega, hab]
    · calc powBase N = powBase N ^ 1 := (pow_one _).symm
        _ < powBase N ^ b := Nat.pow_lt_pow_right (by omega) (by omega)
        _ = N := hab
  · -- step 3: `gcd(x, N) > 1`, and `gcd(x, N) ≤ x < N`
    exact ⟨Nat.gcd_dvd_right _ _, hg, lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hxN⟩
  · exact ⟨Nat.gcd_dvd_right _ _, h₁.1, h₁.2⟩
  · exact ⟨Nat.gcd_dvd_right _ _, h₂.1, h₂.2⟩
  · exact absurd rfl hne
  · exact absurd rfl hne

/-- **An odd composite `N` that is not a perfect power has at least two prime factors** (NC: "Steps
1 and 2 … ensure that `N` is an odd integer with more than one prime factor"). -/
theorem two_le_numPrimeFactors {N : ℕ} (hN : 1 < N) (hnp : ¬ N.Prime) (hpow : powBase N = 0) :
    2 ≤ numPrimeFactors N := by
  by_contra hlt
  rw [not_le] at hlt
  have hne : N.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hN
  have hcard : N.primeFactors.card = 1 := by
    have := hne.card_pos
    unfold numPrimeFactors at hlt
    omega
  obtain ⟨p, a, hp, ha, rfl⟩ := isPrimePow_iff_card_primeFactors_eq_one.2 hcard
  rw [← Nat.prime_iff] at hp
  rcases (show a = 1 ∨ 2 ≤ a by omega) with rfl | ha2
  · exact hnp (by simpa using hp)
  · exact powBase_ne_zero_of ⟨p, hp.two_le, a, ha2, rfl⟩ hpow

/-- The algorithm succeeds for every `x`: the probability is `1`. -/
lemma successFrac_eq_one {N : ℕ} (hN : 1 < N) (h : ∀ x ∈ Ico 1 N, reduce N x ≠ 0) :
    successFrac N = 1 := by
  unfold successFrac
  rw [filter_true_of_mem h, Nat.card_Ico, Nat.cast_sub hN.le, Nat.cast_one]
  have : (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith
  exact div_self this

open Classical in
/-- **For odd `N` that is not a perfect power**, the algorithm fails only on the bad units, so it
succeeds with probability at least `1 − 1/2^{k−1}`. -/
theorem successFrac_ge {N : ℕ} (hN : 1 < N) (hodd : Odd N) (hpow : powBase N = 0) :
    1 - 1 / (2 : ℝ) ^ (numPrimeFactors N - 1) ≤ successFrac N := by
  have hE : ¬ Even N := Nat.not_even_iff_odd.2 hodd
  have mem : ∀ {x : ℕ}, x ∈ units N ↔ x < N ∧ N.Coprime x := by
    intro x
    simp [units, mem_filter, mem_range]
  have hbad := card_bad_le hodd hN
  set bad := (units N).filter fun x => ¬ Good N x
  -- every `x ∈ [1, N)` outside the bad units succeeds
  have hsucc : ∀ x ∈ Ico 1 N, x ∉ bad → reduce N x ≠ 0 := by
    intro x hx hxb
    obtain ⟨hx1, hxN⟩ := mem_Ico.1 hx
    unfold reduce
    rw [ite_eq_right hE, ite_eq_right (not_not.2 hpow)]
    by_cases hg : 1 < Nat.gcd x N
    · rw [ite_eq_left hg]
      omega
    · rw [ite_eq_right hg]
      have hcop : Nat.Coprime x N := by
        have := Nat.gcd_pos_of_pos_left N hx1
        unfold Nat.Coprime
        omega
      have hgood : Good N x := by
        by_contra hb
        exact hxb (mem_filter.2 ⟨mem.2 ⟨hxN, hcop.symm⟩, hb⟩)
      rw [ite_eq_left hgood]
      have hnt := orderFactor N x (by omega) hcop hgood
      rw [ite_eq_left (show nontriv N _ from ⟨hnt.2.1, hnt.2.2⟩)]
      have := hnt.2.1
      omega
  have hsub : Ico 1 N \ bad ⊆ (Ico 1 N).filter fun x => reduce N x ≠ 0 := by
    intro x hx
    rw [mem_sdiff] at hx
    exact mem_filter.2 ⟨hx.1, hsucc x hx.1 hx.2⟩
  have hbadI : bad ⊆ Ico 1 N := by
    intro x hx
    obtain ⟨hxN, hcop⟩ := mem.1 (mem_filter.1 hx).1
    rw [mem_Ico]
    refine ⟨?_, hxN⟩
    rcases Nat.eq_zero_or_pos x with rfl | h
    · rw [Nat.coprime_zero_right] at hcop
      omega
    · exact h
  have hcard := card_le_card hsub
  rw [card_sdiff_of_subset hbadI, Nat.card_Ico] at hcard
  have hbadle : bad.card ≤ N - 1 := by
    have := card_le_card hbadI
    rwa [Nat.card_Ico] at this
  have hφ : (Nat.totient N : ℝ) ≤ N - 1 := by
    have h := Nat.totient_lt N hN
    have : (Nat.totient N : ℝ) + 1 ≤ N := by exact_mod_cast h
    linarith
  have hpow2 : (0 : ℝ) < 2 ^ (numPrimeFactors N - 1) := by positivity
  have hM : (0 : ℝ) < N - 1 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith
  -- in the reals
  have hS : ((N : ℝ) - 1) - bad.card ≤ ((Ico 1 N).filter fun x => reduce N x ≠ 0).card := by
    have h := (Nat.cast_le (α := ℝ)).2 hcard
    rw [Nat.cast_sub hbadle, Nat.cast_sub hN.le, Nat.cast_one] at h
    exact h
  have hB : (bad.card : ℝ) ≤ ((N : ℝ) - 1) / 2 ^ (numPrimeFactors N - 1) := by
    rw [le_div_iff₀ hpow2]
    linarith
  unfold successFrac
  rw [le_div_iff₀ hM]
  have : (1 - 1 / (2 : ℝ) ^ (numPrimeFactors N - 1)) * ((N : ℝ) - 1) =
      ((N : ℝ) - 1) - ((N : ℝ) - 1) / 2 ^ (numPrimeFactors N - 1) := by
    ring
  rw [this]
  linarith

/-- **The claim `Algorithm`** (NC's procedure with the order computed exactly). -/
theorem algorithm : Algorithm := by
  intro N hN hnp
  refine ⟨fun x hx1 hxN hne => reduce_correct hN hnp hx1 hxN hne, ?_,
    fun hodd hnpow => successFrac_ge hN hodd (powBase_eq_zero_of hnpow)⟩
  by_cases hE : Even N
  · rw [successFrac_eq_one hN fun x _ => by unfold reduce; rw [ite_eq_left hE]; omega]
    norm_num
  by_cases hP : powBase N ≠ 0
  · rw [successFrac_eq_one hN fun x _ => by
      unfold reduce
      rw [ite_eq_right hE, ite_eq_left hP]
      exact hP]
    norm_num
  have hpow : powBase N = 0 := not_not.1 hP
  have hk := two_le_numPrimeFactors hN hnp hpow
  have h := successFrac_ge hN (Nat.not_even_iff_odd.1 hE) hpow
  have h2 : (2 : ℝ) ≤ 2 ^ (numPrimeFactors N - 1) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (numPrimeFactors N - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : 1 / (2 : ℝ) ^ (numPrimeFactors N - 1) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num) h2
  linarith

end QCertBench.FACTORRED
