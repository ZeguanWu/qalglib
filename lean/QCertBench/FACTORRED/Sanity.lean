import QCertBench.FACTORRED.Statement

/-!
# FACTORRED: sanity checks (not part of the proof)

* `nc_bound_false`: NC's printed bound `1 − 1/2^m` (Theorem 5.3 = A4.13) is false at `N = 21 = 3·7`
  (`m = 2`): exactly six of the twelve units are good, so the probability is `1/2 < 3/4`
  (FACTORRED-1). `goodFrac_21` shows that Shor's `1 − 1/2^{k−1}` is attained there.
* NC's worked examples: `N = 15`, `x = 7` (order `4`, `gcd(7² − 1, 15) = 3`) and Exercise 5.18,
  `N = 91`, `x = 4` (order `6`, `4³ = 64 ≢ −1`, `gcd(63, 91) = 7`): the hypotheses of `OrderFactor`
  hold together.
* `failImp_hyp`: `x = 5` modulo `21` has order `6` and `5³ ≡ −1`, so `FailImp`'s hypotheses hold.
* `reduce_4`, `reduce_21_2`, `reduce_21_5`: the algorithm returns `2` for `N = 4`, the factor `7`
  for `N = 21`, `x = 2`, and fails for `x = 5`.
* `v2_12`: `v2` is the exponent of `2` (`12 = 2² · 3`).
-/

namespace QCertBench.FACTORRED.Sanity

open QCertBench.ORDERFIND QCertBench.FACTORRED

/-- The order from a direct check: `x^r ≡ 1` and no smaller positive power is `1`. -/
theorem ord_eq {n x r : ℕ} (hr : 0 < r) (h1 : (x : ZMod n) ^ r = 1)
    (h2 : ∀ m < r, 0 < m → (x : ZMod n) ^ m ≠ 1) : ord n x = r := by
  unfold ord
  rw [orderOf_eq_iff hr]
  exact ⟨h1, fun m hm h0 => h2 m hm h0⟩

theorem good_iff_of_ord {n x r : ℕ} (h : ord n x = r) :
    Good n x ↔ (Even r ∧ (x : ZMod n) ^ (r / 2) ≠ -1) := by
  rw [Good, h]

/-! ### `N = 21`: the orders of the twelve units -/

theorem ord21_1 : ord 21 1 = 1 := ord_eq (by decide) (by decide) (by decide)
theorem ord21_2 : ord 21 2 = 6 := ord_eq (by decide) (by decide) (by decide)
theorem ord21_4 : ord 21 4 = 3 := ord_eq (by decide) (by decide) (by decide)
theorem ord21_5 : ord 21 5 = 6 := ord_eq (by decide) (by decide) (by decide)
theorem ord21_8 : ord 21 8 = 2 := ord_eq (by decide) (by decide) (by decide)
theorem ord21_10 : ord 21 10 = 6 := ord_eq (by decide) (by decide) (by decide)
theorem ord21_11 : ord 21 11 = 6 := ord_eq (by decide) (by decide) (by decide)
theorem ord21_13 : ord 21 13 = 2 := ord_eq (by decide) (by decide) (by decide)
theorem ord21_16 : ord 21 16 = 3 := ord_eq (by decide) (by decide) (by decide)
theorem ord21_17 : ord 21 17 = 6 := ord_eq (by decide) (by decide) (by decide)
theorem ord21_19 : ord 21 19 = 6 := ord_eq (by decide) (by decide) (by decide)
theorem ord21_20 : ord 21 20 = 2 := ord_eq (by decide) (by decide) (by decide)

theorem units_21 : units 21 = {1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20} := by decide

/-- The good units modulo `21`: `2, 8, 10, 11, 13, 19`. -/
theorem good_21 (x : ℕ) (hx : x ∈ units 21) :
    Good 21 x ↔ x ∈ ({2, 8, 10, 11, 13, 19} : Finset ℕ) := by
  rw [units_21] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (good_iff_of_ord ord21_1).trans (by decide)
  · exact (good_iff_of_ord ord21_2).trans (by decide)
  · exact (good_iff_of_ord ord21_4).trans (by decide)
  · exact (good_iff_of_ord ord21_5).trans (by decide)
  · exact (good_iff_of_ord ord21_8).trans (by decide)
  · exact (good_iff_of_ord ord21_10).trans (by decide)
  · exact (good_iff_of_ord ord21_11).trans (by decide)
  · exact (good_iff_of_ord ord21_13).trans (by decide)
  · exact (good_iff_of_ord ord21_16).trans (by decide)
  · exact (good_iff_of_ord ord21_17).trans (by decide)
  · exact (good_iff_of_ord ord21_19).trans (by decide)
  · exact (good_iff_of_ord ord21_20).trans (by decide)

theorem totient_21 : Nat.totient 21 = 12 := by decide

theorem primeFactors_21 : numPrimeFactors 21 = 2 := by
  unfold numPrimeFactors
  rw [show (21 : ℕ) = 3 * 7 from rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  decide

/-- Exactly half of the units modulo `21` are good. -/
theorem goodFrac_21 : goodFrac 21 = 1 / 2 := by
  classical
  unfold goodFrac
  rw [Finset.filter_congr good_21, totient_21]
  rw [show ((units 21).filter fun x => x ∈ ({2, 8, 10, 11, 13, 19} : Finset ℕ)).card = 6 by decide]
  norm_num

/-- **NC's printed bound is false** (FACTORRED-1): Theorem 5.3 (= A4.13) claims probability at least
`1 − 1/2^m` for odd composite `N` with `m` distinct prime factors; at `N = 21` the probability is
`1/2 < 3/4`. -/
theorem nc_bound_false :
    ¬ ∀ N : ℕ, Odd N → 1 < N → ¬ N.Prime →
      1 - 1 / (2 : ℝ) ^ numPrimeFactors N ≤ goodFrac N := by
  intro h
  have := h 21 (by decide) (by norm_num) (by norm_num)
  rw [primeFactors_21, goodFrac_21] at this
  norm_num at this

/-- Shor's bound `1 − 1/2^{k−1}` is attained at `N = 21`. -/
theorem shor_bound_tight_21 : goodFrac 21 = 1 - 1 / (2 : ℝ) ^ (numPrimeFactors 21 - 1) := by
  rw [goodFrac_21, primeFactors_21]
  norm_num

/-! ### NC's examples -/

theorem ord15_7 : ord 15 7 = 4 := ord_eq (by decide) (by decide) (by decide)

/-- `N = 15`, `x = 7`: the hypotheses of `OrderFactor` hold and `gcd(7² − 1, 15) = 3`. -/
theorem fifteen : Nat.Coprime 7 15 ∧ Good 15 7 ∧ Nat.gcd (7 ^ (ord 15 7 / 2) - 1) 15 = 3 := by
  refine ⟨by decide, (good_iff_of_ord ord15_7).2 (by decide), ?_⟩
  rw [ord15_7]
  decide

theorem ord91_4 : ord 91 4 = 6 := ord_eq (by decide) (by decide) (by decide)

/-- NC Exercise 5.18: `N = 91`, `x = 4`, `r = 6`, `x^{r/2} = 64 ≢ −1`, `gcd(64 − 1, 91) = 7`. -/
theorem ninetyone : Nat.Coprime 4 91 ∧ Good 91 4 ∧ 4 ^ (ord 91 4 / 2) % 91 = 64 ∧
    Nat.gcd (4 ^ (ord 91 4 / 2) - 1) 91 = 7 := by
  refine ⟨by decide, (good_iff_of_ord ord91_4).2 (by decide), ?_, ?_⟩ <;> rw [ord91_4] <;> decide

/-- `FailImp`'s hypotheses hold: `x = 5` modulo `21` has even order `6` and `5³ ≡ −1`. -/
theorem failImp_hyp : Odd 21 ∧ Nat.Coprime 5 21 ∧ Even (ord 21 5) ∧
    (5 : ZMod 21) ^ (ord 21 5 / 2) = -1 := by
  rw [ord21_5]
  decide

/-! ### The algorithm -/

theorem not_perfectPower_21 : ¬ ∃ a : ℕ, 2 ≤ a ∧ ∃ b : ℕ, 2 ≤ b ∧ a ^ b = 21 := by
  rintro ⟨a, ha, b, hb, h⟩
  have hb' : b < 6 := by
    by_contra hb6
    have : 2 ^ 6 ≤ a ^ b := (Nat.pow_le_pow_left ha 6).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have ha' : a < 22 := by
    by_contra ha22
    have : a ^ 1 ≤ a ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    simp at this
    omega
  have key : ∀ a < 22, ∀ b < 6, 2 ≤ a → 2 ≤ b → a ^ b ≠ 21 := by decide
  exact key a ha' b hb' ha hb h

theorem powBase_21 : powBase 21 = 0 := by
  unfold powBase
  rw [dite_eq_right not_perfectPower_21]

theorem reduce_4 : reduce 4 1 = 2 := by
  unfold reduce
  rw [ite_eq_left (by decide)]

/-- `N = 21`, `x = 2`: the order is `6`, `2³ = 8 ≢ −1`, and the algorithm returns `gcd(7, 21) = 7`. -/
theorem reduce_21_2 : reduce 21 2 = 7 := by
  have hg : Good 21 2 := (good_iff_of_ord ord21_2).2 (by decide)
  unfold reduce
  rw [ite_eq_right (by decide), powBase_21, ite_eq_right (by simp), ite_eq_right (by decide), ite_eq_left hg, ord21_2]
  rw [ite_eq_left (by unfold nontriv; decide)]
  decide

/-- `N = 21`, `x = 5`: the order is `6` and `5³ ≡ −1`, so the algorithm fails. -/
theorem reduce_21_5 : reduce 21 5 = 0 := by
  have hg : ¬ Good 21 5 := by rw [good_iff_of_ord ord21_5]; decide
  unfold reduce
  rw [ite_eq_right (by decide), powBase_21, ite_eq_right (by simp), ite_eq_right (by decide), ite_eq_right hg]

/-! ### `v2` -/

theorem v2_12 : v2 12 = 2 := by
  unfold v2
  rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
    Nat.Prime.factorization_pow Nat.prime_two]
  simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide)]

end QCertBench.FACTORRED.Sanity
