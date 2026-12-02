import QCertBench.FACTORRED.Statement

/-!
# FACTORRED: a nontrivial square root of `1` gives a factor

NC Theorem A4.11's proof (p. 633): "Since `x² = 1 (mod N)`, it must be that `N` divides
`x² − 1 = (x + 1)(x − 1)`, and thus `N` must have a common factor with one or the other of `(x + 1)`
and `(x − 1)` … the common factor can not be `N` itself." Shor's criterion (§5, p. 15–16) applies it
to `y = x^{r/2}`: `y² = x^r ≡ 1`, `y ≢ 1` by the minimality of `r`, and `y ≢ −1` by hypothesis.

* `nontrivialFactor_gcd_sub`: `gcd(y − 1, N)` is a nontrivial factor;
* `ord_pos`, `pow_ord`: the order of a unit is positive and `x^r ≡ 1`;
* `sqrtFactor`, `orderFactor`: the claims `SqrtFactor` and `OrderFactor`.
-/

namespace QCertBench.FACTORRED

open QCertBench.ORDERFIND

lemma cast_sub_one {N y : ℕ} (hy : 1 ≤ y) : ((y - 1 : ℕ) : ZMod N) = (y : ZMod N) - 1 := by
  rw [Nat.cast_sub hy, Nat.cast_one]

/-- **NC Theorem A4.11's argument**: if `y² ≡ 1` and `y ≢ ±1 (mod N)`, then `gcd(y − 1, N)` is a
nontrivial factor of `N`. -/
theorem nontrivialFactor_gcd_sub {N y : ℕ} (hN : 1 < N) (hy : 1 ≤ y)
    (h2 : (y : ZMod N) ^ 2 = 1) (h1 : (y : ZMod N) ≠ 1) (hm : (y : ZMod N) ≠ -1) :
    NontrivialFactor N (Nat.gcd (y - 1) N) := by
  have hprod : N ∣ (y - 1) * (y + 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, cast_sub_one hy, Nat.cast_add, Nat.cast_one]
    linear_combination h2
  refine ⟨Nat.gcd_dvd_right _ _, ?_, ?_⟩
  · have h0 : Nat.gcd (y - 1) N ≠ 0 := by
      intro h
      rw [Nat.gcd_eq_zero_iff] at h
      omega
    have hne1 : Nat.gcd (y - 1) N ≠ 1 := by
      intro hc
      have hdvd : N ∣ y + 1 := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.symm hc) hprod
      apply hm
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one] at hdvd
      linear_combination hdvd
    omega
  · have hle : Nat.gcd (y - 1) N ≤ N := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    refine lt_of_le_of_ne hle fun heq => h1 ?_
    have hdvd : N ∣ y - 1 := heq ▸ Nat.gcd_dvd_left _ _
    rw [← ZMod.natCast_eq_zero_iff, cast_sub_one hy] at hdvd
    linear_combination hdvd

/-- **The claim `SqrtFactor`** (NC Theorem 5.2 = A4.11): `gcd(x − 1, N)` is a nontrivial factor. -/
theorem sqrtFactor : SqrtFactor := by
  intro N x hN _ hx _ h2 h1 hm
  exact Or.inl (nontrivialFactor_gcd_sub hN hx h2 h1 hm)

/-- A unit modulo `n ≥ 1` has a positive order. -/
lemma ord_pos {n x : ℕ} (hn : 1 ≤ n) (hx : Nat.Coprime x n) : 0 < ord n x := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.1 hn⟩
  unfold ord
  rw [← ZMod.coe_unitOfCoprime x hx, orderOf_units]
  exact orderOf_pos _

lemma pow_ord (n x : ℕ) : (x : ZMod n) ^ ord n x = 1 :=
  pow_orderOf_eq_one _

/-- A number coprime to `n ≥ 2` is positive. -/
lemma pos_of_coprime {n x : ℕ} (hn : 2 ≤ n) (hx : Nat.Coprime x n) : 1 ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | h
  · rw [Nat.coprime_zero_left] at hx
    omega
  · exact h

/-- **The claim `OrderFactor`** (Shor's criterion): `y = x^{r/2}` has `y² ≡ 1`, `y ≢ 1` (as
`0 < r/2 < r`) and `y ≢ −1`. -/
theorem orderFactor : OrderFactor := by
  intro n x hn hx hgood
  obtain ⟨heven, hneg⟩ := hgood
  have hr := ord_pos (by omega) hx
  obtain ⟨m, hm⟩ := heven
  have hx1 := pos_of_coprime hn hx
  have hy : 1 ≤ x ^ (ord n x / 2) := Nat.one_le_pow _ _ hx1
  apply nontrivialFactor_gcd_sub (by omega) hy
  · push_cast
    rw [← pow_mul, show ord n x / 2 * 2 = ord n x by omega]
    exact pow_ord n x
  · push_cast
    have hlt : ord n x / 2 < ord n x := by omega
    exact pow_ne_one_of_lt_orderOf (by omega) hlt
  · push_cast
    exact hneg

end QCertBench.FACTORRED
