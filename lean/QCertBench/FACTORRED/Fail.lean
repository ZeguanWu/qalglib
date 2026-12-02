import QCertBench.FACTORRED.Gcd

/-!
# FACTORRED: failure forces the local powers of 2 to agree (NC's proof of Theorem A4.13)

"The first case we consider is when `r` is odd. It is easy to see that `r_j ∣ r` for each `j`, and
therefore `r_j` is odd, so `d_j = 0` for all `j`. The second and final case is when `r` is even and
`x^{r/2} = −1 (mod N)`. Then `x^{r/2} = −1 (mod p_j^{α_j})`, so `r_j ∤ (r/2)`. Since `r_j ∣ r` we
must have `d_j = d` for all `j`." (NC p. 634.)

* `ord_dvd_of_dvd`: the order modulo a divisor `m ∣ n` divides the order modulo `n`;
* `v2_localOrd`: each local order has the same power of `2` as `r` when `r` is even and
  `x^{r/2} ≡ −1`, and none when `r` is odd;
* `failImp`: the claim `FailImp`.
-/

namespace QCertBench.FACTORRED

open QCertBench.ORDERFIND

/-- The order of `x` modulo a divisor `m` of `n` divides its order modulo `n` ("`r_j ∣ r`"). -/
lemma ord_dvd_of_dvd {m n : ℕ} (h : m ∣ n) (x : ℕ) : ord m x ∣ ord n x := by
  unfold ord
  apply orderOf_dvd_of_pow_eq_one
  have := congrArg (ZMod.castHom h (ZMod m)) (pow_orderOf_eq_one (x : ZMod n))
  rwa [map_pow, map_one, map_natCast] at this

/-- `x^k ≡ −1 (mod n)` gives `x^k ≡ −1` modulo every divisor of `n`. -/
lemma pow_eq_neg_one_of_dvd {m n x k : ℕ} (h : m ∣ n) (hx : (x : ZMod n) ^ k = -1) :
    (x : ZMod m) ^ k = -1 := by
  have := congrArg (ZMod.castHom h (ZMod m)) hx
  rwa [map_pow, map_neg, map_one, map_natCast] at this

/-- **The local powers of 2** in NC's two cases: for odd `n`, `x` coprime to `n` and `p ∣ n`, if `r`
is odd or `x^{r/2} ≡ −1`, then `v₂(r_p)` is `v₂(r)` when `r` is even and `0` when `r` is odd. -/
theorem v2_localOrd {n x p : ℕ} (hn : Odd n) (hx : Nat.Coprime x n) (hp : p ∈ n.primeFactors)
    (hfail : ¬ Even (ord n x) ∨ (x : ZMod n) ^ (ord n x / 2) = -1) :
    v2 (localOrd n p x) = if Even (ord n x) then v2 (ord n x) else 0 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hn) ⟨0, rfl⟩
  have hpn : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hdvd : localOrd n p x ∣ ord n x := ord_dvd_of_dvd hpn x
  have hr : 0 < ord n x := ord_pos (Nat.pos_of_ne_zero hn0) hx
  have hl : 0 < localOrd n p x := Nat.pos_of_dvd_of_pos hdvd hr
  by_cases he : Even (ord n x)
  · rw [ite_eq_left he]
    have hneg : (x : ZMod n) ^ (ord n x / 2) = -1 := hfail.resolve_left (not_not.2 he)
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2n : 2 ∣ n := Nat.dvd_of_mem_primeFactors hp
      exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 h2n)
    have ha : 1 ≤ n.factorization p :=
      (hp'.dvd_iff_one_le_factorization hn0).1 (Nat.dvd_of_mem_primeFactors hp)
    have hbig : 2 < p ^ n.factorization p := by
      have h3 : 3 ≤ p := by
        have := hp'.two_le
        omega
      calc 2 < 3 := by norm_num
        _ ≤ p := h3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) ha
    have : Fact (2 < p ^ n.factorization p) := ⟨hbig⟩
    have hneg' := pow_eq_neg_one_of_dvd hpn hneg
    -- `r_p ∤ r/2`
    have hndvd : ¬ localOrd n p x ∣ ord n x / 2 := by
      intro hd
      have h1 : (x : ZMod (p ^ n.factorization p)) ^ (ord n x / 2) = 1 :=
        orderOf_dvd_iff_pow_eq_one.1 hd
      exact ZMod.neg_one_ne_one (hneg'.symm.trans h1)
    -- so `r = r_p · m` with `m` odd
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hm
      omega
    have hmodd : ¬ 2 ∣ m := by
      rintro ⟨j, rfl⟩
      apply hndvd
      refine ⟨j, ?_⟩
      rw [hm, show localOrd n p x * (2 * j) = 2 * (localOrd n p x * j) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hm]
    unfold v2
    rw [Nat.factorization_mul hl.ne' hm0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hmodd, add_zero]
  · rw [ite_eq_right he]
    unfold v2
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h2
    exact he (even_iff_two_dvd.2 (dvd_trans h2 hdvd))

/-- **The claim `FailImp`** (NC's proof of Theorem A4.13, the "necessary" direction). -/
theorem failImp : FailImp := by
  intro n x hn hx hfail p hp q hq
  rw [v2_localOrd hn hx hp hfail, v2_localOrd hn hx hq hfail]

end QCertBench.FACTORRED
