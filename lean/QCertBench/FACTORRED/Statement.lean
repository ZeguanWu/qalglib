import QCertBench.FACTORRED.Model

/-!
# FACTORRED: the statement (Shor §5, the reduction of factoring to order finding)

Frozen statement of item `FACTORRED` (`items/FACTORRED/ITEM.md`), library block `factorred`. The
definitions are in `QCertBench.FACTORRED.Model`, also frozen.

**Sources.** Shor (arXiv:quant-ph/9508027v2) §5, pp. 15–16; Nielsen–Chuang §5.3.2 (pp. 233–234)
and §A4.3 (pp. 633–635) as the second reading.

**Claims.**
* `SqrtFactor` (NC Theorem 5.2 = A4.11, without its operation count): a nontrivial square root of
  `1` modulo a composite `N` gives a nontrivial factor `gcd(x − 1, N)` or `gcd(x + 1, N)`.
* `OrderFactor` (Shor's criterion): for `x` coprime to `n` with even order `r` and
  `x^{r/2} ≢ −1`, `gcd(x^{r/2} − 1, n)` is a nontrivial factor of `n`.
* `HalfOrder` (NC Lemma A4.12, and Shor's "the probability is at most 1/2 of choosing an `x_i`
  having any particular power of two as the largest divisor of its order"): modulo an odd prime
  power `p^α`, exactly half of the units have order divisible by `2^d`, `2^d ∥ φ(p^α)`, and at most
  half have any given `v₂` of their order.
* `FailImp` (NC's proof of Theorem A4.13, Shor's sketch): if `r` is odd or `x^{r/2} ≡ −1 (mod n)`,
  the local orders `r_p` all have the same largest power of `2`.
* `GoodProb` (Shor; NC Theorem 5.3 with the bound its proof supports, FACTORRED-1): for odd `n > 1`
  with `k` distinct prime factors, a random `x` coprime to `n` is good with probability at least
  `1 − 1/2^{k−1}`.
* `Algorithm` (NC's procedure, the order computed exactly): for composite `N` and `1 ≤ x < N`,
  every nonzero output is a nontrivial factor; the algorithm succeeds with probability at least
  `1/2`; and at least `1 − 1/2^{k−1}` when `N` is odd and not a perfect power.

**Not claimed** (see `ITEM.md`): NC's printed `1 − 1/2^m` (false: `N = 21`, FACTORRED-1); the
converse of `FailImp`; every operation count and running time (NC's `O(L³)`, `O((log N)³)`,
Exercise 5.17; Euclid's polynomial time; Shor's "efficiently with classical methods"); the quantum
order-finding subroutine and an end-to-end bound (item ORDERFIND); the complete factorization by
repetition.
-/

namespace QCertBench.FACTORRED

open QCertBench.ORDERFIND

noncomputable section

/-- **NC Theorem 5.2 (= A4.11).** "Suppose `N` is an `L` bit composite number, and `x` is a
non-trivial solution to the equation `x² = 1 (mod N)` in the range `1 ≤ x ≤ N`, that is, neither
`x = 1 (mod N)` nor `x = N − 1 = −1 (mod N)`. Then at least one of `gcd(x − 1, N)` and
`gcd(x + 1, N)` is a non-trivial factor of `N`." (The operation count is not claimed.) -/
def SqrtFactor : Prop :=
  ∀ N x : ℕ, 1 < N → ¬ N.Prime → 1 ≤ x → x ≤ N →
    (x : ZMod N) ^ 2 = 1 → (x : ZMod N) ≠ 1 → (x : ZMod N) ≠ -1 →
      NontrivialFactor N (Nat.gcd (x - 1) N) ∨ NontrivialFactor N (Nat.gcd (x + 1) N)

/-- **Shor's criterion** (§5, p. 15–16): "Since `(x^{r/2} − 1)(x^{r/2} + 1) = x^r − 1 ≡ 0 (mod n)`,
the `gcd(x^{r/2} − 1, n)` fails to be a non-trivial divisor of `n` only if `r` is odd or if
`x^{r/2} ≡ −1 (mod n)`." -/
def OrderFactor : Prop :=
  ∀ n x : ℕ, 2 ≤ n → Nat.Coprime x n → Good n x →
    NontrivialFactor n (Nat.gcd (x ^ (ord n x / 2) - 1) n)

/-- **NC Lemma A4.12**, with Shor's form: for an odd prime `p` and `α ≥ 1`, let `2^d` be the largest
power of `2` dividing `φ(p^α)`. Then exactly half of the units modulo `p^α` have an order divisible
by `2^d` ("with probability exactly one-half `2^d` divides the order"), and for every `t` at most
half of them have `2^t` as the largest power of `2` dividing their order. -/
def HalfOrder : Prop :=
  ∀ p α : ℕ, p.Prime → p ≠ 2 → 1 ≤ α →
    2 *((units (p ^ α)).filter fun x => 2 ^ v2 (Nat.totient (p ^ α)) ∣ ord (p ^ α) x).card =
        Nat.totient (p ^ α) ∧
      ∀ t : ℕ, 2 * ((units (p ^ α)).filter fun x => v2 (ord (p ^ α) x) = t).card ≤
        Nat.totient (p ^ α)

/-- **The failure condition** (NC's proof of Theorem A4.13: "to have `r` odd or `x^{r/2} = −1
(mod N)` it is necessary that `d_j` takes the same value for all `j`"; Shor: "the algorithm only
fails if all of these powers of 2 agree"): for odd `n` and `x` coprime to `n`, if the order `r` is
odd or `x^{r/2} ≡ −1 (mod n)`, the local orders `r_p` at all prime factors `p` of `n` have the same
largest power of `2`. -/
def FailImp : Prop :=
  ∀ n x : ℕ, Odd n → Nat.Coprime x n →
    (¬ Even (ord n x) ∨ (x : ZMod n) ^ (ord n x / 2) = -1) →
      ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, v2 (localOrd n p x) = v2 (localOrd n q x)

/-- **The probability bound** (Shor: "yields a factor of `n` with probability at least
`1 − 1/2^{k−1}`, where `k` is the number of distinct odd prime factors of `n`"; NC Theorem 5.3 with
the bound its proof supports, FACTORRED-1): for odd `n > 1`, a uniformly random `x` coprime to `n`
has even order `r` and `x^{r/2} ≢ −1 (mod n)` with probability at least `1 − 1/2^{k−1}`. -/
def GoodProb : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → 1 - 1 / (2 : ℝ) ^ (numPrimeFactors n - 1) ≤ goodFrac n

/-- **NC's algorithm** "Reduction of factoring to order-finding" (§5.3.2, p. 233–234; §A4.3,
p. 634–635), with the order of `x` computed exactly (`reduce`): for a composite `N` and `x` uniform
on `1, …, N − 1`,
* every nonzero output is a nontrivial factor of `N`;
* the algorithm succeeds with probability at least `1/2` ("with probability at least one-half");
* if `N` is odd and not a perfect power, it succeeds with probability at least `1 − 1/2^{k−1}`. -/
def Algorithm : Prop :=
  ∀ N : ℕ, 1 < N → ¬ N.Prime →
    (∀ x, 1 ≤ x → x < N → reduce N x ≠ 0 → NontrivialFactor N (reduce N x)) ∧
    1 / 2 ≤ successFrac N ∧
    (Odd N → (¬ ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a ^ b = N) →
      1 - 1 / (2 : ℝ) ^ (numPrimeFactors N - 1) ≤ successFrac N)

/-- The statement of item `FACTORRED`. -/
def Statement : Prop :=
  SqrtFactor ∧ OrderFactor ∧ HalfOrder ∧ FailImp ∧ GoodProb ∧ Algorithm

end

end QCertBench.FACTORRED
