import QCertBench.ORDERFIND.Model

/-!
# FACTORRED: the reduction of factoring to order finding (model)

Item `FACTORRED` (`items/FACTORRED/ITEM.md`), library block `factorred` (family SHOR). This file
only defines; `QCertBench.FACTORRED.Statement` states the claims. Both files are frozen.

## Sources

* P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*, arXiv:quant-ph/9508027**v2** (library source `Shor`), §5, pp. 15–16: "choose
  a random `x (mod n)`, find its order `r`, and compute `gcd(x^{r/2} − 1, n)`"; it "fails to be a
  non-trivial divisor of `n` only if `r` is odd or if `x^{r/2} ≡ −1 (mod n)`"; the procedure
  "yields a factor of `n` with probability at least `1 − 1/2^{k−1}`, where `k` is the number of
  distinct odd prime factors of `n`", with a sketch (the Chinese remainder theorem, the cyclic
  groups of units modulo odd prime powers, the largest powers of 2 dividing the local orders).
* M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information* (10th anniversary
  ed.), §5.3.2 (pp. 233–234: Theorems 5.2 and 5.3, the algorithm "Reduction of factoring to
  order-finding") and Appendix 4, §A4.3 (pp. 633–635: the proofs, Theorem A4.11, Lemma A4.12,
  Theorem A4.13), as the second reading.

## Model (each point is a reading choice in `ITEM.md`)

* **The order** of `x` modulo `n` is item ORDERFIND's `ord n x = orderOf (x : ZMod n)`, the least
  `r ≥ 1` with `x^r ≡ 1 (mod n)` when `x` is coprime to `n`.
* **"A random `x`"** is the uniform distribution on a finite set; a probability is a count divided
  by the size of the set. The units are NC's "`x` co-prime to `N`, `1 ≤ x ≤ N − 1`", the set
  `units n` of `x < n` coprime to `n` (Mathlib's set for `Nat.totient`).
* **The largest power of 2** dividing `m` is `2 ^ v2 m`, with `v2 m` the exponent of `2` in `m`.
* **The local order** `r_p` of `x` at a prime `p ∣ n` is its order modulo `p^a`, `p^a ∥ n`.
* **The algorithm** (`reduce`) is NC's five steps with the order of `x` computed exactly (`ord`):
  `2` for even `N`; a base `a` of `N = a^b` (`b ≥ 2`); `gcd(x, N)` if it exceeds `1`; then, for `r`
  even with `x^{r/2} ≢ −1`, the first of `gcd(x^{r/2} − 1, N)`, `gcd(x^{r/2} + 1, N)` that is a
  nontrivial factor. The value `0` means that the algorithm fails.
-/

namespace QCertBench.FACTORRED

open QCertBench.ORDERFIND

noncomputable section

/-- `d` is a nontrivial factor of `n`: `d ∣ n` and `1 < d < n`. -/
def NontrivialFactor (n d : ℕ) : Prop :=
  d ∣ n ∧ 1 < d ∧ d < n

/-- The exponent of `2` in `m`: `2 ^ v2 m` is the largest power of `2` dividing `m` (for `m ≠ 0`). -/
def v2 (m : ℕ) : ℕ :=
  m.factorization 2

/-- The residues `x < n` coprime to `n` (NC's `Z*_n`, "`1 ≤ x ≤ N − 1` co-prime to `N`" for
`n ≥ 2`); there are `φ(n)` of them (`Nat.totient`). -/
def units (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter n.Coprime

/-- **Shor's success condition**: the order `r` of `x` modulo `n` is even and
`x^{r/2} ≢ −1 (mod n)`. -/
def Good (n x : ℕ) : Prop :=
  Even (ord n x) ∧ (x : ZMod n) ^ (ord n x / 2) ≠ -1

/-- The fraction of the units `x` modulo `n` that satisfy `Good`: the probability that a uniformly
random `x` coprime to `n` is good. -/
def goodFrac (n : ℕ) : ℝ :=
  open Classical in
  (((units n).filter (Good n)).card : ℝ) / (Nat.totient n : ℝ)

/-- The local order `r_p` of `x` at the prime `p`: its order modulo `p ^ a`, where `p ^ a` is the
largest power of `p` dividing `n`. -/
def localOrd (n p x : ℕ) : ℕ :=
  ord (p ^ n.factorization p) x

/-- The number `k` of distinct prime factors of `n` (all odd for odd `n`). -/
def numPrimeFactors (n : ℕ) : ℕ :=
  n.primeFactors.card

/-- NC's step 2: the least base `a ≥ 2` with `N = a ^ b` for some `b ≥ 2`, or `0` if `N` is not a
perfect power. -/
def powBase (N : ℕ) : ℕ :=
  open Classical in
  if h : ∃ a : ℕ, 2 ≤ a ∧ ∃ b : ℕ, 2 ≤ b ∧ a ^ b = N then Nat.find h else 0

/-- The test of NC's step 5: `1 < d < N`. -/
def nontriv (N d : ℕ) : Prop :=
  1 < d ∧ d < N

/-- **NC's reduction of factoring to order finding** (§5.3.2), with the order of `x` computed
exactly: the factor returned, or `0` when the algorithm fails.
1. `N` even: `2`.
2. `N = a ^ b` with `b ≥ 2`: `a`.
3. `gcd(x, N) > 1`: `gcd(x, N)`.
4. `r = ord N x`.
5. `r` even and `x^{r/2} ≢ −1`: the first of `gcd(x^{r/2} − 1, N)`, `gcd(x^{r/2} + 1, N)` that is
   a nontrivial factor; otherwise `0`. -/
def reduce (N x : ℕ) : ℕ :=
  open Classical in
  if Even N then 2
  else if powBase N ≠ 0 then powBase N
  else if 1 < Nat.gcd x N then Nat.gcd x N
  else if Good N x then
    if nontriv N (Nat.gcd (x ^ (ord N x / 2) - 1) N) then Nat.gcd (x ^ (ord N x / 2) - 1) N
    else if nontriv N (Nat.gcd (x ^ (ord N x / 2) + 1) N) then Nat.gcd (x ^ (ord N x / 2) + 1) N
    else 0
  else 0

/-- The probability that the algorithm returns a factor (a nonzero value) for `x` uniform on
`1, …, N − 1` (NC's step 3). -/
def successFrac (N : ℕ) : ℝ :=
  open Classical in
  (((Finset.Ico 1 N).filter fun x => reduce N x ≠ 0).card : ℝ) / ((N : ℝ) - 1)

end

end QCertBench.FACTORRED
