import QCertBench.ORDERFIND.Model

/-!
# ORDERFIND: the statement (Shor §5, quantum order finding)

Frozen statement of item `ORDERFIND` (`items/ORDERFIND/ITEM.md`), library block `orderfind`. The
definitions are in `QCertBench.ORDERFIND.Model`, also frozen.

**Source.** Shor (arXiv:quant-ph/9508027v2) §5, pp. 16–19, (5.1)–(5.13) and the count of good
states.

**The setting** (`InSetting`): `n = toNat N ≥ 2`, `x` with an inverse `b` modulo `n` (so `x` is
coprime to `n`), and `q = 2^L` with `n² ≤ q < 2n²`. `r = ord n x` is the order of `x`.

**Claims.**
* `FinalState`: the circuit leaves (5.4), `q^{−1}∑_{a,c} e^{2πiac/q}|c⟩|x^a mod n⟩` (workspace `|0⟩`).
* `ExactProb`: for `0 ≤ k < r`, the probability of `|c, x^k mod n⟩` is (5.5), (5.6) and (5.7).
* `Closeness`: (5.11) ⟺ (5.12), and (5.12) ⇒ (5.13).
* `Unique`: for `q ≥ n²` at most one fraction with denominator `< n` is within `1/2q` of `c/q`.
* `Convergent`: such a fraction is a convergent of `c/q` (Legendre's theorem, in Mathlib).
* `Candidate`: if `|rc − dq| ≤ r/2` and `gcd(d, r) = 1`, the candidate from `c` is `r`.
* `Checked`: `1 ≤ r < n`, `x^r ≡ 1`, and every `r'` with `x^{r'} ≡ 1` is a multiple of `r`.
* `LargeN`: **there is `N₀`, chosen first**, such that for `n ≥ N₀`: each `|c, x^k⟩` with
  `|{rc}_q| ≤ r/2` has probability at least `1/3r²` (Shor: "for sufficiently large `n`"); one run's
  candidate is `r` with probability at least `φ(r)/3r`; and `K` runs output `r` with probability at
  least `1 − (1 − φ(r)/3r)^K`.
* `Cost`: the circuit's gate count is `L` Hadamards, MODEXP's `modExpZero` and QFT's
  `L + L(L−1)/2 + ⌊L/2⌋` gates, on `L + 5ℓ + 2` wires; its gates are Hadamards, SWAPs, controlled
  phases and MODEXP's NOT, CNOT and Toffoli gates. `K` runs run the same circuit `K` times.

**Not claimed** (see `ITEM.md`): `φ(r)/r > δ/log log r` and "`O(log log r)` repetitions" (cited,
Hardy–Wright Thm 328); the polynomial running time of the continued-fraction expansion (cited) and
any classical cost; the approximate Fourier transform (cited to Coppersmith); the "in practice"
variants; the generalization to permutations; Shor's total step count.
-/

namespace QCertBench.ORDERFIND

open QCertBench.CIRCUIT QCertBench.MODEXP

noncomputable section

/-- `e^{2πiv/q}`. -/
def ePhase (q : ℕ) (v : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) / (q : ℂ))

/-- **Shor §5's setting**: `n = toNat N ≥ 2`; `x b ≡ 1 (mod n)` (MODEXP's classical inverse, so `x`
is coprime to `n`); `q = 2^L` with `n² ≤ q < 2n²`. -/
def InSetting (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ) : Prop :=
  2 ≤ toNat N ∧ x * b ≡ 1 [MOD toNat N] ∧ toNat N ^ 2 ≤ 2 ^ L ∧ 2 ^ L < 2 * toNat N ^ 2

/-- **(5.4).** After the circuit the machine is in `q^{−1} ∑_{a, c < q} e^{2πiac/q}|c⟩|x^a mod n⟩`,
with every workspace register in `|0⟩`. -/
def FinalState : Prop :=
  ∀ (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ), InSetting ℓ L N x b →
    finalState ℓ L N x b =
      ∑ a : Qubits L, ∑ c : Qubits L,
        (((2 ^ L : ℕ) : ℂ)⁻¹ * ePhase (2 ^ L) ((toNat a * toNat c : ℕ) : ℤ)) •
          ket (label c (bits ℓ (x ^ toNat a % toNat N)) 0 0 0 0 0)

/-- **(5.5)–(5.7).** For `0 ≤ k < r`, the probability of observing `|c, x^k (mod n)⟩` is
`|q^{−1}∑_{a < q, x^a ≡ x^k} e^{2πiac/q}|²` (5.5), `= |q^{−1}∑_{b=0}^{⌊(q−k−1)/r⌋} e^{2πi(br+k)c/q}|²`
(5.6), `= |q^{−1}∑_{b=0}^{⌊(q−k−1)/r⌋} e^{2πib{rc}_q/q}|²` (5.7). -/
def ExactProb : Prop :=
  ∀ (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ), InSetting ℓ L N x b →
    ∀ (c : Qubits L) (k : ℕ), k < ord (toNat N) x →
      outcomeProb ℓ L N x b c (bits ℓ (x ^ k % toNat N)) =
          ‖((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ a ∈ (Finset.range (2 ^ L)).filter
            (fun a => x ^ a ≡ x ^ k [MOD toNat N]), ePhase (2 ^ L) ((a * toNat c : ℕ) : ℤ)‖ ^ 2 ∧
      outcomeProb ℓ L N x b c (bits ℓ (x ^ k % toNat N)) =
          ‖((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range ((2 ^ L - k - 1) / ord (toNat N) x + 1),
            ePhase (2 ^ L) (((j * ord (toNat N) x + k) * toNat c : ℕ) : ℤ)‖ ^ 2 ∧
      outcomeProb ℓ L N x b c (bits ℓ (x ^ k % toNat N)) =
          ‖((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range ((2 ^ L - k - 1) / ord (toNat N) x + 1),
            ePhase (2 ^ L) (j * symRes (2 ^ L) ((ord (toNat N) x * toNat c : ℕ) : ℤ))‖ ^ 2

/-- **(5.11)–(5.13).** For `0 < r < q`: `|{rc}_q| ≤ r/2` (5.11) exactly when `|rc − dq| ≤ r/2` for
some `d` (5.12); and (5.12) gives `|c/q − d/r| ≤ 1/2q` (5.13). -/
def Closeness : Prop :=
  ∀ (q r : ℕ), 0 < r → r < q → ∀ c : ℕ,
    (|symRes q ((r * c : ℕ) : ℤ)| * 2 ≤ r ↔ ∃ d : ℤ, |((r * c : ℕ) : ℤ) - d * q| * 2 ≤ r) ∧
    ∀ d : ℤ, |((r * c : ℕ) : ℤ) - d * q| * 2 ≤ r → |(c : ℝ) / q - d / r| ≤ 1 / (2 * q)

/-- **"Because `q > n²`, there is at most one fraction `d/r` with `r < n` that satisfies the above
inequality."** For `q ≥ n²`, two fractions with denominators `< n` within `1/2q` of `c/q` are
equal. -/
def Unique : Prop :=
  ∀ (n q : ℕ), n ^ 2 ≤ q → ∀ (c : ℕ) (p p' : ℚ), p.den < n → p'.den < n →
    |(c : ℝ) / q - p| ≤ 1 / (2 * q) → |(c : ℝ) / q - p'| ≤ 1 / (2 * q) → p = p'

/-- **The continued-fraction expansion of `c/q` finds `d/r`** (Shor: "a continued fraction expansion
of `c/q`, which finds all the best approximations"; Hardy–Wright Ch. X): for `q ≥ n²`, a fraction
with denominator `< n` within `1/2q` of `c/q` is a convergent of `c/q` (Legendre's theorem,
Mathlib's `Real.exists_rat_eq_convergent`). -/
def Convergent : Prop :=
  ∀ (n q : ℕ), n ^ 2 ≤ q → ∀ (c : ℕ) (p : ℚ), p.den < n → |(c : ℝ) / q - p| ≤ 1 / (2 * q) →
    ∃ i, p = Real.convergent ((c : ℝ) / q) i

/-- **"If `d` happens to be relatively prime to `r`, this will give us `r`."** -/
def Candidate : Prop :=
  ∀ (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ), InSetting ℓ L N x b →
    ∀ c d : ℕ, |((ord (toNat N) x * c : ℕ) : ℤ) - (d : ℤ) * 2 ^ L| * 2 ≤ ord (toNat N) x →
      Nat.Coprime d (ord (toNat N) x) → cand (toNat N) (2 ^ L) c = ord (toNat N) x

/-- **The order and the check of a candidate**: `1 ≤ r < n`, `x^r ≡ 1 (mod n)`, and every `r'`
with `x^{r'} ≡ 1 (mod n)` is a multiple of `r` (so a checked candidate is never smaller than
`r`). -/
def Checked : Prop :=
  ∀ (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ), InSetting ℓ L N x b →
    0 < ord (toNat N) x ∧ ord (toNat N) x < toNat N ∧ x ^ ord (toNat N) x ≡ 1 [MOD toNat N] ∧
      ∀ r' : ℕ, x ^ r' ≡ 1 [MOD toNat N] → ord (toNat N) x ∣ r'

/-- **The bounds "for sufficiently large `n`"**, with the threshold `N₀` chosen first:
* each `|c, x^k (mod n)⟩` with `|{rc}_q| ≤ r/2` appears with probability at least `1/3r²`;
* one run's candidate is `r` with probability at least `φ(r)/3r` ("we obtain `r` with probability at
  least `φ(r)/3r`");
* `K` independent runs output `r` with probability at least `1 − (1 − φ(r)/3r)^K`. -/
def LargeN : Prop :=
  ∃ N₀ : ℕ, ∀ (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ), InSetting ℓ L N x b → N₀ ≤ toNat N →
    (∀ (c : Qubits L) (k : ℕ), k < ord (toNat N) x →
        |symRes (2 ^ L) ((ord (toNat N) x * toNat c : ℕ) : ℤ)| * 2 ≤ ord (toNat N) x →
        1 / (3 * (ord (toNat N) x : ℝ) ^ 2) ≤
          outcomeProb ℓ L N x b c (bits ℓ (x ^ k % toNat N))) ∧
    (Nat.totient (ord (toNat N) x) : ℝ) / (3 * ord (toNat N) x) ≤ successProb ℓ L N x b ∧
    ∀ K : ℕ, 1 - (1 - (Nat.totient (ord (toNat N) x) : ℝ) / (3 * ord (toNat N) x)) ^ K ≤
      runsProb ℓ L N x b K (fun ω => output (toNat N) (2 ^ L) x ω = ord (toNat N) x)

/-- **The cost of one run**, from the circuit itself: `L` Hadamards, MODEXP's `modExpZero` and QFT's
`L + L(L−1)/2 + ⌊L/2⌋` gates, on MODEXP's `L + 5ℓ + 2` wires; every gate is a Hadamard, a SWAP, a
controlled phase, or one of MODEXP's NOT, CNOT and Toffoli gates. -/
def Cost : Prop :=
  ∀ (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ),
    Circuit.size (program ℓ L N x b) =
        L + Circuit.size (modExpZero ℓ L N x b) + (L + L * (L - 1) / 2 + L / 2) ∧
      Wires L ℓ = L + 5 * ℓ + 2 ∧
      ∀ i ∈ program ℓ L N x b, QFT.isH i.gate = true ∨ QFT.isSWAP i.gate = true ∨
        (QFT.ctrlPhaseAngle i.gate).isSome = true ∨ ARITH.InGateSet i

/-- The statement of item `ORDERFIND`. -/
def Statement : Prop :=
  FinalState ∧ ExactProb ∧ Closeness ∧ Unique ∧ Convergent ∧ Candidate ∧ Checked ∧ LargeN ∧ Cost

end

end QCertBench.ORDERFIND
