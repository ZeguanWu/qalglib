import QCertBench.MODEXP.Statement
import QCertBench.QFT.Defs

/-!
# ORDERFIND: quantum order finding (model)

Item `ORDERFIND` (`items/ORDERFIND/ITEM.md`), library block `orderfind` (family SHOR). This file
only defines; `QCertBench.ORDERFIND.Statement` states the claims. Both files are frozen.

## Source

P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
quantum computer*, arXiv:quant-ph/9508027**v2** (library source `Shor`), §5, pp. 16–19: the order
`r` of `x` modulo `n`; `q = 2^L` with `n² ≤ q < 2n²`; (5.1) the uniform superposition; (5.2)
`x^a (mod n)` in the second register (§3); (5.3)–(5.4) the Fourier transform `A_q` with entry
`q^{−1/2} exp(2πiac/q)`; observing `|c, x^k (mod n)⟩` with probability (5.5)–(5.7); (5.11)–(5.13);
rounding `c/q` to the nearest fraction with denominator smaller than `n` by continued fractions;
the count of `rφ(r)` good states and the success probability `φ(r)/3r`; repetition. Nielsen–Chuang
§5.3.1 (book pp. 226–232) is a second reading only (it is phase estimation with `t` qubits).

## Model (each point is a reading choice in `ITEM.md`)

* **Registers and the program** are item MODEXP's layout `Wires L ℓ` (accepted): the first register
  is MODEXP's exponent register `x` (`L` qubits, `q = 2^L`), the second is its result register `r`
  (`ℓ` qubits), and the workspace registers start and end in `|0⟩`. The modulus `n` is the value of
  a label `N : Qubits ℓ`; the inverse `b` of `x` modulo `n` (`x b ≡ 1`) is MODEXP's classical
  parameter. Values are item CIRCUIT's `toNat` (first wire most significant).
* **The program** (`program`) is one item CIRCUIT circuit: `L` Hadamards on the first register
  ((5.1): "putting each bit in the first register into the superposition"), MODEXP's
  `modExpZero ℓ L N x b` ((5.2)), and item QFT's `qftCircuit L` placed on the first register
  ((5.3)), whose operator is `F_{2^L}` with entry `q^{−1/2} e^{2πiac/q}`, Shor's `A_q`.
* **Observation.** Shor observes both registers ("for clarity we will assume that we observe both
  `|c⟩` and `|x^a (mod n)⟩`"): CIRCUIT's computational-basis measurement of the first `L + ℓ`
  wires (`outW`), outcome `Fin.append c y` (`outcomeProb`).
* **The candidate** (`cand`): "rounding `c/q` to the nearest fraction having a denominator smaller
  than `n`". When a fraction `p` with `den p < n` lies within `1/2q` of `c/q` (the case the source
  analyses; it is then unique), the candidate is `den p`; otherwise there is none (`0`).
* **The order** is `orderOf (x : ZMod n)`, the least `r ≥ 1` with `x^r ≡ 1 (mod n)`.
* **Repetition** (`runsProb`, `output`): `K` independent runs; each run's candidate `r'` is checked
  by `x^{r'} ≡ 1 (mod n)`, and the output is the smallest checked candidate (`0` if none).
* **Cost**: the gate count of `program` (CIRCUIT's `Circuit.size`, one per instruction) per run.
-/

namespace QCertBench.ORDERFIND

open QCertBench.CIRCUIT QCertBench.MODEXP

noncomputable section

/-! ## Registers -/

/-- The measured wires: the first register and the result register, the first `L + ℓ` wires of
MODEXP's layout. -/
def outW (L ℓ : ℕ) : Fin (L + ℓ) ↪ Fin (Wires L ℓ) :=
  (Fin.castAddEmb (ℓ + 1)).trans ((Fin.castAddEmb ℓ).trans ((Fin.castAddEmb ℓ).trans
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb ℓ))))

/-- The first register: the first `L` wires (MODEXP's register `x`). -/
def firstW (L ℓ : ℕ) : Fin L ↪ Fin (Wires L ℓ) :=
  (Fin.castAddEmb ℓ).trans (outW L ℓ)

/-- The `ℓ`-qubit label of `v mod 2^ℓ` (CIRCUIT's `toNat` is its inverse below `2^ℓ`). -/
def bits (ℓ v : ℕ) : Qubits ℓ :=
  (QFT.labelEquiv ℓ).symm ⟨v % 2 ^ ℓ, Nat.mod_lt _ (by positivity)⟩

/-! ## The program -/

/-- A Hadamard on each wire of an `L`-qubit register. -/
def hLayer (L : ℕ) : Circuit Gate L :=
  (List.finRange L).map QFT.hInstr

/-- **The order-finding circuit** (Shor §5, (5.1)–(5.3)): Hadamards on the first register, MODEXP's
`|a⟩|0⟩ ↦ |a⟩|x^a mod n⟩`, then the QFT on the first register. -/
def program (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ) : Circuit Gate (Wires L ℓ) :=
  Circuit.mapWires (firstW L ℓ) (hLayer L) ++ modExpZero ℓ L N x b ++
    Circuit.mapWires (firstW L ℓ) (QFT.qftCircuit L)

/-- The state after the circuit, from `|0⟩` on every wire. -/
def finalState (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ) : State (Wires L ℓ) :=
  act (Circuit.eval (fun _ g => g.mat) (program ℓ L N x b)) (ket 0)

/-- The probability of observing `c` in the first register and `y` in the second. -/
def outcomeProb (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ) (c : Qubits L) (y : Qubits ℓ) : ℝ :=
  prob (measProj (outW L ℓ)) (finalState ℓ L N x b) (Fin.append c y)

/-! ## Number theory -/

/-- The order of `x` modulo `n`: the least `r ≥ 1` with `x^r ≡ 1 (mod n)` (for `x` coprime to
`n`). -/
def ord (n x : ℕ) : ℕ :=
  orderOf (x : ZMod n)

/-- Shor's `{v}_q`: the residue of `v` modulo `q` in `(−q/2, q/2]`. -/
def symRes (q : ℕ) (v : ℤ) : ℤ :=
  if 2 * (v % q) ≤ q then v % q else v % q - q

/-- The candidate from an observed `c` (Shor: "rounding `c/q` to the nearest fraction having a
denominator smaller than `n`"): the denominator of a fraction `p` with `den p < n` within `1/2q` of
`c/q`, if there is one (then it is unique); otherwise `0`. -/
def cand (n q c : ℕ) : ℕ :=
  open Classical in
  if h : ∃ p : ℚ, p.den < n ∧ |(c : ℝ) / q - p| ≤ 1 / (2 * q) then (Classical.choose h).den
  else 0

/-! ## One run and repeated runs -/

/-- The probability that one run's candidate is `r`. -/
def successProb (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ) : ℝ :=
  ∑ c : Qubits L, ∑ y : Qubits ℓ,
    if cand (toNat N) (2 ^ L) (toNat c) = ord (toNat N) x then outcomeProb ℓ L N x b c y else 0

/-- `K` independent runs: the probability of an event on the `K` outcomes. -/
def runsProb (ℓ L : ℕ) (N : Qubits ℓ) (x b : ℕ) (K : ℕ)
    (E : (Fin K → Qubits L × Qubits ℓ) → Prop) [DecidablePred E] : ℝ :=
  ∑ ω : Fin K → Qubits L × Qubits ℓ,
    if E ω then ∏ i, outcomeProb ℓ L N x b (ω i).1 (ω i).2 else 0

/-- The checked candidates of `K` runs: the candidates `r' ≥ 1` with `x^{r'} ≡ 1 (mod n)`. -/
def checked (n q x : ℕ) {L ℓ K : ℕ} (ω : Fin K → Qubits L × Qubits ℓ) : Finset ℕ :=
  (Finset.univ.image fun i => cand n q (toNat (ω i).1)).filter fun r' => 0 < r' ∧ x ^ r' ≡ 1 [MOD n]

/-- The output of `K` runs: the smallest checked candidate, `0` if there is none. -/
def output (n q x : ℕ) {L ℓ K : ℕ} (ω : Fin K → Qubits L × Qubits ℓ) : ℕ :=
  if h : (checked n q x ω).Nonempty then (checked n q x ω).min' h else 0

end

end QCertBench.ORDERFIND
