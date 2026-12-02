import QCertBench.QFT.Defs

/-!
# DLOG: Shor's discrete-logarithm algorithm (definitions)

Item `DLOG` (`items/DLOG/ITEM.md`), library block `dlog`, the target of family `DLOG`. This file only
defines; it states and proves nothing. `QCertBench.DLOG.Statement` states the item's claims.

## Source

P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
quantum computer*, arXiv:quant-ph/9508027v2 (library source `Shor`), **§6**, Eqs. (6.1)–(6.20),
pp. 19–23. Checked against the rendered pages on 2026-11-10.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Setting** (§6): a prime `p`, a generator `g` of `(ℤ/p)^×` (`orderOf g = p − 1`), the input
  `x ≡ g^r` with `0 ≤ r < p − 1`, and `q = 2^m` with `p < q < 2p`.
* **Registers.** Three registers of item CIRCUIT: `m` qubits for `a` (later `c`), `m` qubits for `b`
  (later `d`), `k` qubits for the residue `y` (`p ≤ 2^k`); a value `v` is the label `lab n v` with
  `toNat = v mod 2^n`.
* **The algorithm from (6.1).** `state61` is (6.1): the uniform superposition over `a, b < p − 1`
  with `g^a x^{−b} mod p` in the third register. Shor gives no method for the uniform superposition
  over `p − 1` values ("we put …"), and the modular exponentiations are item MODEXP's; the item
  starts from the state they produce.
* **The Fourier transform `A_q`** on each exponent register is item QFT's `qftOp m`
  (`|a⟩ ↦ q^{−1/2} ∑_c e^{2πiac/q}|c⟩`), on both registers at once (`fourier2`); `state63` is (6.3).
* **Observing the state** is item CIRCUIT's measurement of all wires in the computational basis
  (`measAll`, `prob`).
* **`{z}_q`** is the residue of `z` modulo `q` in `(−q/2, q/2]` (`braceq`); `T` (6.8), `V` (6.9),
  "good" ((6.10) and (6.11)) and `c'` (6.19) are as printed, over the reals.
-/

namespace QCertBench.DLOG

open Matrix QCertBench.CIRCUIT QCertBench.QFT Complex
open scoped Kronecker

noncomputable section

/-! ## Registers -/

/-- The label of `v mod 2^n` on `n` qubits (item QFT's `labelEquiv`: first wire most significant). -/
def lab (n v : ℕ) : Qubits n :=
  (labelEquiv n).symm ⟨v % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- The basis label `|a, b, y⟩` of the three registers. -/
def lab3 (m k a b y : ℕ) : Qubits (m + m + k) :=
  Fin.append (Fin.append (lab m a) (lab m b)) (lab k y)

/-- `g^a x^{−b} mod p`. -/
def gxPow (p g x a b : ℕ) : ℕ :=
  (((g : ZMod p) ^ a) * ((x : ZMod p)⁻¹) ^ b).val

/-! ## The algorithm -/

/-- **(6.1)**: `(1/(p−1)) ∑_{a=0}^{p−2} ∑_{b=0}^{p−2} |a, b, g^a x^{−b} mod p⟩`. -/
def state61 (p g x m k : ℕ) : State (m + m + k) :=
  (((p - 1 : ℕ) : ℂ))⁻¹ •
    ∑ a ∈ Finset.range (p - 1), ∑ b ∈ Finset.range (p - 1), ket (lab3 m k a b (gxPow p g x a b))

/-- `A_q ⊗ A_q ⊗ I`: item QFT's `qftOp m` on each exponent register, the identity on the third. -/
def fourier2 (m k : ℕ) : Op (m + m + k) :=
  reindex (Fin.appendEquiv (m + m) k) (Fin.appendEquiv (m + m) k)
    (reindex (Fin.appendEquiv m m) (Fin.appendEquiv m m) (qftOp m ⊗ₖ qftOp m) ⊗ₖ (1 : Op k))

/-- **(6.3)**: the state after the two Fourier transforms. -/
def state63 (p g x m k : ℕ) : State (m + m + k) :=
  act (fourier2 m k) (state61 p g x m k)

/-- Observing all registers: item CIRCUIT's measurement of every wire. -/
def measAll (n : ℕ) : Qubits n → (State n →L[ℂ] State n) :=
  measProj (Function.Embedding.refl (Fin n))

/-! ## The analysis -/

/-- `{z}_q`: the residue of `z` modulo `q` in `(−q/2, q/2]`. -/
def braceq (q z : ℝ) : ℝ :=
  z - q * ⌈z / q - 1 / 2⌉

/-- **(6.8)**: `T = rc + d − (r/(p−1)) {c(p−1)}_q`. -/
def tVal (p q r c d : ℕ) : ℝ :=
  (r : ℝ) * c + d - (r : ℝ) / ((p : ℝ) - 1) * braceq q ((c : ℝ) * ((p : ℝ) - 1))

/-- **(6.9)**: `V = (br/(p−1) − ⌊(br + k)/(p−1)⌋) {c(p−1)}_q`. -/
def vVal (p q r c b j : ℕ) : ℝ :=
  ((b : ℝ) * r / ((p : ℝ) - 1) - ⌊((b * r + j : ℕ) : ℝ) / ((p : ℝ) - 1)⌋) *
    braceq q ((c : ℝ) * ((p : ℝ) - 1))

/-- **"Good"**: (6.10) `|{T}_q| ≤ 1/2` and (6.11) `|{c(p−1)}_q| ≤ q/12`. -/
def IsGood (p q r c d : ℕ) : Prop :=
  |braceq q (tVal p q r c d)| ≤ 1 / 2 ∧ |braceq q ((c : ℝ) * ((p : ℝ) - 1))| ≤ (q : ℝ) / 12

/-- **(6.19)**: `c' = (c(p−1) − {c(p−1)}_q)/q`, an integer: `⌈c(p−1)/q − 1/2⌉`. -/
def cPrime (p q c : ℕ) : ℤ :=
  ⌈(c : ℝ) * ((p : ℝ) - 1) / q - 1 / 2⌉

/-- The phase `e^{2πiz/q}`. -/
def ephase (q : ℕ) (z : ℝ) : ℂ :=
  cexp (2 * Real.pi * I * z / q)

end

end QCertBench.DLOG
