import QCertBench.QFT.Defs

/-!
# AQFT: the approximate quantum Fourier transform (definitions)

Item `AQFT` (`items/AQFT/ITEM.md`), library block `aqft`. This file only defines; it states and
proves nothing. `QCertBench.AQFT.Statement` states the item's claims about these definitions and
`QCertBench.AQFT.Derived` the block's claims that no source proves. Both are frozen with this file.

## Sources

* D. Coppersmith, *An approximate Fourier transform useful in quantum factoring*, IBM RC 19642
  (1994), arXiv:quant-ph/0201067v1 (library source `Cop`), printed pp. 2–4 (PDF pp. 3–5):
  `(AFFT_m)`, its error, and "we simply delete those matrices `Q_JK` with `K ≥ J + m`".
* A. Barenco, A. Ekert, K.-A. Suominen, P. Törmä, arXiv:quant-ph/9601018v1 (`BEST`), §2 Eq. (5)
  and §3 (p. 4), Figure 2 (p. 13): the AQFT of degree `m` and its gate counts.

## Conventions (each is a reading choice listed in `ITEM.md`)

* **The circuit is QFT's.** `aqftCircuit n m` is item QFT's accepted gate list `qftCircuit n`
  (de Wolf §4.5: for each wire `t`, `H` and then `R_s` controlled by wire `t + s - 1`; then the
  `⌊n/2⌋` SWAPs) with the small rotations deleted. Nothing about the QFT is redefined.
* **What is deleted.** A controlled phase `ctrl (phase φ)` is deleted when `φ ≤ π/2^m`. In QFT's
  circuit the gate `R_s` on wire `t` controlled by wire `t + s - 1` acts between qubits at distance
  `d = s - 1` with phase `2π/2^s = π/2^d`, so it is kept exactly when `d < m`: Coppersmith's "delete
  those matrices `Q_JK` with `K ≥ J + m`" (its phase is `ω^{2^{L-1-K+J}} = e^{iπ/2^{K-J}}`) and the
  block's "keep only the controlled phases between qubits at distance `d < m` (phase `π/2^d`)".
  `Statement.Construction` states the resulting gate list explicitly.
* **Coppersmith's bit indexing.** Coppersmith writes `a = ∑_{i=0}^{L-1} a_i 2^i`. For a label `x`
  of CIRCUIT's `n`-qubit register (first wire most significant, `toNat x = ∑_ℓ x_ℓ 2^{n-1-ℓ}`), the
  bit of weight `2^j` is the bit of wire `n - 1 - j`: `bit x j = x (Fin.rev j)`.
* **`AFFT_m` as a matrix.** Coppersmith's `Y_c = (1/√2^L) ∑_a X_a exp((2πi/2^L)
  ∑_{0≤j,k≤L-1; L-m≤j+k≤L-1} a_j c_k 2^{j+k})` is the operator `afftOp n m` with entry `(c, a)`
  (output label `c`, input label `a`, as `Y = (AFFT_m) X`). The exponent sum is the natural number
  `afftSum n m a c`; the sum over the deleted terms `j + k < L - m` is `lowSum n m a c`.
-/

namespace QCertBench.AQFT

open QCertBench.CIRCUIT QCertBench.QFT

noncomputable section

/-! ## The circuit -/

/-- Whether the instruction `i` stays in the approximate circuit with cutoff `m`: every instruction
does, except a controlled phase `ctrl (phase φ)` with `φ ≤ π/2^m` (a "small rotation"). -/
def keep (m : ℕ) {n : ℕ} (i : Instr Gate n) : Bool :=
  match ctrlPhaseAngle i.gate with
  | some φ => decide (Real.pi / 2 ^ m < φ)
  | none => true

/-- The approximate QFT circuit on `n` qubits with cutoff `m` (Coppersmith's `AFFT_m`, BEST's
"AQFT of degree `m`"): item QFT's circuit `qftCircuit n` with the controlled phases of phase at most
`π/2^m` deleted, which are those between qubits at distance `d ≥ m`. -/
def aqftCircuit (n m : ℕ) : Circuit Gate n :=
  (qftCircuit n).filter (keep m)

/-! ## Coppersmith's `AFFT_m` -/

/-- Coppersmith's bit `x_j` of the label `x`, the bit of weight `2^j`: the bit of wire `n - 1 - j`
(CIRCUIT's first wire is the most significant). -/
def bit {n : ℕ} (x : Qubits n) (j : Fin n) : ℕ :=
  (x (Fin.rev j) : ℕ)

/-- Coppersmith's exponent sum of `(AFFT_m)`: `∑_{0 ≤ j,k ≤ n-1; n-m ≤ j+k ≤ n-1} a_j c_k 2^{j+k}`
for the input label `a` and the output label `c`. -/
def afftSum (n m : ℕ) (a c : Qubits n) : ℕ :=
  ∑ j : Fin n, ∑ k : Fin n,
    if n - m ≤ (j : ℕ) + k ∧ (j : ℕ) + k ≤ n - 1 then bit a j * bit c k * 2 ^ ((j : ℕ) + k) else 0

/-- The sum over the terms that `AFFT_m` leaves out, `∑_{j+k < n-m} a_j c_k 2^{j+k}`: Coppersmith's
"The argument of 'exp' in AFFT differs from that of FFT by `(2πi/2^L) ∑_{j+k<L-m} a_j c_k 2^{j+k}`". -/
def lowSum (n m : ℕ) (a c : Qubits n) : ℕ :=
  ∑ j : Fin n, ∑ k : Fin n,
    if (j : ℕ) + k < n - m then bit a j * bit c k * 2 ^ ((j : ℕ) + k) else 0

/-- Coppersmith's `(AFFT_m)` as an `n`-qubit operator: entry `(c, a)` is
`(1/√2^n) exp((2πi/2^n) ∑_{n-m ≤ j+k ≤ n-1} a_j c_k 2^{j+k})`. -/
def afftOp (n m : ℕ) : Op n :=
  Matrix.of fun c a =>
    ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (afftSum n m a c : ℂ) / 2 ^ n)

end

end QCertBench.AQFT
