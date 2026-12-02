import QCertBench.AQFT.Defs

/-!
# AQFT: Coppersmith's approximate Fourier transform (statement)

Item `AQFT` (`items/AQFT/ITEM.md`), library block `aqft`. The definitions are in
`QCertBench.AQFT.Defs`, whose header records the conventions; the circuit and `F_{2^n}` are item
QFT's (accepted 2026-10-28), the circuit model CIRCUIT's (accepted 2026-10-28). This file states;
it proves nothing. `QCertBench.AQFT.Main` states `statement : Statement`, which step 3 proves.

## Target: what the sources prove

D. Coppersmith, arXiv:quant-ph/0201067v1 (`Cop`), printed pp. 2–4 (PDF pp. 3–5), and A. Barenco,
A. Ekert, K.-A. Suominen, P. Törmä, arXiv:quant-ph/9601018v1 (`BEST`), §2 Eq. (5) (p. 3) and §3
(p. 4) with Figure 2 (p. 13). Formulas were checked against rendered pages on 2026-11-09.

* `Construction`: Cop p. 4, "For our approximate AFFT, we simply delete those matrices `Q_JK` with
  `K ≥ J + m`"; BEST Fig. 2 (`m = 2`: only the phases between neighbouring qubits are kept).
* `Unitary`: Cop p. 4, "So the AFFT is again unitary".
* `Formula`: Cop p. 2, `(AFFT_m)`: the circuit computes Coppersmith's matrix.
* `Extremes`: Cop p. 2, "When `m = 1` this is the Hadamard transform (suitably indexed); when
  `m = L` it becomes the ordinary Fourier transform"; with the Hadamard transform as Cop prints it,
  `Y_c = (1/√2^L) ∑_a X_a (−1)^{∑_j a_j c_{L-1-j}}`, and BEST p. 3.
* `Entrywise`: Cop pp. 2–3, "The argument of 'exp' in AFFT differs from that of FFT by
  `(2πi/2^L) ∑_{j+k<L-m} a_j c_k 2^{j+k}`. The magnitude of this difference is bounded by
  `(2π/2^L) L 2^{L-m} = 2πL2^{-m}` … So the matrix entries of AFFT differ from those of FFT by a
  multiplicative factor of `exp(iε)` where `|ε| ≤ 2πL2^{-m}`"; BEST p. 4, "`|ε| ≤ 2πL/2^m`".
* `Counts`: BEST p. 4, "we need `L` operations `A`, and `(2L − m)(m − 1)/2` operations `B`" for
  `1 ≤ m ≤ L`; Cop p. 4, "It requires about `Lm` two-bit operations"; with item QFT's `⌊n/2⌋`
  SWAPs, and the gates restricted to `H`, SWAP and controlled `R_{π/2^d}` with `d < m`.

## Model (see `ITEM.md`)

* Gate counts are in item QFT's abstract `H` / controlled-phase / SWAP model (library issue QI4):
  `Circuit.size` counts each instruction, a SWAP is one gate.
* The operator of a circuit is CIRCUIT's `Circuit.eval` with the gate matrices `Gate.mat`.

## Not in this target (see `ITEM.md`)

* The block's operator-norm sentences (`‖I − CP_d‖ = |e^{iπ/2^d} − 1| ≤ π/2^d`,
  `‖F̃ − F‖ ≤ π ∑_{d=m}^{n-1} (n−d)2^{-d} ≤ 2πn2^{-m}`) and the cost `m = O(log(n/ε))`,
  `O(n log(n/ε))` gates: no source proves them (de Wolf Ch. 4 Exercise 4; Cleve–Watrous p. 2
  attributes them to Coppersmith, whose bound is the entrywise one above). They are frozen in
  `QCertBench.AQFT.Derived` and proved there as the item's derivation, not counted (rule 5).
* Coppersmith's field remark (`AFFT` is defined over `Q(ω_{2^m})`), his rearrangement with
  measurements inside Shor's algorithm, and BEST's success probability (13) and decoherence study.
-/

namespace QCertBench.AQFT

open QCertBench.CIRCUIT QCertBench.QFT Matrix

noncomputable section

/-- **Cop p. 4; BEST Fig. 2.** The approximate circuit is item QFT's circuit with exactly the
controlled phases between qubits at distance `d ≥ m` deleted: in wire `t`'s pass, the controlled
`R_{j+2}` on wire `t` with control wire `t + 1 + j` (distance `d = j + 1`, phase `π/2^d`) stays
exactly when `j + 1 < m`; every Hadamard and every SWAP stays. -/
def Construction : Prop :=
  ∀ n m : ℕ,
    aqftCircuit n m =
      (List.finRange n).flatMap (fun t : Fin n =>
        hInstr t :: ((List.finRange (n - 1 - (t : ℕ))).filter
          (fun j : Fin (n - 1 - (t : ℕ)) => decide ((j : ℕ) + 1 < m))).map (crInstr t)) ++
      reversal n

/-- **Cop p. 4**: "So the AFFT is again unitary." -/
def Unitary : Prop :=
  ∀ n m : ℕ, Circuit.eval (fun _ g => g.mat) (aqftCircuit n m) ∈ unitaryGroup (Qubits n) ℂ

/-- **Cop p. 2, `(AFFT_m)`; BEST §2 Eq. (5).** For `m ≥ 1` the approximate circuit computes
Coppersmith's matrix: entry `(c, a)` is `(1/√2^n) exp((2πi/2^n) ∑_{n-m ≤ j+k ≤ n-1} a_j c_k
2^{j+k})`. -/
def Formula : Prop :=
  ∀ n m : ℕ, 1 ≤ m → Circuit.eval (fun _ g => g.mat) (aqftCircuit n m) = afftOp n m

/-- **Cop p. 2; BEST p. 3.** For `m = 1`, `AFFT_m` is the Hadamard transform with the output
indexing reversed, `Y_c = (1/√2^n) ∑_a X_a (−1)^{∑_j a_j c_{n-1-j}}`; for `m ≥ n` nothing is
deleted, the circuit is item QFT's and `AFFT_m` is `F_{2^n}`. -/
def Extremes : Prop :=
  (∀ (n : ℕ) (c a : Qubits n),
    afftOp n 1 c a =
      ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * (-1) ^ (∑ j : Fin n, bit a j * bit c (Fin.rev j))) ∧
  ∀ n m : ℕ, n ≤ m → aqftCircuit n m = qftCircuit n ∧ afftOp n m = qftOp n

/-- **Cop pp. 2–3; BEST p. 4.** For `m ≥ 1`, each entry of the approximate circuit's matrix is the
entry of `F_{2^n}` times `exp(iε)` with `ε = −(2π/2^n) ∑_{j+k<n-m} a_j c_k 2^{j+k}`, and
`|ε| ≤ 2πn2^{-m}`. -/
def Entrywise : Prop :=
  ∀ n m : ℕ, 1 ≤ m → ∀ c a : Qubits n,
    Circuit.eval (fun _ g => g.mat) (aqftCircuit n m) c a =
        qftOp n c a *
          Complex.exp ((-(2 * Real.pi * (lowSum n m a c : ℝ) / 2 ^ n) : ℝ) * Complex.I) ∧
      |(-(2 * Real.pi * (lowSum n m a c : ℝ) / 2 ^ n) : ℝ)| ≤ 2 * Real.pi * n / 2 ^ m

/-- **BEST p. 4; Cop p. 4; item QFT's model.** Every gate of the approximate circuit is a
Hadamard, a SWAP, or a controlled phase `π/2^d` between qubits at distance `1 ≤ d < m`; there are
`n` Hadamards and `⌊n/2⌋` SWAPs; at most `nm` controlled phases ("about `Lm` two-bit
operations"); and for `1 ≤ m ≤ n` exactly `(2n − m)(m − 1)/2` controlled phases (BEST's count) and
`n + (2n − m)(m − 1)/2 + ⌊n/2⌋` gates in all. -/
def Counts : Prop :=
  ∀ n m : ℕ,
    (∀ i ∈ aqftCircuit n m, isH i.gate = true ∨ isSWAP i.gate = true ∨
      ∃ d : ℕ, 1 ≤ d ∧ d < m ∧ d < n ∧ ctrlPhaseAngle i.gate = some (Real.pi / 2 ^ d)) ∧
    Circuit.count (fun _ g => isH g) (aqftCircuit n m) = n ∧
    Circuit.count (fun _ g => isSWAP g) (aqftCircuit n m) = n / 2 ∧
    Circuit.count (fun _ g => (ctrlPhaseAngle g).isSome) (aqftCircuit n m) ≤ n * m ∧
    (1 ≤ m → m ≤ n →
      Circuit.count (fun _ g => (ctrlPhaseAngle g).isSome) (aqftCircuit n m) =
          (2 * n - m) * (m - 1) / 2 ∧
        Circuit.size (aqftCircuit n m) = n + (2 * n - m) * (m - 1) / 2 + n / 2)

/-- The statement of item `AQFT`: what Coppersmith and Barenco et al. prove about the approximate
QFT. -/
def Statement : Prop :=
  Construction ∧ Unitary ∧ Formula ∧ Extremes ∧ Entrywise ∧ Counts

end

end QCertBench.AQFT
