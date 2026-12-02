import QCertBench.KITAEVMBQC.Model
import QCertBench.KITAEVCHAIN.Framework

/-!
# KITAEVCHAIN: the composite gates of Eqs. (S33)–(S36) (definitions)

Item `KITAEVCHAIN` (`items/KITAEVCHAIN/ITEM.md`), library block `kitaevmbqc`, second part. This file
defines the composite gates of LQRSS22 SM Eqs. (S34)–(S36) on `N` qubits; the framework is in
`QCertBench.KITAEVCHAIN.Framework`, the claims in `QCertBench.KITAEVCHAIN.Statement`. Every definition
below is part of the frozen statement.

## Source

S. Lee, J. Qin, R. Raussendorf, E. Sela, V. W. Scarola, *Measurement-based time evolution for quantum
simulation of fermionic systems*, arXiv:2110.14642v2 (library source `LQRSS22`), SM §III.A, Eqs. (S30)–
(S36), SM pp. 6–7 (PDF pp. 13–14). Formulas checked against rendered PDF pages on 2026-11-16 (PDF
pp. 13–16).

## Model (each point is a reading choice listed in `ITEM.md`)

* The paper's qubit `j` (`j = 1, …, N`) is wire `j − 1` (item KITAEVMBQC's convention). A one-qubit gate
  on wire `i` is item JORDANWIGNER's `onWire` (`onW`, the identity when `i ≥ N`, so that the gates are
  defined for every `N`); `R_zz^{(j,j+1)}(θ)` is JORDANWIGNER's `pauliRot` of `σ_z^{(j)} σ_z^{(j+1)}` (`rzzW`).
  `R_x`, `R_z` are item EXACTUNIV's `rxMat`, `rzMat`; `α, β, γ` are item KITAEVMBQC's `αE, βE, γE`
  (`−α = β = γ = π/2`).
* Every product is written in the printed order, the leftmost factor acting last.
* `R_x^{(j)}(−α) R_z^{(j)}(−β) R_x^{(j)}(−γ)` is `legOut` and `R_x^{(j)}(2g_μ φ_M + γ) R_z^{(j)}(β) R_x^{(j)}(α)` is
  `legIn` (the two Euler legs of qubit `j` in Figs. S3–S4).
* `W_g^{(1)}`, `V_g^{(j)}`, `W̃_g^{(N−1)}` are (S34), (S35), (S36) (`wGate`, `vGate`, `wtGate`).
* **The product `∏_{j=2}^{N−2} V_g^{(j)}` of (S33)** is read in the time order `V_g^{(N−2)} ⋯ V_g^{(2)}`: `V_g^{(2)}`
  acts first, right after `W_g^{(1)}`, as the panels of Fig. S4 are combined "from the left top to the
  right bottom" (`vChain`). The other order is false for `N ≥ 5` (issue MBS-17).
-/

namespace QCertBench.KITAEVCHAIN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV QCertBench.JORDANWIGNER
  QCertBench.KITAEVMBQC

noncomputable section

/-- **A one-qubit gate on wire `i`** of `N` (the paper's qubit `i + 1`): item JORDANWIGNER's `onWire`, and
the identity when `i ≥ N`. -/
def onW (N i : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Op N :=
  if h : i < N then onWire ⟨i, h⟩ A else 1

/-- **`R_zz^{(i,i+1)}(θ)`** on the wires `i, i + 1` of `N` (the paper's qubits `i + 1, i + 2`): item
JORDANWIGNER's `pauliRot` of `σ_z^{(i)} σ_z^{(i+1)}`, and the identity when `i + 1 ≥ N`. -/
def rzzW (N i : ℕ) (θ : ℝ) : Op N :=
  if h : i + 1 < N then pauliRot (str2 ⟨i, by omega⟩ ⟨i + 1, h⟩ 3 3) θ else 1

/-- **`R_x(−α) R_z(−β) R_x(−γ)`** on wire `i`. -/
def legOut (N i : ℕ) : Op N :=
  onW N i (rxMat (-αE)) * onW N i (rzMat (-βE)) * onW N i (rxMat (-γE))

/-- **`R_x(2gφ + γ) R_z(β) R_x(α)`** on wire `i` (with `φ = φ_M`, `g = g_μ`). -/
def legIn (N i : ℕ) (φ g : ℝ) : Op N :=
  onW N i (rxMat (2 * g * φ + γE)) * onW N i (rzMat βE) * onW N i (rxMat αE)

/-- **Eq. (S34)**: `W_g^{(1)} = R_x^{(1)}(−α) R_z^{(1)}(−β) R_x^{(1)}(−γ) R_zz^{(1,2)}(−2φ_M) R_x^{(1)}(2g_μφ_M + γ)
R_z^{(1)}(β) R_x^{(1)}(α) × R_x^{(2)}(2g_μφ_M + γ) R_z^{(2)}(β) R_x^{(2)}(α)`. -/
def wGate (N : ℕ) (φ g : ℝ) : Op N :=
  legOut N 0 * rzzW N 0 (-2 * φ) * legIn N 0 φ g * legIn N 1 φ g

/-- **Eq. (S35)**: `V_g^{(j)} = R_x^{(j)}(−α) R_z^{(j)}(−β) R_x^{(j)}(−γ) R_zz^{(j,j+1)}(−2φ_M) R_x^{(j+1)}(2g_μφ_M + γ)
R_z^{(j+1)}(β) R_x^{(j+1)}(α)` (`2 ≤ j ≤ N − 2`; the paper's qubits `j, j + 1` are the wires `j − 1, j`). -/
def vGate (N j : ℕ) (φ g : ℝ) : Op N :=
  legOut N (j - 1) * rzzW N (j - 1) (-2 * φ) * legIn N j φ g

/-- **Eq. (S36)**: `W̃_g^{(N−1)} = R_x^{(N−1)}(−α) R_z^{(N−1)}(−β) R_x^{(N−1)}(−γ) R_x^{(N)}(−α) R_z^{(N)}(−β)
R_x^{(N)}(−γ) R_zz^{(N−1,N)}(−2φ_M) × R_x^{(N)}(2g_μφ_M + γ) R_z^{(N)}(β) R_x^{(N)}(α)` (`N ≥ 3`). -/
def wtGate (N : ℕ) (φ g : ℝ) : Op N :=
  legOut N (N - 2) * legOut N (N - 1) * rzzW N (N - 2) (-2 * φ) * legIn N (N - 1) φ g

/-- **`∏_{j=2}^{N−2} V_g^{(j)}` of Eq. (S33)** in the time order `V_g^{(N−2)} ⋯ V_g^{(2)}` (`V_g^{(2)}` acts first;
issue MBS-17); the empty product `1` for `N ≤ 3`. -/
def vChain (N : ℕ) (φ g : ℝ) : Op N :=
  ((List.range (N - 3)).reverse.map fun i => vGate N (i + 2) φ g).prod

end

end QCertBench.KITAEVCHAIN
