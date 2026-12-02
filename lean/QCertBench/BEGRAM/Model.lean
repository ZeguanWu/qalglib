import QCertBench.BLOCKENC.Model

/-!
# BEGRAM: Gram matrices of state preparation unitaries (definitions)

Item `BEGRAM` (`items/BEGRAM/ITEM.md`), library block `begram`. This file only defines; it states
and proves nothing. `QCertBench.BEGRAM.Statement` records the printed claim about these definitions.

## Source

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond: exponential
improvements for quantum matrix arithmetics*, arXiv:1806.01838v1 (library source `GSLW`, registry key
`arxiv:1806.01838`), §4.2, p. 43, Lemma 47: "Let `U_L` and `U_R` be "state preparation" unitaries
acting on `a + s` qubits preparing the vectors `{|ψ_i⟩ : i ∈ [2^s] − 1}`, `{|φ_j⟩ : j ∈ [2^s] − 1}`,
s.t. `U_L : |0⟩|i⟩ → |ψ_i⟩`, `U_R : |0⟩|j⟩ → |φ_j⟩`. Then `U = U_L†U_R` is an `(1, a, 0)`-block-encoding
of the Gram matrix `A` such that `A_ij = ⟨ψ_i|φ_j⟩`."

Formula checked against the rendered PDF page on 2026-11-02 (GSLW p. 43).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are item `CIRCUIT`'s, with item `BLOCKENC`'s ancilla first: `|0⟩|i⟩` is
  `tensor (ket 0) (ket i)`, the label `0^a` on the first `a` wires and `i` on the last `s` wires.
* **Labels.** `i ∈ [2^s] − 1` is a label `Qubits s`, the index set of the `s`-qubit operator `A`.
* **`⟨ψ|φ⟩`** is Mathlib's `inner ℂ ψ φ`, conjugate-linear in `ψ`. So row `i` holds the bra and
  column `j` holds the ket, as printed.
-/

namespace QCertBench.BEGRAM

open QCertBench.CIRCUIT

noncomputable section

/-- `U : |0⟩|i⟩ → |ψ_i⟩` for every label `i`: GSLW Lemma 47's "state preparation" action of an
`(a + s)`-qubit operator, with the label `0^a` on the first `a` wires. -/
def Prepares {a s : ℕ} (U : Op (a + s)) (ψ : Qubits s → State (a + s)) : Prop :=
  ∀ i, act U (tensor (ket (0 : Qubits a)) (ket i)) = ψ i

/-- **The Gram matrix of GSLW Lemma 47**: the `s`-qubit operator with `A_ij = ⟨ψ_i|φ_j⟩`. -/
def gram {a s : ℕ} (ψ φ : Qubits s → State (a + s)) : Op s :=
  Matrix.of fun i j => inner ℂ (ψ i) (φ j)

end

end QCertBench.BEGRAM
