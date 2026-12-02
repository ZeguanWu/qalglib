import QCertBench.CIRCUIT.Model

/-!
# BLOCKENC: block encodings (definitions)

Item `BLOCKENC` (`items/BLOCKENC/ITEM.md`), library block `blockenc`, the BE family's first
target. This file only defines; it states and proves nothing. `QCertBench.BLOCKENC.Statement`
states the item's claims about these definitions. Later items (sums, products, LCU, QSVT,
qubitization, simulation) build on this file, so every definition below is part of the frozen
statement.

## Sources

* A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*, arXiv:1806.01838v1 (library source
  `GSLW`, registry key `arxiv:1806.01838`), §4.1, p. 41:
  * **Definition 43 (Block-encoding).** "Suppose that `A` is an `s`-qubit operator,
    `α, ε ∈ ℝ₊` and `a ∈ ℕ`, then we say that the `(s + a)`-qubit unitary `U` is an
    `(α, a, ε)`-block-encoding of `A`, if `‖A − α(⟨0|^{⊗a} ⊗ I)U(|0⟩^{⊗a} ⊗ I)‖ ≤ ε`."
  * The embedding `A_e ∈ ℂ^{2^s × 2^s}` of `A ∈ ℂ^{n×m}`, `n, m ≤ 2^s`: "the top-left block of
    `A_e` is `A` and all other elements are 0".
  * §4.2, p. 41, **Definition 44 (Trivial block-encoding).** "A unitary matrix is a
    `(1, 0, 0)`-block-encoding of itself."
  * p. 4: `Π, Π̃` orthogonal projectors and `U` unitary "form a projected unitary encoding of the
    operator `A := Π̃UΠ`"; p. 5: block-encoding is the special case `Π̃ = Π = |0⟩⟨0|^{⊗a} ⊗ I`,
    and "in this case `A` is literally the top-left block of the unitary `U`".
* G. H. Low, I. L. Chuang, *Hamiltonian simulation by qubitization*, Quantum 3, 163 (2019),
  arXiv:1610.06546v3 (library source `LC16`, registry key `arxiv:1610.06546`), §1, p. 4:
  **Definition 1 (Standard-form).** "A signal operator `Ĥ` with spectral norm `‖Ĥ‖ ≤ 1` is encoded
  in the standard-form if we may query a unitary oracle `Û : H_a ⊗ H_s → H_a ⊗ H_s` and a unitary
  state preparation oracle `Ĝ|0⟩_a = |G⟩_a ∈ H_a` with the property
  `(⟨G|_a ⊗ Î_s)Û(|G⟩_a ⊗ Î_s) = Ĥ`. We also assume query access to the inverses and controlled
  versions of `Û, Ĝ`."

Formulas checked against rendered PDF pages on 2026-10-28 (GSLW pp. 5, 40–41; LC16 p. 4).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are CIRCUIT's (`QCertBench.CIRCUIT.Model`): an `n`-qubit operator is an
  `Op n`, a matrix indexed by bit strings `Qubits n`. The `(s + a)`-qubit unitary `U` is an
  `Op (a + s)` whose first `a` wires are the ancilla and last `s` wires the system, the order of
  GSLW's `⟨0|^{⊗a} ⊗ I` and of LC16's `H_a ⊗ H_s`.
* **`‖·‖`** is Mathlib's L2 operator norm on matrices, also rectangular ones
  (`open scoped Matrix.Norms.L2Operator`), as in item HYBRID: the spectral norm.
* **`α, ε ∈ ℝ₊`** is read as `α > 0` and `ε ≥ 0`: GSLW's own `(1, 0, 0)`-block-encodings
  (Definition 44, Lemmas 45 and 47) have `ε = 0`.
* **`(|0⟩^{⊗a} ⊗ I)`** is the `2^{a+s} × 2^s` matrix `zeroIn a s` whose column `y` is
  `|0^a⟩ ⊗ |y⟩`; `(⟨0|^{⊗a} ⊗ I)` is its conjugate transpose.
* **`A_e`** (`pad`) puts `A ∈ ℂ^{n×m}` in the rows and columns whose labels encode the integers
  `0, …, n−1` and `0, …, m−1` (CIRCUIT's `toNat`, first wire most significant).
* **Standard form** (`IsStandardForm`) records LC16's encoding property for `Û` on `a + s`
  qubits and `Ĝ` on `a` qubits, with `|0⟩_a = |0^a⟩`. The sentence on query access (inverses,
  controlled versions) is an access model, left to the item that queries these oracles
  (`qubitization`), on the query model of item `AA`.
-/

namespace QCertBench.BLOCKENC

open Matrix QCertBench.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- `|v⟩ ⊗ I`: the `2^{a+s} × 2^s` matrix of `|ψ⟩ ↦ |v⟩|ψ⟩`, the ancilla `v` on the first `a`
wires and the system on the last `s` wires. Its column `y` is `|v⟩ ⊗ |y⟩`. -/
def ancIn {a : ℕ} (s : ℕ) (v : State a) : Matrix (Qubits (a + s)) (Qubits s) ℂ :=
  Matrix.of fun z y => tensor v (ket y) z

/-- `|0⟩^{⊗a} ⊗ I`, GSLW's `(|0⟩^{⊗a} ⊗ I)`: the ancilla in the all-zero label `|0^a⟩`. -/
def zeroIn (a s : ℕ) : Matrix (Qubits (a + s)) (Qubits s) ℂ :=
  ancIn s (ket (0 : Qubits a))

/-- The top-left block `(⟨0|^{⊗a} ⊗ I) U (|0⟩^{⊗a} ⊗ I)` of an `(a + s)`-qubit operator `U`. -/
def block {a s : ℕ} (U : Op (a + s)) : Op s :=
  (zeroIn a s)ᴴ * U * zeroIn a s

/-- **GSLW Definition 43.** `IsBlockEncoding α a ε A U`: the `(a + s)`-qubit unitary `U` is an
`(α, a, ε)`-block-encoding of the `s`-qubit operator `A`, for `α > 0` and `ε ≥ 0`:
`‖A − α(⟨0|^{⊗a} ⊗ I)U(|0⟩^{⊗a} ⊗ I)‖ ≤ ε`. A matrix `A ∈ ℂ^{n×m}` with `n, m ≤ 2^s` is
block-encoded through its embedding `pad s A` (GSLW p. 41). -/
def IsBlockEncoding {s : ℕ} (α : ℝ) (a : ℕ) (ε : ℝ) (A : Op s) (U : Op (a + s)) : Prop :=
  U ∈ unitaryGroup (Qubits (a + s)) ℂ ∧ 0 < α ∧ 0 ≤ ε ∧ ‖A - (α : ℂ) • block U‖ ≤ ε

/-- The encoding of **GSLW Definition 44**: the `s`-qubit `U` as an operator on `0 + s` qubits,
`I ⊗ U` with an empty ancilla register (CIRCUIT's `embed` on the last `s` wires). -/
def trivialEnc {s : ℕ} (U : Op s) : Op (0 + s) :=
  embed (Fin.natAddEmb 0) U

/-- `|0⟩⟨0|^{⊗a} ⊗ I`, the projector `Π = Π̃` for which a projected unitary encoding `Π̃UΠ` is a
block-encoding (GSLW p. 5). -/
def zeroProj (a s : ℕ) : Op (a + s) :=
  zeroIn a s * (zeroIn a s)ᴴ

/-- GSLW's embedding `A_e ∈ ℂ^{2^s × 2^s}` of `A ∈ ℂ^{n×m}` (p. 41): the top-left block is `A`
and all other entries are `0`. Row `x` and column `y` hold `A_{toNat x, toNat y}` when
`toNat x < n` and `toNat y < m`. -/
def pad (s : ℕ) {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) : Op s :=
  Matrix.of fun x y =>
    if h : toNat x < n ∧ toNat y < m then A ⟨toNat x, h.1⟩ ⟨toNat y, h.2⟩ else 0

/-- **LC16 Definition 1 (standard form)**, its encoding property: `Ĥ` on `s` qubits with
`‖Ĥ‖ ≤ 1` is encoded by the unitaries `Û` on `a + s` qubits and `Ĝ` on `a` qubits when
`(⟨G| ⊗ I)Û(|G⟩ ⊗ I) = Ĥ` for `|G⟩ = Ĝ|0^a⟩`. -/
def IsStandardForm {a s : ℕ} (H : Op s) (G : Op a) (U : Op (a + s)) : Prop :=
  G ∈ unitaryGroup (Qubits a) ℂ ∧ U ∈ unitaryGroup (Qubits (a + s)) ℂ ∧ ‖H‖ ≤ 1 ∧
    (ancIn s (act G (ket 0)))ᴴ * U * ancIn s (act G (ket 0)) = H

end

end QCertBench.BLOCKENC
