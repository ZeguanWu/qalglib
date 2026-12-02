import QCertBench.LCUEXACT.Model
import QCertBench.AA.Query

/-!
# BELINCOMB: linear combinations of block-encoded matrices (definitions)

Item `BELINCOMB` (`items/BELINCOMB/ITEM.md`), library block `belincomb`, a target of the BE family.
This file only defines; it states and proves nothing. `QCertBench.BELINCOMB.Statement` states the
item's claims about these definitions. Later items (`qevt`, `aggwtomo`) can build on this file, so
every definition below is part of the frozen statement.

## Source

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
exponential improvements for quantum matrix arithmetics*, arXiv:1806.01838v1 (library source
`GSLW`, registry key `arxiv:1806.01838`), §4.3, p. 46:

* **Definition 51 (State preparation pair).** "Let `y ∈ ℂ^m` and `‖y‖₁ ≤ β`, the pair of unitaries
  `(P_L, P_R)` is called a `(β, b, ε)`-state-preparation-pair if
  `P_L|0⟩^{⊗b} = ∑_{j=0}^{2^b−1} c_j|j⟩` and `P_R|0⟩^{⊗b} = ∑_{j=1}^{2^b−1} d_j|j⟩` such that
  `∑_{j=0}^{m−1} |β(c_j^*d_j) − y_j| ≤ ε` and for all `j ∈ m, …, 2^b − 1` we have `c_j^*d_j = 0`."
* **Lemma 52, its `W`.** "`W = ∑_{j=0}^{m−1} |j⟩⟨j| ⊗ U_j + ((I − ∑_{j=0}^{m−1} |j⟩⟨j|) ⊗ I_a ⊗ I_s)`
  is an `s + a + b` qubit unitary"; its proof takes
  `W̃ = (P_L† ⊗ I_a ⊗ I_s)W(P_R ⊗ I_a ⊗ I_s)` and the block
  `(⟨0|^{⊗b} ⊗ ⟨0|^{⊗a} ⊗ I)W̃(|0⟩^{⊗b} ⊗ |0⟩^{⊗a} ⊗ I)`.

Formulas checked against the rendered PDF page on 2026-10-31 (GSLW p. 46).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are item `CIRCUIT`'s, with item `BLOCKENC`'s ancilla first: `U_j` acts on `a + s`
  qubits, `W` on `b + (a + s)` qubits (LCUEXACT's `select b U`, index register first), and `W̃` on
  `b + a + s` qubits, with the `b`-qubit index register on the first wires, then the `a` ancillas of
  the `U_j`, then the system. This is the order of the printed `⟨0|^{⊗b} ⊗ ⟨0|^{⊗a} ⊗ I`.
* **Labels from `0`** (issue BE-3). The term `j` of the source is `j : Fin m`, and `|j⟩` is the basis
  state of the label `x` with `toNat x = j` (`CIRCUIT`'s `toNat`). `A = ∑_{j=1}^m y_jA_j`,
  `P_R|0⟩ = ∑_{j=1}^{2^b−1} d_j|j⟩` and "for all `j ∈ 0, …, m`" are read with the labels
  `0, …, m − 1` (and `0, …, 2^b − 1` for `P_R`) of the lemma's `W` and of its proof.
* **`m ≤ 2^b`** is a conjunct of Definition 51: otherwise `c_j, d_j` for `j < m` do not exist.
* **Use counts.** `program b a s` is a circuit on `AA`'s query model. Its boxes are `W`, `P_R` and
  `P_L†`, each with forward access only, and nothing else: the source grants "a single use of `W`,
  `P_R` and `P_L†`". `P_L` itself is not granted, so the third box holds `P_L†`.
-/

namespace QCertBench.BELINCOMB

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query

noncomputable section

variable {m b a s : ℕ}

/-- `c_x^* d_x` for `P_L|0⟩ = ∑_x c_x|x⟩` and `P_R|0⟩ = ∑_x d_x|x⟩`: the product of the amplitudes
of the label `x`. -/
def pairWeight (PL PR : Op b) (x : Qubits b) : ℂ :=
  star (act PL (ket 0) x) * act PR (ket 0) x

/-- **GSLW Definition 51.** `IsStatePrepPair β ε y PL PR`: the pair of unitaries `(P_L, P_R)` on `b`
qubits is a `(β, b, ε)`-state-preparation-pair for `y ∈ ℂ^m`, with `‖y‖₁ ≤ β`:
`∑_{j=0}^{m−1} |β(c_j^*d_j) − y_j| ≤ ε` and `c_j^*d_j = 0` for `j = m, …, 2^b − 1`. The sum is over
the labels `x` with `toNat x < m`, which are `0, …, m − 1` exactly once each because `m ≤ 2^b`. -/
def IsStatePrepPair (β ε : ℝ) (y : Fin m → ℂ) (PL PR : Op b) : Prop :=
  PL ∈ unitaryGroup (Qubits b) ℂ ∧ PR ∈ unitaryGroup (Qubits b) ℂ ∧ m ≤ 2 ^ b ∧
    ∑ j, ‖y j‖ ≤ β ∧
    (∑ x : Qubits b, if h : toNat x < m then
        ‖(β : ℂ) * pairWeight PL PR x - y ⟨toNat x, h⟩‖ else 0) ≤ ε ∧
    ∀ x : Qubits b, m ≤ toNat x → pairWeight PL PR x = 0

/-- The linear combination `A = ∑_j y_j A_j` of `s`-qubit operators, with complex weights. -/
def lincomb (y : Fin m → ℂ) (A : Fin m → Op s) : Op s :=
  ∑ j, y j • A j

/-- The wires of the index register in `b + a + s` qubits: the first `b`. -/
def indexWires (b a s : ℕ) : Fin b ↪ Fin (b + a + s) :=
  (Fin.castAddEmb a).trans (Fin.castAddEmb s)

/-- The wires of `b + (a + s)` qubits as the same wires of `b + a + s` qubits, in the same order. -/
def assocWires (b a s : ℕ) : Fin (b + (a + s)) ↪ Fin (b + a + s) :=
  (finCongr (Nat.add_assoc b a s).symm).toEmbedding

/-- The proof's `W̃ = (P_L† ⊗ I_a ⊗ I_s) W (P_R ⊗ I_a ⊗ I_s)` on `b + a + s` qubits. -/
def encOp (PL PR : Op b) (W : Op (b + (a + s))) : Op (b + a + s) :=
  embed (indexWires b a s) PLᴴ * embed (assocWires b a s) W * embed (indexWires b a s) PR

/-! ## The use counts, on `AA`'s query model -/

/-- The black boxes the source grants: `W`, `P_R` and `P_L†`. -/
inductive Box
  /-- The selector `W`. -/
  | W
  /-- `P_R`. -/
  | PR
  /-- `P_L†`, as a box of its own: `P_L` is not granted. -/
  | PLdag
  deriving DecidableEq

/-- The sizes of the boxes: `W` on `b + (a + s)` qubits, `P_R` and `P_L†` on `b` qubits. -/
def boxSize (b a s : ℕ) : Box → ℕ
  | .W => b + (a + s)
  | .PR => b
  | .PLdag => b

/-- Each box may be called forward only: no inverse and no controlled access. -/
def boxAccess (_ : Box) : Access :=
  ⟨false, false⟩

/-- The values of the boxes, in the order `W`, `P_R`, `P_L†`. -/
def boxes (W : Op (b + (a + s))) (PR PLdag : Op b) : ∀ i : Box, Op (boxSize b a s i)
  | .W => W
  | .PR => PR
  | .PLdag => PLdag

/-- The proof's circuit, in time order: `P_R` on the index wires, then `W`, then `P_L†` on the index
wires. It has no elementary gate. -/
def program (b a s : ℕ) : Program Box (boxSize b a s) boxAccess (b + a + s) :=
  [⟨Sum.inr ⟨.PR, BoxSym.fwd⟩, indexWires b a s⟩,
   ⟨Sum.inr ⟨.W, BoxSym.fwd⟩, assocWires b a s⟩,
   ⟨Sum.inr ⟨.PLdag, BoxSym.fwd⟩, indexWires b a s⟩]

end

end QCertBench.BELINCOMB
