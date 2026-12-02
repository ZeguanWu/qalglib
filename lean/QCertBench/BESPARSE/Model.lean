import QCertBench.HAMSIM.Statement
import QCertBench.BLOCKENC.Model

/-!
# BESPARSE: GSLW's sparse-access oracles and the algorithms that call them (definitions)

Item `BESPARSE` (`items/BESPARSE/ITEM.md`), library block `besparse`. This file only defines; it
states and proves nothing. `QCertBench.BESPARSE.Statement` states the item's claim.

## Source

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond: exponential
improvements for quantum matrix arithmetics*, arXiv:1806.01838v1 (library source `GSLW`, registry key
`arxiv:1806.01838`), §4.2, p. 43, **Lemma 48**: "Let `A ∈ ℂ^{2^w×2^w}` be a matrix that is
`s_r`-row-sparse and `s_c`-column-sparse, and each element of `A` has absolute value at most 1. Suppose
that we have access to the following sparse-access oracles acting on two `(w + 1)` qubit registers
`O_r : |i⟩|k⟩ → |i⟩|r_ik⟩ ∀i ∈ [2^w] − 1, k ∈ [s_r]`, and
`O_c : |ℓ⟩|j⟩ → |c_ℓj⟩|j⟩ ∀ℓ ∈ [s_c], j ∈ [2^w] − 1`, where `r_ij` is the index for the `j`-th non-zero
entry of the `i`-th row of `A`, or if there are less than `i` non-zero entries, then it is `j + 2^w`,
and similarly `c_ij` is the index for the `i`-th non-zero entry of the `j`-th column of `A`, or if there
are less than `j` non-zero entries, then it is `i + 2^w`. Additionally assume that we have access to an
oracle `O_A` that returns the entries of `A` in a binary description
`O_A : |i⟩|j⟩|0⟩^{⊗b} → |i⟩|j⟩|a_ij⟩ ∀i, j ∈ [2^w] − 1`, where `a_ij` is a `b`-bit binary
description [footnote 22: "For simplicity we assume here that the binary representation is exact."]
of the `ij`-matrix element of `A`." GSLW write `[n] − 1` for `{0, 1, …, n − 1}` (p. 42), so
`[s_r] = {1, …, s_r}`.

Formulas checked against rendered PDF pages on 2026-11-03 (GSLW pp. 42–44).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are item `CIRCUIT`'s. A `(w + 1)`-qubit index register is a `Qubits (1 + w)`, first
  wire most significant (`toNat`). The index `i ∈ [2^w] − 1` is the label `idx i`, a `0` followed by
  `i`, so its number is `toNat i`. A number `k`, such as `k ∈ [s_r]` or `r_ik`, is the label whose
  number (`toNat`) is `k`; where no label has that number, the printed action cannot hold.
* **`r_ik` and `c_ℓj`** (`gslwIndex`): with `N` the number of nonzero entries of the row (column) and
  `pos 1, …, pos N` a list of their positions, `r_ik` is the number of `pos k` for `k ≤ N` and
  `k + 2^w` for `k > N`. The printed "less than `i`" ("less than `j`" for columns) is read as "less
  than `k`" (issue BE-8). The order of the list is not given, so the oracle may use any order.
* **`O_A`** acts on two `w`-qubit index registers and `b` output qubits, in the printed order, with a
  public decoding `dec` of the `b`-bit descriptions. The descriptions are exact (footnote 22).
  HAMSIM's `Sparse.IsValueOracle` is the same action with a `ValueCode`, which also asks for a zero
  label and closure under conjugation; GSLW ask for neither, so `dec` is any map.
* **Oracles are hypotheses** (AGENTS.md rule 3): every unitary with the printed action is allowed, and
  the action on other inputs is unconstrained.
* **Query algorithms** are item `HAMSIM`'s `QAlg`: circuits over any fixed unitary and the box symbols
  of item `AA`'s query model. The three boxes `O_r`, `O_c`, `O_A` may be called, or their inverses
  (GSLW's own circuit uses `O_r†`), and never controlled. `calls` counts the calls of one box in one
  way, from the same list as `QAlg.eval`. Gates are not counted (issue BE-2).
-/

namespace QCertBench.BESPARSE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM Matrix

noncomputable section

/-! ## Index registers and the positions of the nonzero entries -/

/-- The label of the matrix index `i ∈ [2^w] − 1` in a `(w + 1)`-qubit index register: the bit `0`,
then `i`. -/
def idx {w : ℕ} (i : Qubits w) : Qubits (1 + w) :=
  Fin.append (0 : Qubits 1) i

/-- The number of nonzero entries of a row or column `v` of `A`. -/
def nnz {w : ℕ} (v : Qubits w → ℂ) : ℕ :=
  (Finset.univ.filter fun j => v j ≠ 0).card

/-- `pos 1, …, pos N` lists the `N = nnz v` nonzero entries of `v`, each exactly once (GSLW: "the
`k`-th non-zero entry"; no order is given). -/
def ListsNonzeros {w : ℕ} (v : Qubits w → ℂ) (pos : ℕ → Qubits w) : Prop :=
  (∀ k, 1 ≤ k → k ≤ nnz v → v (pos k) ≠ 0) ∧
    (∀ k k', 1 ≤ k → k ≤ nnz v → 1 ≤ k' → k' ≤ nnz v → pos k = pos k' → k = k') ∧
    ∀ j, v j ≠ 0 → ∃ k, 1 ≤ k ∧ k ≤ nnz v ∧ pos k = j

/-- **GSLW's `r_ik` (and `c_ℓj`)** as a number: the index of the `k`-th nonzero entry of `v` when `v`
has at least `k` of them, and `k + 2^w` otherwise. -/
def gslwIndex {w : ℕ} (v : Qubits w → ℂ) (pos : ℕ → Qubits w) (k : ℕ) : ℕ :=
  if k ≤ nnz v then toNat (pos k) else k + 2 ^ w

/-- **GSLW's row oracle** `O_r : |i⟩|k⟩ → |i⟩|r_ik⟩` for every row `i ∈ [2^w] − 1` and every
`k ∈ [s] = {1, …, s}`, on two `(w + 1)`-qubit registers, for some list `pos i` of the nonzero entries
of each row. -/
def IsRowIndexOracle {w : ℕ} (s : ℕ) (A : Op w) (O : Op ((1 + w) + (1 + w))) : Prop :=
  O ∈ unitaryGroup (Qubits ((1 + w) + (1 + w))) ℂ ∧
    ∃ pos : Qubits w → ℕ → Qubits w, (∀ i, ListsNonzeros (fun j => A i j) (pos i)) ∧
      ∀ (i : Qubits w) (k : ℕ), 1 ≤ k → k ≤ s →
        ∃ κ ρ : Qubits (1 + w), toNat κ = k ∧ toNat ρ = gslwIndex (fun j => A i j) (pos i) k ∧
          act O (ket (Fin.append (idx i) κ)) = ket (Fin.append (idx i) ρ)

/-- **GSLW's column oracle** `O_c : |ℓ⟩|j⟩ → |c_ℓj⟩|j⟩` for every `ℓ ∈ [s] = {1, …, s}` and every
column `j ∈ [2^w] − 1`, on two `(w + 1)`-qubit registers, for some list `pos j` of the nonzero entries
of each column. -/
def IsColIndexOracle {w : ℕ} (s : ℕ) (A : Op w) (O : Op ((1 + w) + (1 + w))) : Prop :=
  O ∈ unitaryGroup (Qubits ((1 + w) + (1 + w))) ℂ ∧
    ∃ pos : Qubits w → ℕ → Qubits w, (∀ j, ListsNonzeros (fun i => A i j) (pos j)) ∧
      ∀ (j : Qubits w) (l : ℕ), 1 ≤ l → l ≤ s →
        ∃ κ ρ : Qubits (1 + w), toNat κ = l ∧ toNat ρ = gslwIndex (fun i => A i j) (pos j) l ∧
          act O (ket (Fin.append κ (idx j))) = ket (Fin.append ρ (idx j))

/-- **GSLW's entry oracle** `O_A : |i⟩|j⟩|0⟩^{⊗b} → |i⟩|j⟩|a_ij⟩` for all `i, j ∈ [2^w] − 1`, where
`a_ij` is a `b`-bit description of the entry `A_ij` in the public decoding `dec`. -/
def IsEntryOracle {w b : ℕ} (dec : Qubits b → ℂ) (A : Op w) (O : Op (w + w + b)) : Prop :=
  O ∈ unitaryGroup (Qubits (w + w + b)) ℂ ∧
    ∀ i j : Qubits w, ∃ c : Qubits b, dec c = A i j ∧
      act O (ket (Fin.append (Fin.append i j) 0)) = ket (Fin.append (Fin.append i j) c)

/-! ## Query algorithms that call the three oracles -/

/-- The three black boxes of GSLW Lemma 48. -/
inductive Box
  /-- `O_r`. -/
  | row
  /-- `O_c`. -/
  | col
  /-- `O_A`. -/
  | entry
  deriving DecidableEq

/-- The number of qubits of each box: two `(w + 1)`-qubit registers for `O_r` and `O_c`; two `w`-qubit
registers and `b` output qubits for `O_A`. -/
def size (w b : ℕ) : Box → ℕ
  | .row => (1 + w) + (1 + w)
  | .col => (1 + w) + (1 + w)
  | .entry => w + w + b

/-- The access to every box: the box and its inverse, no controlled version. -/
def access : Box → Access :=
  fun _ => ⟨true, false⟩

/-- The boxes' unitaries. -/
def boxes {w b : ℕ} (Or Oc : Op ((1 + w) + (1 + w))) (OA : Op (w + w + b)) :
    ∀ i, Op (size w b i)
  | .row => Or
  | .col => Oc
  | .entry => OA

/-- The number of instructions of a query algorithm that call box `i` in the way `c`. -/
def calls {w b N : ℕ} (i : Box) (c : Call) (P : QAlg Box (size w b) access N) : ℕ :=
  Circuit.count
    (fun _ s => Sum.elim (fun _ => false) (fun bs => decide (bs.1 = i ∧ bs.2.call = c)) s) P

/-- The calls of GSLW's circuit: `O_r†` once, `O_c` once, `O_A` once and `O_A†` once ("a single use
of `O_r, O_c`, two uses of `O_A`"), and no other call. -/
def lemma48Calls : Box → Call → ℕ
  | .row, .inv => 1
  | .col, .fwd => 1
  | .entry, .fwd => 1
  | .entry, .inv => 1
  | _, _ => 0

end

end QCertBench.BESPARSE
