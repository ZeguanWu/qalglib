import QCertBench.AA.Query

/-!
# The sparse-access model (definitions)

Library input block `sparse`, introduced by item `HAMSIM` (`items/HAMSIM/ITEM.md`, part S) on top of
the query model of item `AA` (`QCertBench.Query`) and the circuit model of item `CIRCUIT`. This file
only defines; it states and proves nothing. `QCertBench.HAMSIM.Statement` states the block's claim
that row access gives column access for Hermitian matrices (`RowGivesColumn`). Later items
(`hamsim`, `besparse`, `walkcheb`, `cksfourier`, `hhl`) build on this file, so every definition
below is part of the frozen statement of item `HAMSIM`.

## Sources

Formulas checked against rendered PDF pages on 2026-10-31.

* D. W. Berry, G. Ahokas, R. Cleve, B. C. Sanders, *Efficient quantum algorithms for simulating
  sparse Hamiltonians*, arXiv:quant-ph/0508139v2 (library source `BACS`), Problem 2, p. 2: "The
  Hamiltonian `H` has no more than `d` nonzero entries in each column, and there exists a black-box
  function `f` that gives these entries. The dimension of the space … does not exceed `2ⁿ`. If the
  nonzero elements in column `x` are `y₁, …, y_{d'}`, where `d' ≤ d`, then `f(x, i) = (y_i, H_{x,y_i})`
  for `i ≤ d'`, and `f(x, i) = (x, 0)` for `i > d'`." "For each `x`, the order in which the
  corresponding `y_i` are given can be arbitrary." "we assume that there is a corresponding unitary
  `U_f` such that `U_f|x, i⟩|0⟩ = |φ_{x,i}⟩|y_i, H_{x,y_i}⟩`, and we may perform calls to both `U_f`
  and `U_f†`. Here `|φ_{x,i}⟩` represents any additional states which are produced in the reversible
  calculation of `f`."
* D. Dervovic et al., *Quantum linear systems algorithms: a primer*, arXiv:1802.08227v1 (library
  source `DHM`), §2.3.1, Definition 2 ("An `N × N` matrix is said to be `s`-sparse if it has at most
  `s` entries per row"); Definitions 3–4 are informal ("poly(log N)", "efficiently") and are not
  modeled (`ITEM.md`, S6).
* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`), §9.4,
  Example 2: `O_A : |i, j⟩|0⟩ ↦ |i, j⟩|A_{ij}⟩` ("sufficiently many qubits to write down the complex
  entry `A_{ij}` either exactly or with sufficiently many bits of precision") and
  `O_{A,loc} : |j, ℓ⟩ ↦ |j, ν(j, ℓ)⟩`, "the location of the `ℓ`-th nonzero entry of the `j`-th column";
  "We also assume we can run `O_A⁻¹` and `O_{A,loc}⁻¹`"; "the unitary `O_{A,loc}` will also do
  something when `ℓ ≥ s`, but we don't care about that"; §10.1, assumption 2.
* L. Lin, *Lecture Notes on Quantum Algorithms for Scientific Computation*, arXiv:2201.08309v1
  (library source `LL`), §6.1, Eq. (6.3): `O_A|0^{d'}⟩|i⟩|j⟩ = |Ã_{ij}⟩|i⟩|j⟩`, "`Ã_{ij}` is a
  `d'`-bit fixed point representation of `A_{ij}`". Its amplitude oracle (6.2) is a different
  access model and is left to the items that use it (`ITEM.md`, S6).
* A. W. Harrow, A. Hassidim, S. Lloyd, arXiv:0811.3171v3 (library source `HHL`), before Eq. (1):
  "efficiently row computable" (informal, not modeled).

## Model (each point is a reading choice listed in `ITEM.md`, part S)

* **Sparsity** (`IsRowSparse`, `IsColSparse`) on any finite row and column indices: at most `s`
  nonzero entries per row, or per column. DHM's Definition 2 counts nonzero entries.
* **Values are coded on `b` qubits** by a code (`ValueCode`), which is public data, chosen before
  the oracles. Oracles return a code word. Labels may be unused (`Valid`), as in two's complement
  or in sign and magnitude, where one label stands for no new value. Valid labels decode injectively,
  the value `0` has a valid label, and the valid values are closed under complex conjugation.
  The oracle's values are exact in this code (de Wolf: "either exactly or …"); the finite-precision
  case is excluded (`ITEM.md`, R13).
* **BACS's black-box function** (`IsRowFunction`): `f(x, i) = (y_i, H_{x,y_i})` for `i` up to the
  number `d'` of nonzero entries of row `x`, and `f(x, i) = (x, 0)` after it, in any order. `H`
  is read by rows (BACS's "column `x`" gives `H_{x,y_i}`; the block says "row").
* **BACS's oracle** (`IsRowOracle`): a black box `U` of the query model with
  `U|x, i, 0^g⟩|0^{n+b}⟩ = |φ_{x,i}⟩|y_i, c⟩`, `(y_i, c) = f(x, i)`, for each index label `i` with
  `toNat i < s`; `φ_{x,i}` is any state on the first `n + l + g` qubits, including the input
  registers themselves. The action on other labels is unconstrained. `U` is a universally quantified
  hypothesis in every theorem that uses it (AGENTS.md rule 3).
* **de Wolf's pair of oracles** (`IsPositionOracle`, `IsValueOracle`), the block's "position of the
  `ℓ`-th nonzero" and "value `A_{jk}`", for later items. Rows here; a non-Hermitian matrix uses the
  same two predicates on the columns (through `Aᵀ`) as a separate oracle when an algorithm needs it.
* **Access** (`U†`, controlled `U`) is granted by each algorithm through the query model's `Access`;
  this file grants nothing.
-/

namespace QCertBench.Sparse

open QCertBench.CIRCUIT Matrix
open scoped ComplexConjugate

noncomputable section

/-- **`s`-sparse by rows** (DHM Def. 2; the block): at most `s` nonzero entries in each row. -/
def IsRowSparse {ι κ : Type*} [Fintype κ] (s : ℕ) (A : Matrix ι κ ℂ) : Prop :=
  ∀ j, (Finset.univ.filter fun k => A j k ≠ 0).card ≤ s

/-- **`s`-sparse by columns** (BACS Problem 2; de Wolf §9.4): at most `s` nonzero entries in each
column. -/
def IsColSparse {ι κ : Type*} [Fintype ι] (s : ℕ) (A : Matrix ι κ ℂ) : Prop :=
  ∀ k, (Finset.univ.filter fun j => A j k ≠ 0).card ≤ s

/-- A public code for matrix entries on `b` qubits: `dec` reads the value of a label, and the
`Valid` labels are the ones an oracle may return. Valid labels decode injectively, some valid label
`zero` has value `0`, and the valid values are closed under complex conjugation (real and imaginary
parts stored as integers, BACS §V, are an example). -/
structure ValueCode (b : ℕ) where
  /-- The value of a label. -/
  dec : Qubits b → ℂ
  /-- The labels an oracle may return. -/
  Valid : Qubits b → Prop
  /-- The label of the value `0`. -/
  zero : Qubits b
  valid_zero : Valid zero
  dec_zero : dec zero = 0
  inj : ∀ c c', Valid c → Valid c' → dec c = dec c' → c = c'
  conj_closed : ∀ c, Valid c → ∃ c', Valid c' ∧ dec c' = conj (dec c)

/-- **BACS's black-box function** (Problem 2), by rows: `f` lists the nonzero entries of each row
of `H`. For each row `x` there is `d' ≤ s` such that for `i < d'` (indices from `0`),
`f(x, i) = (y_i, c)` with `H_{x,y_i} ≠ 0` and `c` a valid label of `H_{x,y_i}`; the `y_i` are
distinct and are all the nonzero positions of the row; and for `i ≥ d'`, `f(x, i) = (x, 0)`. -/
def IsRowFunction {n b s : ℕ} (code : ValueCode b) (H : Op n)
    (f : Qubits n → Fin s → Qubits n × Qubits b) : Prop :=
  ∀ x, ∃ d' : ℕ, d' ≤ s ∧
    (∀ i : Fin s, (i : ℕ) < d' →
      H x (f x i).1 ≠ 0 ∧ code.Valid (f x i).2 ∧ code.dec (f x i).2 = H x (f x i).1) ∧
    (∀ i : Fin s, d' ≤ (i : ℕ) → f x i = (x, code.zero)) ∧
    (∀ i j : Fin s, (i : ℕ) < d' → (j : ℕ) < d' → (f x i).1 = (f x j).1 → i = j) ∧
    (∀ y, H x y ≠ 0 → ∃ i : Fin s, (i : ℕ) < d' ∧ (f x i).1 = y)

/-- The label `|x, i, 0^g⟩|0^{n+b}⟩`: row `x`, index `i`, and zeros on the `g` work qubits and on
the `n + b` output qubits. -/
def oracleInput {n l g b : ℕ} (x : Qubits n) (i : Qubits l) : Qubits (n + l + g + (n + b)) :=
  Fin.append (Fin.append (Fin.append x i) 0) 0

/-- **BACS's oracle** (Problem 2): `U ∈ U(2^{n+l+g+n+b})` with
`U|x, i, 0^g⟩|0^{n+b}⟩ = |φ_{x,i}⟩|y_i, c⟩`, `(y_i, c) = f(x, i)`, for every row `x` and every index
label `i` with `toNat i < s`, where `φ_{x,i}` is a state of the first `n + l + g` qubits. -/
def IsRowOracle {n l g b s : ℕ} (f : Qubits n → Fin s → Qubits n × Qubits b)
    (U : Op (n + l + g + (n + b))) : Prop :=
  U ∈ unitaryGroup (Qubits (n + l + g + (n + b))) ℂ ∧
    ∀ (x : Qubits n) (i : Qubits l) (hi : toNat i < s), ∃ φ : State (n + l + g),
      act U (ket (oracleInput (g := g) (b := b) x i)) =
        tensor φ (ket (Fin.append (f x ⟨toNat i, hi⟩).1 (f x ⟨toNat i, hi⟩).2))

/-- **de Wolf's value oracle** (§9.4; Lin Lin (6.3) with the registers reordered):
`O|i, j⟩|0^b⟩ = |i, j⟩|c⟩`, where `c` is a valid label of `A_{ij}`. -/
def IsValueOracle {n b : ℕ} (code : ValueCode b) (A : Op n) (O : Op (n + n + b)) : Prop :=
  O ∈ unitaryGroup (Qubits (n + n + b)) ℂ ∧
    ∀ i j : Qubits n, ∃ c : Qubits b, code.Valid c ∧ code.dec c = A i j ∧
      act O (ket (Fin.append (Fin.append i j) 0)) = ket (Fin.append (Fin.append i j) c)

/-- **de Wolf's position oracle** (§9.4), by rows: `O|j, ℓ⟩ = |j, pos(j, ℓ)⟩` on the labels `ℓ < s`,
where row `j` has its nonzero entries at positions `pos(j, ℓ)`, `ℓ < d'`, and `d' ≤ s`. Both
registers have `n` qubits, and `O` is unconstrained on `ℓ ≥ s`. de Wolf assumes exactly `s` nonzero
entries "for simplicity"; here the positions `ℓ ≥ d'` are any labels. -/
def IsPositionOracle {n s : ℕ} (A : Op n) (pos : Qubits n → Qubits n → Qubits n) (O : Op (n + n)) :
    Prop :=
  O ∈ unitaryGroup (Qubits (n + n)) ℂ ∧
    (∀ j ℓ : Qubits n, toNat ℓ < s → act O (ket (Fin.append j ℓ)) = ket (Fin.append j (pos j ℓ))) ∧
    ∀ j, ∃ d' : ℕ, d' ≤ s ∧
      (∀ ℓ ℓ' : Qubits n, toNat ℓ < d' → toNat ℓ' < d' → pos j ℓ = pos j ℓ' → ℓ = ℓ') ∧
      (∀ ℓ : Qubits n, toNat ℓ < d' → A j (pos j ℓ) ≠ 0) ∧
      (∀ k, A j k ≠ 0 → ∃ ℓ : Qubits n, toNat ℓ < d' ∧ pos j ℓ = k)

end

end QCertBench.Sparse
