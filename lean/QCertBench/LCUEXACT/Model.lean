import QCertBench.BLOCKENC.Model

/-!
# LCUEXACT: the LCU lemma, PREPARE and SELECT (definitions)

Item `LCUEXACT` (`items/LCUEXACT/ITEM.md`), library block `lcuexact`. This file only defines;
it states and proves nothing. `QCertBench.LCUEXACT.Statement` states the item's claims about
these definitions. Later items (`belincomb`, `taylorsim`, `lcunonunit`, `mpfsim`, `dysonsim`,
`matpower`, `aggwsdp`, `gawgrad`) can build on this file, so every definition below is part of
the frozen statement.

## Sources

* G. H. Low, I. L. Chuang, *Hamiltonian simulation by qubitization*, Quantum 3, 163 (2019),
  arXiv:1610.06546v3 (library source `LC16`, registry key `arxiv:1610.06546`), §3.1, p. 8:
  **Lemma 5 (Standard-Form Encoding by a Linear Combination of Unitaries).** "Let `Ĝ` prepare the
  state `|G⟩_a = ∑_{j=1}^d √(α_j/‖α⃗‖₁)|j⟩_a` where `α_j ≥ 0`. Let `Û = ∑_{j=i}^d |j⟩⟨j|_a ⊗ Û_j`.
  These oracles encode the matrix `⟨G|Û|G⟩ = (1/‖α⃗‖₁) ∑_{j=1}^d α_j Û_j`." Its proof is Eq. (10),
  `(⟨G|_a ⊗ Î_s)Û(|G⟩_a ⊗ Î_s) = (⟨G|_a ⊗ Î_s)(∑_j √(α_j/‖α⃗‖₁)|j⟩_a ⊗ Û_j)
  = ∑_{j,k} (√(α_jα_k)/‖α⃗‖₁)⟨k|j⟩ ⊗ Û_j = (1/‖α⃗‖₁) ∑_j α_j Û_j`. "Encode" is the standard form
  of LC16 Definition 1 (item `BLOCKENC`'s `IsStandardForm`); Eq. (8) writes
  `‖α⃗‖₁ = ∑_j |α_j|`.
* J. van Apeldoorn, A. Gilyén, S. Gribling, R. de Wolf, *Quantum SDP-solvers: better upper and
  lower bounds*, Quantum 4, 230 (2020), arXiv:1705.01843v4 (library source `AGGW17`, registry
  key `arxiv:1705.01843`), Appendix B, p. 50: **Lemma 38 (LCU Lemma).** "Let `U_1, U_2, …, U_m`
  be unitaries on a Hilbert space `H`, and `L = ∑_{i=1}^m a_iU_i`, where `a ∈ ℝ^m_+ \ {0}`. Let
  `V = ∑_{i=1}^m |i⟩⟨i| ⊗ U_i` and `A ∈ ℂ^{m×m}` be a unitary such that
  `A|0⟩ = ∑_{i=1}^m √(a_i/‖a‖₁)|i⟩`. Then `L/‖a‖₁ = (⟨0| ⊗ I)(A† ⊗ I)V(A ⊗ I)(|0⟩ ⊗ I)`, i.e.,
  for every `|ψ⟩ ∈ H` we have `(A† ⊗ I)V(A ⊗ I)|0⟩|ψ⟩ = |0⟩(L/‖a‖₁)|ψ⟩ + |Φ^⊥⟩`, where the
  vector `|Φ^⊥⟩` satisfies `(|0⟩⟨0| ⊗ I)|Φ^⊥⟩ = 0`." A short proof follows.
* A. Gilyén, Y. Su, G. H. Low, N. Wiebe, arXiv:1806.01838v1 (library source `GSLW`), §4.3,
  p. 46, Lemma 52 (block `belincomb`, item 37, not this item): its SELECT is
  `W = ∑_{j=0}^{m−1} |j⟩⟨j| ⊗ U_j + ((I − ∑_{j=0}^{m−1} |j⟩⟨j|) ⊗ I_a ⊗ I_s)` on a `b`-qubit
  index register, with labels from `0`, and the identity on the unused labels.

Formulas checked against rendered PDF pages on 2026-10-28 (LC16 p. 8; AGGW17 p. 50;
GSLW p. 46).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are item `CIRCUIT`'s, in item `BLOCKENC`'s order: the index register (the
  ancilla) is the first `b` wires of a `b + s`-qubit register and the system the last `s`
  wires. The sources' Hilbert spaces `H` and `H_s` are `s` qubits.
* **Labels from `0`.** The source's term `i ∈ {1, …, m}` is `i − 1 : Fin m` here, and its index
  state `|i⟩` is the basis state `|x⟩` of the label `x` with `toNat x = i − 1` (`CIRCUIT`'s
  `toNat`, first wire most significant). The source's `|0⟩` is the all-zero label, which also
  carries the first term. This is GSLW Lemma 52's indexing.
* **Padding.** The index register has `b` qubits with `m ≤ 2^b`. PREPARE's state has amplitude
  `0` on the labels `toNat x ≥ m`, and SELECT applies `I` to the system there, as GSLW's `W`.
* **Weights** `a_i` are real; `‖a‖₁ = ∑_i |a_i|` (LC16 Eq. (8)).
-/

namespace QCertBench.LCUEXACT

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Kronecker

noncomputable section

variable {m s : ℕ}

/-- `‖a‖₁ = ∑_i |a_i|` (LC16 Eq. (8)). -/
def normOne (a : Fin m → ℝ) : ℝ :=
  ∑ i, |a i|

/-- The linear combination `L = ∑_i a_i U_i` of `s`-qubit operators. -/
def lcu (a : Fin m → ℝ) (U : Fin m → Op s) : Op s :=
  ∑ i, (a i : ℂ) • U i

/-- PREPARE's state `∑_i √(a_i/‖a‖₁)|i⟩` on a `b`-qubit index register: the label `x` has
amplitude `√(a_{toNat x}/‖a‖₁)` when `toNat x < m`, and `0` otherwise. -/
def prepState (b : ℕ) (a : Fin m → ℝ) : State b :=
  WithLp.toLp 2 fun x =>
    if h : toNat x < m then ((Real.sqrt (a ⟨toNat x, h⟩ / normOne a) : ℝ) : ℂ) else 0

/-- What SELECT applies to the system when the index register holds the label `x`:
`U_{toNat x}` when `toNat x < m`, and `I` on the unused labels (GSLW Lemma 52's `W`). -/
def selOp (U : Fin m → Op s) {b : ℕ} (x : Qubits b) : Op s :=
  if h : toNat x < m then U ⟨toNat x, h⟩ else 1

/-- SELECT, `V = ∑_x |x⟩⟨x| ⊗ selOp U x` on `b + s` qubits, the index register first: on the
labels `toNat x < m` it is the sources' `∑_i |i⟩⟨i| ⊗ U_i`. -/
def select (b : ℕ) (U : Fin m → Op s) : Op (b + s) :=
  reindex (Fin.appendEquiv b s) (Fin.appendEquiv b s) (∑ x : Qubits b, proj x ⊗ₖ selOp U x)

/-- `(A† ⊗ I) V (A ⊗ I)` for an operator `A` on the `b`-qubit index register and `V` on
`b + s` qubits (CIRCUIT's `embed` on the first `b` wires). -/
def lcuOp {b : ℕ} (A : Op b) (V : Op (b + s)) : Op (b + s) :=
  embed (Fin.castAddEmb s) Aᴴ * V * embed (Fin.castAddEmb s) A

end

end QCertBench.LCUEXACT
