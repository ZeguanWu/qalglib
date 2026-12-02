import QCertBench.BLOCKENC.Model

/-!
# BEPROD: products of block-encoded matrices (definitions)

Item `BEPROD` (`items/BEPROD/ITEM.md`), library block `beprod`, a target of the BE family. This file
only defines; it states and proves nothing. `QCertBench.BEPROD.Statement` states the item's claims
about these definitions. Later items (`dysonsim`, `glssolver`) can build on this file, so every
definition below is part of the frozen statement.

## Source

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond: exponential
improvements for quantum matrix arithmetics*, arXiv:1806.01838v1 (library source `GSLW`, registry key
`arxiv:1806.01838`), §4.4, p. 47: Lemma 53's operator `(I_b ⊗ U)(I_a ⊗ V)`, with footnote 25: "The
identity operators act on each others ancilla qubits, which is hard to express properly using simple
tensor notation, but the reader should read this tensor product this way."

Formula and footnote checked against the rendered PDF page on 2026-10-31 (GSLW p. 47).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are item `CIRCUIT`'s, with item `BLOCKENC`'s ancilla first: `U` acts on `a + s`
  qubits, `V` on `b + s` qubits, and their product on `a + b + s` qubits, whose first `a` wires are
  `U`'s ancillas, whose next `b` wires are `V`'s ancillas, and whose last `s` wires are the shared
  system. This is the footnote's reading: each identity acts on the other operator's ancillas.
* **Lemma 54 and Corollary 55** reuse the ancillas, so their products are matrix products on
  `a + s` qubits and need no definition here.
-/

namespace QCertBench.BEPROD

open QCertBench.CIRCUIT

noncomputable section

/-- The wires of `U` in `a + b + s` qubits: its `a` ancillas are the first `a` wires, and its `s`
system qubits are the last `s` wires. Wires `a, …, a + b − 1` are skipped. -/
def wiresU (a b s : ℕ) : Fin (a + s) ↪ Fin (a + b + s) where
  toFun i := if i.val < a then ⟨i.val, by have := i.isLt; omega⟩
    else ⟨i.val + b, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    by_cases hi : i.val < a <;> by_cases hj : j.val < a <;>
      simp only [hi, hj, ↓reduceIte, Fin.mk.injEq] at h <;> apply Fin.ext <;> omega

/-- The wires of `V` in `a + b + s` qubits: its `b` ancillas are wires `a, …, a + b − 1`, and its
`s` system qubits are the last `s` wires. Wires `0, …, a − 1` are skipped. -/
def wiresV (a b s : ℕ) : Fin (b + s) ↪ Fin (a + b + s) where
  toFun j := ⟨a + j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j h
    simp only [Fin.mk.injEq] at h
    apply Fin.ext
    omega

/-- **GSLW Lemma 53's operator** `(I_b ⊗ U)(I_a ⊗ V)` on `a + b + s` qubits (footnote 25): `V` acts
first, on its `b` ancillas and the system, then `U`, on its `a` ancillas and the system. -/
def prodOp {a b s : ℕ} (U : Op (a + s)) (V : Op (b + s)) : Op (a + b + s) :=
  embed (wiresU a b s) U * embed (wiresV a b s) V

end

end QCertBench.BEPROD
