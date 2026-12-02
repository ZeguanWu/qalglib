import QCertBench.BESPARSE.Model

/-!
# BESPARSE: block-encoding of sparse-access matrices, GSLW Lemma 48 (statement)

Item `BESPARSE` (`items/BESPARSE/ITEM.md`), library block `besparse`, a target of the BE family, which
uses `blockenc`, `begram`, `sparse`, `crot` and `uncompute`. The definitions are in
`QCertBench.BESPARSE.Model`, `QCertBench.BLOCKENC.Model` and `QCertBench.HAMSIM.Sparse`. This file
states; it proves nothing. `QCertBench.BESPARSE.Main` proves `statement : Statement`.

## Source

GSLW (arXiv:1806.01838v1) **Lemma 48** (p. 43), quoted in `QCertBench.BESPARSE.Model`, ends: "Then
we can implement a `(√(s_r s_c), w + 3, ε)`-block-encoding of `A` with a single use of `O_r, O_c`, two
uses of `O_A` and additionally using `O(w + log^{2.5}(s_r s_c/ε))` one and two qubit gates while using
`O(b, log^{2.5}(s_r s_c/ε))` ancilla qubits." Its proof (pp. 43–44) builds `V_L := O_r(I ⊗ D_{s_r})SWAP`
and `V_R := O_c(D_{s_c} ⊗ I)` with `D_s : |0⟩ → ∑_{k=1}^s |k⟩/√s`, "in the spirit of Lemma 47",
then `U_L := I_1 ⊗ V_L` and `U_R`: `I_1 ⊗ V_R`, a query of `O_A`, the single-qubit gate
`|0⟩ → a_ij|0⟩ + √(1 − |a_ij|²)|1⟩` on the first qubit, and "one more use of `O_A`" to uncompute,
which gives `U_R : |0⟩^{w+3}|j⟩ → ∑_ℓ (a_{c_ℓj j}|0⟩ + √(1 − |a_{c_ℓj j}|²)|1⟩)|c_ℓj⟩|j⟩/√s_c`.
Formulas checked against rendered PDF pages on 2026-11-03.

## Reading (each point is a reading choice listed in `ITEM.md`)

* **The algorithm** is a query algorithm (`QAlg`) on `(w + 3) + w + b` qubits, chosen before `A`
  and the oracles from `w, s_r, s_c, b` and the public decoding `dec`. Its first `w + 3` wires are the
  ancilla of the block-encoding, the next `w` the system, and the last `b` a work register.
* **Uses.** It calls `O_r†` once, `O_c` once, `O_A` once and `O_A†` once, and nothing else
  (`lemma48Calls`): four queries.
* **Exact.** With exact descriptions (footnote 22) and an exact controlled rotation, which the query
  model allows as a fixed unitary, the block-encoding has error `0`, so it is a
  `(√(s_r s_c), w + 3, ε)`-block-encoding for every `ε ≥ 0` (BLOCKENC's `IsBlockEncoding` with
  `ε = 0`).
* **The work register** of `b` qubits starts in `|0^b⟩` and is returned to `|0^b⟩` for every input,
  jointly with the rest: the algorithm acts as `U ⊗ I` on it, with `U` the block-encoding.
* **`1 ≤ s_r, s_c`**: `D_0` and `α = √(s_r s_c) = 0` have no meaning (Definition 43 has `α > 0`).
* **Out of the target** (rule 5): the gate count `O(w + log^{2.5}(s_r s_c/ε))` and the
  `log^{2.5}` ancilla count rest on "it is known" (`D_s` in `O(w)` gates) and on [BCK15] for the
  rotation (issue BE-2).
-/

namespace QCertBench.BESPARSE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.Sparse QCertBench.BLOCKENC
  Matrix

noncomputable section

/-- **GSLW Lemma 48**, with its query counts and without its gate count (issue BE-2). For all `w`,
`s_r, s_c ≥ 1`, `b` and every public decoding `dec` of the `b`-bit descriptions, there is a query
algorithm `P` on `(w + 3) + w + b` qubits, chosen before the oracles, that calls `O_r†`, `O_c`, `O_A`
and `O_A†` once each and nothing else, such that for every `A ∈ ℂ^{2^w×2^w}` that is `s_r`-row-sparse
and `s_c`-column-sparse with `|a_ij| ≤ 1`, and all oracles `O_r, O_c, O_A` with the printed actions,
there is a `(w + 3) + w`-qubit unitary `U` that is a `(√(s_r s_c), w + 3, 0)`-block-encoding of `A`,
and `P` maps `|x⟩|0^b⟩` to `(U|x⟩)|0^b⟩` for every state `x`. -/
def Lemma48 : Prop :=
  ∀ (w sr sc b : ℕ) (dec : Qubits b → ℂ), 1 ≤ sr → 1 ≤ sc →
    ∃ P : QAlg Box (size w b) access (w + 3 + w + b),
      (∀ i c, calls i c P = lemma48Calls i c) ∧ P.queries = 4 ∧
      ∀ (A : Op w) (Or Oc : Op ((1 + w) + (1 + w))) (OA : Op (w + w + b)),
        (∀ i j, ‖A i j‖ ≤ 1) → IsRowSparse sr A → IsColSparse sc A →
        IsRowIndexOracle sr A Or → IsColIndexOracle sc A Oc → IsEntryOracle dec A OA →
        ∃ U : Op (w + 3 + w),
          IsBlockEncoding (Real.sqrt ((sr : ℝ) * sc)) (w + 3) 0 A U ∧
          ∀ x : State (w + 3 + w),
            act (P.eval (boxes Or Oc OA)) (tensor x (ket (0 : Qubits b))) =
              tensor (act U x) (ket (0 : Qubits b))

/-- The statement of item `BESPARSE`. -/
def Statement : Prop :=
  Lemma48

end

end QCertBench.BESPARSE
