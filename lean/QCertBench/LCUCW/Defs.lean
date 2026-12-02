import QCertBench.LCU2.Defs
import QCertBench.BLOCKENC.Model

/-!
# LCUCW: linear combination of unitaries (definitions)

Item `LCUCW` (`items/LCUCW/ITEM.md`), library block `lcucw`, the target of family `LCU`. This file
only defines; it states and proves nothing. `QCertBench.LCUCW.Statement` states the item's claims.

## Source

A. M. Childs, N. Wiebe, arXiv:1202.5822v1 (library source `CW12`), **Theorem 3** with its proof,
Eqs. (5)–(10) (p. 3), built on Lemma 2 (item LCU2). Checked against the rendered page 3 on
2026-11-10.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Ancilla layers.** A register with `j` ancilla layers over a base of `m` qubits has `layers m j`
  qubits, `1 + (1 + ⋯ + m)`: each two-term addition puts one new ancilla in front (wire `0`), as item
  LCU2's `protocol` does. `lift m j M` is `I ⊗ M` (the identity on the `j` ancillas), `zeros m j ψ`
  is `|0⟩^{⊗j} ⊗ ψ`, `blockAll m j M` is `(⟨0|^{⊗j} ⊗ I) M (|0⟩^{⊗j} ⊗ I)`, and `pZero m j` projects
  every ancilla of the `j` layers onto `|0⟩`.
* **Sums by repeated addition** (the proof's "`(((U₁ + U₂) + U₃) + U₄)`"). For terms `(c_i, U_i)`
  with `c_i > 0`, `chain` adds them in order, each addition being LCU2's `protocol` with
  `κ = (c₁ + ⋯ + c_{i−1})/c_i`, the partial-sum circuit as `U_a` (measurement deferred) and
  `I ⊗ U_i` as `U_b`. It is written on the reversed list, the last term first.
* **Theorem 3's algorithm** (`algo`). `A` is the chain of the positive terms `(C_q, U_q)`, `B` the
  chain of the negative terms `(|C_q|, U_q)` built over `A`'s register, and one subtraction:
  LCU2's `protocol κ (I ⊗ W_A) (−W_B)` with `κ = ∑_{C_q>0} C_q / ∑_{C_q<0} |C_q|` (`kappa`).
* **Measurements** (`meas3`). "We measure each of the control qubits for the addition steps.
  Finally, if all the measurement results are zero …, we measure the control qubit for the
  subtraction step": outcome `0` (all zero: success), `1` (additions zero, subtraction `1`: failing
  the subtraction), `2` (some addition ancilla nonzero: failing an addition), a projective
  measurement read with item CIRCUIT's `prob` and `post`.
* **One sign** (`chainAbs`, `meas2`): when all `C_q` have the same sign there is no subtraction; the
  algorithm is the chain of `(|C_q|, U_q)`.
-/

namespace QCertBench.LCUCW

open Matrix QCertBench.CIRCUIT QCertBench.LCU2

noncomputable section

/-! ## Ancilla layers -/

/-- `j` ancilla layers over `m` qubits: `1 + (1 + ⋯ + m)`. -/
def layers (m : ℕ) : ℕ → ℕ
  | 0 => m
  | j + 1 => 1 + layers m j

/-- `I ⊗ M`: the operator `M` on the base, the identity on the `j` ancillas. -/
def lift (m : ℕ) : (j : ℕ) → Op m → Op (layers m j)
  | 0, M => M
  | j + 1, M => embed (Fin.natAddEmb 1) (lift m j M)

/-- `(⟨0|^{⊗j} ⊗ I) M (|0⟩^{⊗j} ⊗ I)`: BLOCKENC's `block` one layer at a time, outermost first. -/
def blockAll (m : ℕ) : (j : ℕ) → Op (layers m j) → Op m
  | 0, M => M
  | j + 1, M => blockAll m j (BLOCKENC.block (a := 1) M)

/-- `|0⟩^{⊗j} ⊗ ψ`. -/
def zeros (m : ℕ) : (j : ℕ) → State m → State (layers m j)
  | 0, ψ => ψ
  | j + 1, ψ => tensor (ket 0) (zeros m j ψ)

/-- The projection onto `|0⟩` on every ancilla of the `j` layers (the identity on the base). -/
def pZero (m : ℕ) : (j : ℕ) → Op (layers m j)
  | 0 => 1
  | j + 1 => embed (Fin.castAddEmb (layers m j)) (proj 0) * embed (Fin.natAddEmb 1) (pZero m j)

/-! ## Sums by repeated addition -/

/-- The sum of the weights of a list of terms. -/
def wsum {m : ℕ} (L : List (ℝ × Op m)) : ℝ :=
  (L.map Prod.fst).sum

/-- `∑_i c_i U_i` for a list of terms `(c_i, U_i)`. -/
def lcomb {m : ℕ} (L : List (ℝ × Op m)) : Op m :=
  (L.map fun t => ((t.1 : ℝ) : ℂ) • t.2).sum

/-- The number of additions for a list of terms: its length minus one. -/
def nAdd {m : ℕ} : List (ℝ × Op m) → ℕ
  | [] => 0
  | [_] => 0
  | _ :: y :: L => nAdd (y :: L) + 1

/-- **CW12 proof of Theorem 3**, "`(((U₁ + U₂) + U₃) + U₄)`", on the reversed list (last term first):
a single term is its unitary; `t :: L` adds `t` to the chain of `L` with LCU2's `protocol`, weight
`κ = w(L)/c_t`, the chain of `L` (all its ancillas included) zero-controlled and `I ⊗ U_t`
controlled. -/
def chain (m : ℕ) : (L : List (ℝ × Op m)) → Op (layers m (nAdd L))
  | [] => 1
  | [t] => t.2
  | t :: y :: L => protocol (wsum (y :: L) / t.1) (chain m (y :: L)) (lift m (nAdd (y :: L)) t.2)

/-! ## The terms of `V = ∑_q C_q U_q` -/

section Terms

variable {n K : ℕ} (C : Fin K → ℝ) (U : Fin K → Op n)

/-- `V = ∑_q C_q U_q`. -/
def vOp : Op n :=
  ∑ q, ((C q : ℝ) : ℂ) • U q

/-- `‖C‖₁ = ∑_q |C_q|`. -/
def cNorm : ℝ :=
  ∑ q, |C q|

/-- `κ = (∑_{C_q>0} C_q) / (∑_{C_q<0} |C_q|)` (Theorem 3, as printed). -/
def kappa : ℝ :=
  (∑ q, if 0 < C q then C q else 0) / (∑ q, if C q < 0 then |C q| else 0)

/-- The positive terms `(C_q, U_q)`, `C_q > 0`, in index order. -/
def posTerms : List (ℝ × Op n) :=
  ((List.finRange K).filter fun q => decide (0 < C q)).map fun q => (C q, U q)

/-- The negative terms `(|C_q|, U_q)`, `C_q < 0`, in index order. -/
def negTerms : List (ℝ × Op n) :=
  ((List.finRange K).filter fun q => decide (C q < 0)).map fun q => (|C q|, U q)

/-- All terms `(|C_q|, U_q)` in index order (one sign). -/
def absTerms : List (ℝ × Op n) :=
  (List.finRange K).map fun q => (|C q|, U q)

/-- The additions building `A`. -/
def aLen : ℕ :=
  nAdd (posTerms C U).reverse

/-- `A`'s register: its ancillas over the system. -/
def baseB : ℕ :=
  layers n (aLen C U)

/-- `W_A`, the circuit that implements `A` (measurements deferred). -/
def chainA : Op (baseB C U) :=
  chain n (posTerms C U).reverse

/-- The negative terms with their unitaries on `A`'s register (`I ⊗ U_q`). -/
def negLift : List (ℝ × Op (baseB C U)) :=
  (negTerms C U).map fun t => (t.1, lift n (aLen C U) t.2)

/-- The additions building `B`. -/
def bLen : ℕ :=
  nAdd (negLift C U).reverse

/-- `W_B`, the circuit that implements `B`, over `A`'s register. -/
def chainB : Op (layers (baseB C U) (bLen C U)) :=
  chain (baseB C U) (negLift C U).reverse

/-- **Theorem 3's algorithm** before the measurements: the subtraction `κA − B` as LCU2's `protocol`
with `U_a = I ⊗ W_A` and `U_b = −W_B`. -/
def algo : Op (1 + layers (baseB C U) (bLen C U)) :=
  protocol (kappa C) (lift (baseB C U) (bLen C U) (chainA C U)) (-chainB C U)

/-- The input `|0⟩|0…0⟩|0…0⟩|ψ⟩`. -/
def input (ψ : State n) : State (1 + layers (baseB C U) (bLen C U)) :=
  tensor (ket 0) (zeros (baseB C U) (bLen C U) (zeros n (aLen C U) ψ))

/-- All addition ancillas (of `B` and of `A`) in `|0⟩`. -/
def addZero : Op (layers (baseB C U) (bLen C U)) :=
  pZero (baseB C U) (bLen C U) * lift (baseB C U) (bLen C U) (pZero n (aLen C U))

/-- The measurement: `0` all ancillas zero (success); `1` additions zero and subtraction ancilla `1`
(failing the subtraction); `2` some addition ancilla nonzero (failing an addition). -/
def meas3 : Fin 3 → (State (1 + layers (baseB C U) (bLen C U)) →L[ℂ]
    State (1 + layers (baseB C U) (bLen C U))) :=
  ![act (embed (Fin.castAddEmb _) (proj 0) * embed (Fin.natAddEmb 1) (addZero C U)),
    act (embed (Fin.castAddEmb _) (proj 1) * embed (Fin.natAddEmb 1) (addZero C U)),
    act (1 - embed (Fin.natAddEmb 1) (addZero C U))]

/-- The operator applied on success: the block with every ancilla in `|0⟩`. -/
def blockFull : Op n :=
  blockAll n (aLen C U) (blockAll (baseB C U) (bLen C U) (BLOCKENC.block (a := 1) (algo C U)))

/-- **One sign**: the chain of all terms `(|C_q|, U_q)`, no subtraction. -/
def chainAbs : Op (layers n (nAdd (absTerms C U).reverse)) :=
  chain n (absTerms C U).reverse

/-- Its measurement: `0` all ancillas zero (success), `1` failing an addition. -/
def meas2 : Fin 2 → (State (layers n (nAdd (absTerms C U).reverse)) →L[ℂ]
    State (layers n (nAdd (absTerms C U).reverse))) :=
  ![act (pZero n _), act (1 - pZero n _)]

end Terms

end

end QCertBench.LCUCW
