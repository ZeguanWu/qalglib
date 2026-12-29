import QAlgLib.PAULI.Model

/-!
# GKWCOUNT, part 1: Lemma A.5 and the part of Fact A.6 that its proof uses (statement)

Item `GKWCOUNT` (`items/GKWCOUNT/ITEM.md`), library block `gkwcount` (wave 12), family `USYN`.
This file states; it proves nothing. Part 2 of the item (Fact A.3, Lemma A.4, Theorem A.2,
Lemma 4.8 and the count) is not stated here.

## Sources

* D. Gosset, R. Kothari, K. Wu, *Quantum State Preparation with Optimal T-Count*,
  arXiv:2411.04790v3 (`GKW24`), Appendix A: Lemma A.5 (p. 35; restated and proved in §A.1,
  pp. 36–37) and Fact A.6 (p. 37).
* M. Beverland, E. Campbell, M. Howard, V. Kliuchnikov, *Lower bounds on the non-Clifford resources
  for quantum computations*, arXiv:1904.01124v2 (`BCHK20`): Proposition A.11 and the end of the proof
  of Lemma A.10 (p. 50), Proposition A.12 and Lemma A.13 (p. 51). GKW24 cites Fact A.6 from
  "[BCHK20, Proposition A.11 and Lemma A.13]".

Formulas checked against rendered pages on 2026-12-09: GKW24 pp. 23, 25, 32–37; BCHK20 pp. 49–51.

## Model

* Registers, states, operators, `tensor`, `ket` and `act` are item `CIRCUIT`'s. Wire `0` is the first
  tensor factor, so in `tensor u v` the register of `u` comes first; `|φ_λ⟩|0^m⟩` is
  `tensor (φ λ) (ketZero m)`.
* A **Clifford unitary** on `n` qubits is an element of item `PAULI`'s `cliffordGroup n`, the
  normalizer of the Pauli group in `U(2ⁿ)`. It contains every global phase.
* A **state** is a unit vector. A **set of states indexed by `S`** is a function `ι → State n` on an
  index type `ι`, which may be empty or infinite.
* **The single-qubit `Z` gate on the last qubit** of `k + 1` qubits is `zLast k`: the Pauli string
  with `Z` (label `3`) on wire `k` and `I` (label `0`) on the other wires.
* **`C₀ ⊗ |0⟩⟨0| + C₁ ⊗ |1⟩⟨1|`** is `blockLast C₀ C₁`: `C₀` and `C₁` act on the first `k` wires,
  the projectors on the last wire. The two registers are joined as in `CIRCUIT`'s `controlled`.

## Claims

* `FactA6`: Fact A.6 without its claim that `C₁` is Clifford (see below).
* `LemmaA5`: Lemma A.5 as printed.
* `Statement`: both.

## Where the statement differs from the printed claims

* **Fact A.6** (p. 37) says that `C₀` and `C₁` are both `(K − 1)`-qubit Clifford unitaries. The cited
  proof shows it for `C₀` only: BCHK20 p. 50 writes `C_n = |0⟩⟨0| ⊗ C_{n−1} + |1⟩⟨1| ⊗ C'_{n−1}`
  (Proposition A.11), states in (38) only that `C_{n−1}`, the block of `|0⟩`, is Clifford, and proves
  that by Lemma A.13. Neither source writes a proof for `C'_{n−1}` (a short derivation is recorded in
  `ITEM.md`), so the claim about `C₁` is left out of the target (AGENTS.md §2 rule 5); `C₁` is only a
  matrix here. The proof of Lemma A.5 uses only `C₀` ((106)–(107)). BCHK20 has the distinguished
  qubit first, GKW24 last; the statement follows GKW24.
-/

namespace QAlgLib.GKWCOUNT

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI
open scoped Kronecker

noncomputable section

/-- **The single-qubit `Z` gate on the last qubit** (GKW24 p. 36) of a register of `k + 1` qubits:
the Pauli string that is `Z` on wire `k` and `I` on the other wires. -/
def zLast (k : ℕ) : Op (k + 1) :=
  pauliString (Function.update (fun _ => 0) (Fin.last k) 3)

/-- **`C₀ ⊗ |0⟩⟨0| + C₁ ⊗ |1⟩⟨1|`** (GKW24 Fact A.6, p. 37) on `k + 1` qubits: `C₀` and `C₁` on the
first `k` wires, the projectors `|0⟩⟨0|` and `|1⟩⟨1|` on the last wire. -/
def blockLast {k : ℕ} (C₀ C₁ : Op k) : Op (k + 1) :=
  reindex (Fin.appendEquiv k 1) (Fin.appendEquiv k 1) (C₀ ⊗ₖ proj ![0] + C₁ ⊗ₖ proj ![1])

/-- **Fact A.6** (GKW24 p. 37, cited from BCHK20 Proposition A.11 and Lemma A.13): "Assume `C` is a
`K`-qubit Clifford unitary commuting with the single-qubit `Z` gate on the last qubit. Then
`C = C₀ ⊗ |0⟩⟨0| + C₁ ⊗ |1⟩⟨1|`, where `C₀, C₁` are `(K − 1)`-qubit Clifford unitaries."

Here `K = k + 1`. Only `C₀` is claimed to be Clifford: BCHK20 (38) states and proves it only for the
block of `|0⟩`, and the proof of Lemma A.5 uses only `C₀`. -/
def FactA6 : Prop :=
  ∀ (k : ℕ) (C : UOp (k + 1)), C ∈ cliffordGroup (k + 1) →
    (C : Op (k + 1)) * zLast k = zLast k * (C : Op (k + 1)) →
    ∃ C₀ ∈ cliffordGroup k, ∃ C₁ : Op k, (C : Op (k + 1)) = blockLast (C₀ : Op k) C₁

/-- **Lemma A.5** (GKW24 p. 35; restated and proved on pp. 36–37): "Let `{|φ_λ⟩}_{λ∈S}` and
`{|ψ_λ⟩}_{λ∈S}` be two sets of `n`-qubit states indexed by `S`. Let `C'` be an `(n + m)`-qubit
Clifford unitary where `m ≥ 0` is an integer. Assume `|ψ_λ⟩|0^m⟩ = C'(|φ_λ⟩|0^m⟩)` holds for all
`λ ∈ S`. (90) Then there exists an `n`-qubit Clifford unitary `C` such that `|ψ_λ⟩ = C|φ_λ⟩` for all
`λ ∈ S`." -/
def LemmaA5 : Prop :=
  ∀ (n m : ℕ) {ι : Type} (φ ψ : ι → State n) (C' : UOp (n + m)), C' ∈ cliffordGroup (n + m) →
    (∀ i, ‖φ i‖ = 1) → (∀ i, ‖ψ i‖ = 1) →
    (∀ i, tensor (ψ i) (ketZero m) = act (C' : Op (n + m)) (tensor (φ i) (ketZero m))) →
    ∃ C ∈ cliffordGroup n, ∀ i, ψ i = act (C : Op n) (φ i)

/-- **The statement of part 1** of item `GKWCOUNT`. -/
def Statement : Prop :=
  FactA6 ∧ LemmaA5

end

end QAlgLib.GKWCOUNT
