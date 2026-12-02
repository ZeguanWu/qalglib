import QCertBench.AA.Query

/-!
# The state-preparation access model (definitions)

Library input block `stateprep`, introduced by item `QLSP` (`items/QLSP/ITEM.md`) on top of the
query model of item `AA` (`QCertBench.Query`) and the circuit model of item `CIRCUIT`. This file
only defines; it states and proves nothing. Later items (the linear-system solvers, state
preparation, QRAM, mean estimation) build on it, so every definition below is part of the frozen
statement of item `QLSP`.

## Sources

* A. W. Harrow, A. Hassidim, S. Lloyd, *Quantum algorithm for linear systems of equations*,
  arXiv:0811.3171v3 (library source `HHL`), App. A1, first paragraph: "we assume that there
  exists an efficiently-implementable unitary `B`, which when applied to `|initial⟩` produces the
  state `|b⟩`, possibly along with garbage in an ancilla register. We make no further assumption
  about `B` … Let `T_B` be the number of gates required to implement `B`. We neglect the
  possibility that `B` errs in producing `|b⟩` …". App. A, opening: "we write … `|b⟩` instead of
  `|b⟩|000…⟩` for the initial state".
* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`),
  §10.1, assumption 1: "We have a unitary that can prepare the vector `b` as an `n`-qubit quantum
  state `|b⟩ = (1/‖b‖) ∑_i b_i|i⟩` using a circuit of `B` 2-qubit gates. We also assume for
  simplicity that `‖b‖ = 1`."
* L. Lin, *Lecture Notes on Quantum Algorithms for Scientific Computation*, arXiv:2201.08309v1
  (library source `LL`), Eq. (4.35): "we have a unitary `U_b` such that (may require some work
  registers) `|b⟩ = U_b|0^n⟩`".
* D. Dervovic et al., *Quantum linear systems algorithms: a primer*, arXiv:1802.08227v1 (library
  source `DHM`), §3.2.2: "we simply assume that there exist a unitary operator `B` and an initial
  state `|initial⟩` such that `B|initial⟩^I = |b⟩^I` to perfect accuracy, requiring `T_B` gates to
  implement, where `B` is the qRAM oracle from section 2.9". §2.9 describes one implementation
  (a qRAM data structure with Grover–Rudolph loading); it is not modeled here.

## Model (each point is a reading choice listed in `items/QLSP/ITEM.md`, part S)

* **`B` is a black box** of the query model: a unitary on `n + g` qubits, the `n` qubits of
  `|b⟩` first and `g` garbage qubits after them (`g = 0` allowed). A theorem that uses state
  preparation holds for every such unitary (HHL: "We make no further assumption about `B`"), so
  `B` is a universally quantified hypothesis and is never implemented (AGENTS.md rule 3).
* **`|initial⟩` is `|0^{n+g}⟩`**, the all-zero basis state (Lin Lin's `|0^n⟩`).
* **Garbage is a product factor:** `B|0^{n+g}⟩ = |b⟩ ⊗ |γ⟩` for some state `γ` of the garbage
  qubits, which the algorithm does not know. Since `γ` is free, `|b⟩` is prepared up to a global
  phase.
* **Exact:** HHL "neglect[s] the possibility that `B` errs"; DHM "to perfect accuracy".
* **Access.** Which of `B†`, controlled `B` and controlled `B†` a program may call is the box's
  `Access` in the query model, fixed by each algorithm item from its own source; this file
  grants nothing.
* **Cost.** `B` costs `T_B` gates (HHL, DHM; de Wolf's `B` 2-qubit gates). `gateCost T P` charges
  each elementary gate instruction 1 and each call of box `i` (in any of the ways the access
  allows) `T i`, so `T_B` enters additively, once per call. Query counts stay `Program.queries`
  and `Program.calls` of the query model.
-/

namespace QCertBench.StatePrep

open QCertBench.CIRCUIT QCertBench.Query Matrix

noncomputable section

/-- **State preparation** (block `stateprep`; HHL App. A1, de Wolf §10.1, Lin Lin (4.35), DHM
§3.2.2): the unitary `B` on `n + g` qubits prepares the `n`-qubit state `b` from `|0^{n+g}⟩`,
possibly along with garbage `γ` on the last `g` qubits: `B|0^{n+g}⟩ = |b⟩ ⊗ |γ⟩`. -/
def IsStatePrep {n g : ℕ} (b : State n) (B : Op (n + g)) : Prop :=
  B ∈ unitaryGroup (Qubits (n + g)) ℂ ∧ ∃ γ : State g, act B (ket 0) = tensor b γ

variable {ι : Type} {size : ι → ℕ} {acc : ι → Access} {n : ℕ}

/-- The gate cost of one instruction when a call of box `i` costs `T i` gates: `1` for an
elementary gate, `T i` for any call of box `i` (`U`, `U†`, controlled `U`, controlled `U†`). -/
def instrCost (T : ι → ℕ) (i : Instr (QSym ι size acc) n) : ℕ :=
  Sum.elim (fun _ => 1) (fun s => T s.1) i.gate

/-- The gate cost of a program when a call of box `i` costs `T i` gates (HHL App. A1: `T_B`
gates for `B`): the sum of `instrCost T` over its instructions, computed from the same
instruction list as `Program.eval`. -/
def gateCost (T : ι → ℕ) (P : Program ι size acc n) : ℕ :=
  (List.map (instrCost T) P).sum

end

end QCertBench.StatePrep
