import QCertBench.AA.Query

/-!
# ADAPTIVE: adaptive classical–quantum algorithms over black boxes (shared model)

Introduced by item `MEANSUBG` (`items/MEANSUBG/ITEM.md`, reading choices R2–R4) for the classical
reductions of Kothari–O'Donnell §4 (arXiv:2208.07544v1, pp. 25–32), where a classical controller
runs quantum programs one after another and chooses the next one from the measured outcomes
(binary search, repetition with a majority or a median, one draw followed by an estimate). It is
meant for reuse by later items.

## Model (each point is a reading choice listed in `ITEM.md`)

* An algorithm `Alg ι size acc α` with result type `α` is a finite tree. A leaf `ret a` returns
  `a`. A node `run n k Pr w next` runs the program `Pr` of item AA's query model on `n` qubits,
  started in `|0…0⟩` with the boxes `U`, measures the `k` wires `w` in the computational basis
  (item CIRCUIT's `measProj` and Born rule `prob`), and continues with `next x` on the outcome `x`.
  Programs, wires and the continuation are fixed before the boxes: the tree takes no box argument.
* Classical computation between runs is free and is part of the tree (the choice of `next`).
  Classical randomness, if an algorithm needs it, comes from measured quantum programs; the model
  has no separate coin.
* The law of a run is the bind of the Born laws along the tree: `probOf U E A` is the probability
  that the result satisfies `E`, written as nested finite sums (`outcomeProb` at each node). It is a
  probability when the boxes are unitary (item CIRCUIT's Born rule); the definition needs no
  normalization.
* The cost is counted from the programs: `maxQueries A` is the largest number of box calls
  (`Program.queries`, every form of every box) along any path of the tree, so it bounds the cost of
  every run, failing runs included.
* `bind` runs one algorithm and continues with another on its result; `repeat A t f` runs `A` `t`
  times in sequence, each run on fresh registers, and continues with `f` of the `t` results.
-/

namespace QCertBench.ADAPTIVE

open QCertBench.CIRCUIT QCertBench.Query

/-- **An adaptive algorithm** with result type `α` over the boxes `ι` (sizes `size`, access `acc`):
return a value, or run a program on `|0⟩`, measure some of its wires, and continue on the
outcome. -/
inductive Alg (ι : Type) (size : ι → ℕ) (acc : ι → Access) (α : Type) : Type where
  | ret (a : α) : Alg ι size acc α
  | run (n k : ℕ) (Pr : Program ι size acc n) (w : Fin k ↪ Fin n)
      (next : Qubits k → Alg ι size acc α) : Alg ι size acc α

variable {ι : Type} {size : ι → ℕ} {acc : ι → Access} {α β : Type}

noncomputable section

/-- The probability of the outcome `x` when `Pr` runs on `|0⟩` with the boxes `U` and the wires
`w` are measured. -/
def outcomeProb (U : ∀ i, Op (size i)) {n k : ℕ} (Pr : Program ι size acc n) (w : Fin k ↪ Fin n)
    (x : Qubits k) : ℝ :=
  prob (measProj w) (Pr.run U (ket 0)) x

namespace Alg

open Classical in
/-- **The law of a run**: the probability that the result satisfies `E`, with the boxes `U`. -/
def probOf (U : ∀ i, Op (size i)) (E : α → Prop) : Alg ι size acc α → ℝ
  | ret a => if E a then 1 else 0
  | run _ _ Pr w next => ∑ x, outcomeProb U Pr w x * probOf U E (next x)

/-- **The cost of every run**: the largest number of box calls along any path. -/
def maxQueries : Alg ι size acc α → ℕ
  | ret _ => 0
  | run _ _ Pr _ next => Pr.queries + Finset.univ.sup fun x => maxQueries (next x)

/-- Run `A`, then `f` on its result. -/
def bind : Alg ι size acc α → (α → Alg ι size acc β) → Alg ι size acc β
  | ret a, f => f a
  | run n k Pr w next, f => run n k Pr w fun x => bind (next x) f

/-- Run `A` `t` times in sequence, then `f` on the `t` results (`Fin.cons` order: the first run
gives the result at index `0`). -/
def «repeat» (A : Alg ι size acc α) : (t : ℕ) → ((Fin t → α) → Alg ι size acc β) → Alg ι size acc β
  | 0, f => f Fin.elim0
  | t + 1, f => bind A fun a => «repeat» A t fun as => f (Fin.cons a as)

end Alg

end

end QCertBench.ADAPTIVE
