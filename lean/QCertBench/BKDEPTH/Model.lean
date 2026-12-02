import QCertBench.CIRCTOPATTERN.Model
import QCertBench.CLUSTER.Model

/-!
# BKDEPTH: the depth of patterns and of circuits (definitions)

Item `BKDEPTH` (`items/BKDEPTH/ITEM.md`), library block `bkdepth` (family MBUNIV). This file only
defines; `QCertBench.BKDEPTH.Statement` states the item's claims. Every definition below is part of
the frozen statement.

## Source

A. Broadbent, E. Kashefi, *Parallelizing quantum circuits*, arXiv:0704.1736v1 (library source
`BK09`):
* §2.1, p. 4: "The size of a circuit is the number of gates and its depth is the largest number of
  gates on any input-output path. Equivalently, the depth is the number of layers that are required
  for the parallel execution of the circuit, where a qubit can be involved in at most one interaction
  per layer";
* §3, p. 6: "The total depth of a pattern in standard form is the sum of the depths of the
  preparation and computation parts";
* §3.1, p. 7: the preparation depth, Lemma 3.1 and its proof ("At each timestep, a given qubit can
  interact with at most one other qubit … the entire preparation corresponds to an edge colouring of
  the entanglement graph"), and the 2D cluster ("the two-dimensional grid (called cluster state)");
* §3.2, pp. 7–8: Definitions 3.2–3.3 (item SIGNALSHIFT's `ExecArc` and `qdepth`), and p. 8 on wild
  patterns ("the depth of a wild pattern is the longest path in the execution digraph except that we
  allow a sequence of `E` commands to be parallelized");
* §4, Theorem 4.1 and its proof, p. 9 ("`𝒫*` depth is actually the sum of the depths of its standard
  parts");
* §7, Eqs. (13)–(14), p. 17, and Theorem 7.9, p. 21 (item CIRCTOPATTERN's translation);
* §8.1, Lemma 8.10, p. 27 (the parity unitary `U_p`).

Formulas checked against rendered PDF pages on 2026-11-12 (pp. 4, 6–9, 17–18, 21, 27).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Patterns** are item PATTERN's, rewriting is item STANDARD's (run order: first command first),
  and a pattern "in standard form" is one whose command list is in item STANDARD's `EMC` form
  (BK09 p. 4: preparation, entanglement, measurement, correction; the preparations elided).
* **The preparation depth** (`prepDepth`, BK09 §3.1): the least number of timesteps of a schedule
  of the entangling commands in which each qubit takes part in at most one `E` per timestep, the
  edge colouring of Lemma 3.1's proof, one colour per command (`χ′(G)` when no pair of qubits is
  entangled twice).
* **The 2D cluster**: qubits are the sites of `ℤ²` and the entangling commands join neighbouring
  sites (item CLUSTER's `Site 2` and `lattice 2`).
* **The depth of a standard pattern** (`stdDepth`, BK09 p. 6): its preparation depth plus its
  quantum computation depth (Definition 3.3, item SIGNALSHIFT's `qdepth`).
* **The depth of a wild pattern** (`wildDepth`, BK09 p. 8 and the proof of Theorem 4.1): the least
  sum of the depths of its standard parts, over the ways to cut its command sequence into
  consecutive parts in `EMC` form; each part is read on the computation space of the pattern.
* **Circuits** are item CIRCUIT's instruction lists. **The depth of a circuit** (`circDepth`,
  BK09 §2.1) is the largest number of gates on a path: instructions in time order, consecutive ones
  acting on a common wire.
* **The gates of Lemma 8.10** (`UGate`) are all unitary operators on `k` qubits; the claim bounds
  their arity by `2`.
-/

namespace QCertBench.BKDEPTH

open QCertBench.CIRCUIT QCertBench.PATTERN QCertBench.STANDARD QCertBench.SIGNALSHIFT
  QCertBench.OPENGRAPH QCertBench.JUNIV QCertBench.CIRCTOPATTERN

noncomputable section

universe u

/-! ## Preparation depth (BK09 §3.1) -/

section Patterns

variable {Q : Type u} [DecidableEq Q]

/-- The qubit pair `(i, j)` of an entangling command `E_ij` (`none` for the other commands). -/
def entOf : Cmd Q → Option (Q × Q)
  | .E i j _ => some (i, j)
  | _ => none

/-- The entangling commands of a command list, as their qubit pairs, in order. -/
def entPairs (l : List (Cmd Q)) : List (Q × Q) :=
  l.filterMap entOf

/-- **A preparation schedule** (BK09 §3.1, proof of Lemma 3.1: "At each timestep, a given qubit
can interact with at most one other qubit … Assign a colour to each timestep and colour the edge in
the entanglement graph `G` accordingly"): the timesteps, in order, each the list of the entangling
commands (as qubit pairs) run at that timestep; together they are the entangling commands of `l`,
each once (a permutation), and the commands of one timestep act on pairwise disjoint qubits. -/
def IsPrepSchedule (l : List (Cmd Q)) (steps : List (List (Q × Q))) : Prop :=
  steps.flatten.Perm (entPairs l) ∧
    ∀ L ∈ steps, L.Pairwise (fun p q => Disjoint ({p.1, p.2} : Finset Q) {q.1, q.2})

/-- **The preparation depth** (BK09 §3.1): the least number of timesteps of a preparation schedule
of the entangling commands of `l`. -/
def prepDepth (l : List (Cmd Q)) : ℕ :=
  sInf {m | ∃ steps, IsPrepSchedule l steps ∧ steps.length = m}

/-- **The degree of a qubit in the entanglement graph** of a command list (BK09 §3.1; item
OPENGRAPH's `edgesIn`: the graph has an edge `{i, j}` for each pair entangled by some `E_ij`): the
number of edges at `v`. -/
def entDegree (l : List (Cmd Q)) (v : Q) : ℕ :=
  ((edgesIn l).filter (fun e => v ∈ e)).card

/-! ## The depth of standard and wild patterns (BK09 §§3–4) -/

/-- **The depth of a pattern in standard form** (BK09 p. 6: "The total depth of a pattern in
standard form is the sum of the depths of the preparation and computation parts"): the preparation
depth plus the quantum computation depth (Definition 3.3, item SIGNALSHIFT's `qdepth`). -/
def stdDepth (P : Pattern Q) : ℕ :=
  prepDepth P.cmds + qdepth P

/-- The depth of a part of a command sequence: the part, a command list, as a pattern in standard
form on the computation space `V` (its inputs and outputs play no role in the depth). -/
def partDepth (V : Finset Q) (l : List (Cmd Q)) : ℕ :=
  stdDepth ⟨V, ∅, ∅, l⟩

/-- **The depth of a wild pattern** (BK09 p. 8 and the proof of Theorem 4.1: "`𝒫*` depth is
actually the sum of the depths of its standard parts"): the least sum of the depths of the parts,
over the ways to cut the command sequence into consecutive parts (at least one) in `EMC` form. -/
def wildDepth (P : Pattern Q) : ℕ :=
  sInf {d | ∃ parts : List (List (Cmd Q)), parts ≠ [] ∧ parts.flatten = P.cmds ∧
    (∀ s ∈ parts, EMC s) ∧ d = (parts.map (partDepth P.V)).sum}

end Patterns

/-! ## The depth of a circuit (BK09 §2.1) -/

section Circuits

variable {G : ℕ → Type} {n : ℕ}

/-- Two instructions act on a common wire. -/
def Instr.Meets (g h : Instr G n) : Prop :=
  ∃ a b, g.wires a = h.wires b

/-- **A path of gates** (BK09 §2.1, "an input-output path"): positions of instructions in time
order, consecutive ones acting on a common wire. -/
def IsGatePath (C : Circuit G n) (π : List (Fin C.length)) : Prop :=
  π.IsChain (fun p q => p < q ∧ Instr.Meets C[p] C[q])

/-- **The depth of a circuit** (BK09 §2.1: "its depth is the largest number of gates on any
input-output path"): the largest number of instructions on a path of gates. -/
def circDepth (C : Circuit G n) : ℕ :=
  sSup {k | ∃ π, IsGatePath C π ∧ π.length = k}

/-- **One `J` gate**: the circuit `J(α)` on one wire (BK09 §7; item JUNIV's `JGate`). -/
def singleJ (α : ℝ) : Circuit JGate 1 :=
  [⟨JGate.J α, Function.Embedding.refl (Fin 1)⟩]

end Circuits

/-! ## The parity unitary (BK09 Lemma 8.10) -/

/-- **The gates of Lemma 8.10**: the unitary operators on `k` qubits (BK09 p. 27: "any circuit
consisting of 1- and 2-qubit gates"; the claim bounds the arity). -/
abbrev UGate (k : ℕ) : Type :=
  {U : Op k // U ∈ Matrix.unitaryGroup (Qubits k) ℂ}

/-- The operator of a gate of `UGate`. -/
def uGateOp (k : ℕ) (g : UGate k) : Op k :=
  g.1

/-- **The parity map** on basis states (BK09 Lemma 8.10): `x ↦ (x₁, …, x_{n−1}, ⊕ᵢ xᵢ)`; the last
wire is `n − 1`. -/
def parityMap (n : ℕ) (x : Qubits n) : Qubits n :=
  fun i => if i.val + 1 = n then ∑ j, x j else x i

/-- **The parity unitary** (BK09 Lemma 8.10: `U_p |x₁, x₂, …, x_n⟩ = |x₁, x₂, …, x_{n−1}, ⊕ᵢ xᵢ⟩`):
the operator sending `|y⟩` to `|parityMap n y⟩`. -/
def parityOp (n : ℕ) : Op n :=
  Matrix.of fun x y => if x = parityMap n y then 1 else 0

end

end QCertBench.BKDEPTH
