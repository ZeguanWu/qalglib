import QCertBench.QROM.Statement

/-!
# BBQRAM: the bucket-brigade quantum RAM (definitions)

Item `BBQRAM` (`items/BBQRAM/ITEM.md`), library block `bbqram`, a target of family `QRAM`. This file
only defines; `QCertBench.BBQRAM.Statement` states the item's claims. Both files are frozen.

## Source

V. Giovannetti, S. Lloyd, L. Maccone, *Quantum random access memory*, Phys. Rev. Lett. 100, 160501
(2008), arXiv:0708.1879v2 (library source `GLM08`): Eq. (1) (p. 1), Fig. 1 and the conventional
qRAM (p. 2), the bucket brigade with Fig. 2 (pp. 2–3), and its quantum version (p. 3). The letter
states no theorem; it describes a construction and argues for it.

## Model (each point is a reading choice in `ITEM.md`)

* **The bifurcation graph** (Fig. 1). `n` levels of switches, levels `0, …, n-1`, root at level `0`;
  the `N = 2^n` memory cells sit below level `n-1`. A node at level `k` is named by the `k` bits of
  the route from the root to it (`0` = left, `1` = right): `Node n = Σ k : Fin n, Qubits k`. There
  are `2^n - 1` nodes.
* **Addresses** are CIRCUIT's labels `a : Qubits n`. Bit `a k` is the route at level `k` ("an
  address register 010.. is interpreted as 'left at the 0th level, right at the first level, left
  at the second'", p. 2), so the cell reached is `toNat a`, first bit most significant: Fig. 2's
  address `010` reaches the third cell, `toNat 010 = 2`.
* **Switches** are qutrits with levels `wait`, `left`, `right` (`Trit`; p. 2: "a trit, a three-level
  memory element"; p. 3: "qutrits, … described by the vectors `|wait⟩`, `|left⟩`, and `|right⟩`"),
  not an encoding in qubits.
* **The whole device** has basis labels `Config n w`: the `n` address qubits, one qutrit per node,
  and the `w`-qubit data register `d` of Eq. (1), carried by the bus. Its states are
  `EuclideanSpace ℂ (Config n w)` and its operators are matrices, acting through
  `Matrix.toEuclideanCLM`, as in CIRCUIT. Positions and travel times of the signals are not
  modeled: each address qubit and the bus keep their own register slot, and a step is one complete
  passage through the graph.
* **The memory** is classical data `D : ℕ → Qubits w`, the content `D j` of cell `j` for `j < 2^n`.
  It is a parameter of the program, not an oracle and not part of the quantum state.
* **Every step permutes basis labels**, and its operator is that permutation's matrix (`permOp`).
  A program is a list of steps; its operator is the product of their matrices, the first step
  acting first (`progOp`), and every count below is computed from the same list (`run`, `active`).
* **The encoding transformation `U`** (p. 3) acts on an address qubit and a qutrit:
  `U|q⟩|wait⟩ = |f⟩|left⟩` for `q = 0` and `|f⟩|right⟩` for `q = 1`, with the fiduciary state `|f⟩` a
  computational basis state `f`, which is a parameter. The source gives `U` only on these two
  vectors; `uLocal` completes it by `|f⟩|left⟩ ↦ |0⟩|wait⟩`, `|f⟩|right⟩ ↦ |1⟩|wait⟩` and the
  identity on the other two labels, an involution, so `U† = U` and `U†` acts as p. 3 prints it.
* **The bucket brigade** (`bbProgram`). Step `load k` sends address qubit `k` through the graph: the
  set qutrits route it (`route`), and the qutrit it reaches at level `k` gets `U`. Then `bus`: the
  bus follows the route to the cell `toNat s` at its end, its register becomes `x + D(toNat s)`
  (bitwise XOR: a CNOT from each bit of the cell, the source's "e.g. through a controlled-NOT"), and
  it returns to the root. Then `unload k` for `k = n-1, …, 0` applies `U† = U` at level `k`
  ("starting from the last level of the graph"), which sends address qubit `k` back.
* **The conventional qRAM** (`fanProgram`, p. 2). Address bit `k` controls every switch of level
  `k`: `fan k` turns each waiting switch of level `k` to `left` (bit `0`) or `right` (bit `1`), and
  turns such a switch back to `wait` (`fanLocal`). Then the same `bus`, then `unfan k` for
  `k = n-1, …, 0`, which resets the switches. The switch states `left`/`right` are the source's
  `|0⟩`/`|1⟩` of each switch; `wait` is its off state, as in the bucket brigade.
* **Active switches** (`active`): the nodes whose qutrit is not `wait` at some time of the run, before
  or after any step. This is the source's "trits … involved in the memory call" and "qutrits … not
  in the passive `|wait⟩` state".
-/

namespace QCertBench.BBQRAM

open QCertBench.CIRCUIT (Qubits toNat State act)

/-! ## The graph and its switches -/

/-- The three levels of a switch (p. 2: "The trit's three levels are labeled `wait`, `left`, and
`right`"). -/
inductive Trit : Type
  /-- The passive state. -/
  | wait
  /-- Routes signals to the left child. -/
  | left
  /-- Routes signals to the right child. -/
  | right
  deriving DecidableEq, Repr

namespace Trit

instance : Fintype Trit where
  elems := {wait, left, right}
  complete x := by cases x <;> decide

/-- The setting a bit gives a waiting switch (p. 2: "if the incoming bit is 0, it takes the value
`left`, while if the incoming bit is 1, it takes the value `right`"). -/
def ofBit (b : Fin 2) : Trit :=
  if b = 0 then left else right

/-- The direction a switch sends a signal: `left` to `0`, `right` to `1`; a waiting switch sends it
nowhere. -/
def dir : Trit → Option (Fin 2)
  | wait => none
  | left => some 0
  | right => some 1

end Trit

/-- A node of the graph with `n` levels: its level `k < n` and the `k` bits of the route from the
root to it (Fig. 1). The root is `⟨0, ![]⟩`. -/
abbrev Node (n : ℕ) : Type := Σ k : Fin n, Qubits k

/-- A setting of all the switches: one qutrit per node. -/
abbrev Tree (n : ℕ) : Type := Node n → Trit

variable {n w : ℕ}

/-- Every switch waiting: the initial and final state of the graph (p. 2: "The protocol starts by
initializing all the trits in the state `wait`"). -/
def allWait : Tree n := fun _ => Trit.wait

/-- The first `k` bits of the address `a`. -/
def prefixOf (a : Qubits n) (k : ℕ) (h : k ≤ n) : Qubits k :=
  fun i => a (Fin.castLE h i)

/-- The node at level `k` on the route of the address `a`. -/
def pathNode (a : Qubits n) (k : Fin n) : Node n :=
  ⟨k, prefixOf a k k.2.le⟩

/-- The nodes whose switch is not waiting. -/
def nonWait (t : Tree n) : Finset (Node n) :=
  Finset.univ.filter fun v => t v ≠ Trit.wait

/-- Where a signal sent from the root reaches level `k`, if the switches let it get there: the `k`
bits of its route. A set switch sends the signal on by its setting; a waiting switch stops it
(`none`); level `n` is the row of memory cells, and nothing is below it. -/
def route (t : Tree n) : (k : ℕ) → Option (Qubits k)
  | 0 => some fun i => i.elim0
  | k + 1 => (route t k).bind fun s =>
      if h : k < n then (t ⟨⟨k, h⟩, s⟩).dir.map (Fin.snoc (α := fun _ => Fin 2) s) else none

/-! ## The device -/

/-- A basis label of the device: the address register `a` (`n` qubits), the switches (one qutrit
per node), and the data register `d` carried by the bus (`w` qubits). -/
@[ext]
structure Config (n w : ℕ) where
  /-- The address register. -/
  addr : Qubits n
  /-- The switches. -/
  tree : Tree n
  /-- The data register (the bus). -/
  bus : Qubits w

/-- `Config n w` is the product of its three registers. -/
def Config.equiv : Config n w ≃ Qubits n × Tree n × Qubits w where
  toFun c := (c.addr, c.tree, c.bus)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Config n w) := Fintype.ofEquiv _ Config.equiv.symm

instance : DecidableEq (Config n w) := Config.equiv.decidableEq

/-- States of the device. -/
abbrev Space (n w : ℕ) : Type := EuclideanSpace ℂ (Config n w)

/-- Operators on the device: matrices indexed by basis labels. -/
abbrev COp (n w : ℕ) : Type := Matrix (Config n w) (Config n w) ℂ

/-- The operator `U` acting on states: `Matrix.toEuclideanCLM U`. -/
noncomputable def cact (U : COp n w) : Space n w →L[ℂ] Space n w :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config n w) U

/-- The basis state `|c⟩`. -/
noncomputable def cket (c : Config n w) : Space n w :=
  EuclideanSpace.single c 1

/-- The matrix of a map `g` of basis labels: `|c⟩ ↦ |g c⟩`. -/
def permOp (g : Config n w → Config n w) : COp n w :=
  Matrix.of fun x y => if x = g y then 1 else 0

/-! ## The steps -/

/-- The encoding transformation `U` on an address qubit `q` and a qutrit (p. 3):
`U|q⟩|wait⟩ = |f⟩|ofBit q⟩`, completed to an involution of the six labels by
`|f⟩|left⟩ ↦ |0⟩|wait⟩`, `|f⟩|right⟩ ↦ |1⟩|wait⟩` (p. 3's `U†`) and the identity elsewhere. -/
def uLocal (f : Fin 2) : Fin 2 × Trit → Fin 2 × Trit
  | (q, .wait) => (f, Trit.ofBit q)
  | (q, .left) => if q = f then (0, .wait) else (q, .left)
  | (q, .right) => if q = f then (1, .wait) else (q, .right)

/-- `U` on address qubit `k` and the qutrit of node `v`. -/
def applyU (f : Fin 2) (k : Fin n) (v : Node n) (c : Config n w) : Config n w where
  addr := Function.update c.addr k (uLocal f (c.addr k, c.tree v)).1
  tree := Function.update c.tree v (uLocal f (c.addr k, c.tree v)).2
  bus := c.bus

/-- Address qubit `k` sent through the graph: the switches route it to level `k`, and the qutrit it
reaches there gets `U`. If the switches do not route it to level `k`, nothing happens. -/
def encodeAt (f : Fin 2) (k : ℕ) (c : Config n w) : Config n w :=
  if h : k < n then
    match route c.tree k with
    | some s => applyU f ⟨k, h⟩ ⟨⟨k, h⟩, s⟩ c
    | none => c
  else c

/-- The conventional control of one switch by its address bit `b`: a waiting switch is set to
`ofBit b`, a switch at `ofBit b` is reset to `wait`, and the other setting is left alone. -/
def fanLocal (b : Fin 2) (t : Trit) : Trit :=
  if t = Trit.wait then Trit.ofBit b else if t = Trit.ofBit b then Trit.wait else t

/-- Address bit `k` controls every switch of level `k` (p. 2: "Each address bit controls all the
transistors in one of the graph levels"). -/
def fanAt (k : ℕ) (c : Config n w) : Config n w :=
  if h : k < n then
    { c with tree := fun v => if (v.1 : ℕ) = k then fanLocal (c.addr ⟨k, h⟩) (c.tree v) else c.tree v }
  else c

/-- The bus: it follows the route to the memory cell at its end, reads the cell into the data
register by XOR, and returns to the root. If the route does not reach a cell, nothing happens. -/
def busCall (D : ℕ → Qubits w) (c : Config n w) : Config n w :=
  match route c.tree n with
  | some s => { c with bus := c.bus + D (toNat s) }
  | none => c

/-- The steps of the two architectures. -/
inductive Step : Type
  /-- Bucket brigade: address qubit `k` goes in and `U` acts at level `k`. -/
  | load (k : ℕ)
  /-- Bucket brigade: `U†` acts at level `k`, and address qubit `k` comes back out. -/
  | unload (k : ℕ)
  /-- Conventional: address bit `k` sets the switches of level `k`. -/
  | fan (k : ℕ)
  /-- Conventional: address bit `k` resets the switches of level `k`. -/
  | unfan (k : ℕ)
  /-- The bus round trip through the memory. -/
  | bus

/-- The map of basis labels of a step. `unload k` is `load k`'s map because `U† = U` (`uLocal` is
an involution), and `unfan k` is `fan k`'s for the same reason. -/
def Step.fn (f : Fin 2) (D : ℕ → Qubits w) : Step → Config n w → Config n w
  | .load k => encodeAt f k
  | .unload k => encodeAt f k
  | .fan k => fanAt k
  | .unfan k => fanAt k
  | .bus => busCall D

/-- The bucket-brigade memory call (pp. 2–3): `load 0, …, load (n-1)`, `bus`,
`unload (n-1), …, unload 0`. -/
def bbProgram (n : ℕ) : List Step :=
  (List.range n).map Step.load ++ Step.bus :: (List.range n).reverse.map Step.unload

/-- The conventional memory call (p. 2): `fan 0, …, fan (n-1)`, `bus`, `unfan (n-1), …, unfan 0`. -/
def fanProgram (n : ℕ) : List Step :=
  (List.range n).map Step.fan ++ Step.bus :: (List.range n).reverse.map Step.unfan

/-- The label a program leaves when it starts on the label `c`: the steps in order. -/
def run (f : Fin 2) (D : ℕ → Qubits w) : List Step → Config n w → Config n w
  | [], c => c
  | s :: P, c => run f D P (s.fn f D c)

/-- The operator of a program: `U_K ⋯ U_1`, the first step acting first. -/
def progOp (f : Fin 2) (D : ℕ → Qubits w) : List Step → COp n w
  | [] => 1
  | s :: P => progOp f D P * permOp (s.fn f D)

/-- The active switches of a run from the label `c`: the nodes whose qutrit is not `wait` before or
after some step. -/
def active (f : Fin 2) (D : ℕ → Qubits w) : List Step → Config n w → Finset (Node n)
  | [], c => nonWait c.tree
  | s :: P, c => nonWait c.tree ∪ active f D P (s.fn f D c)

/-! ## The states the source describes -/

/-- The address register after its first `m` qubits went into the graph: `|f⟩` on wires `< m`. -/
def absorbed (a : Qubits n) (f : Fin 2) (m : ℕ) : Qubits n :=
  fun i => if (i : ℕ) < m then f else a i

/-- The switches after the first `m` address qubits went into the graph: the node of level `k < m`
on the route of `a` is set to `ofBit (a k)`, and every other switch waits. With `m = n` this is
p. 3's state `|j₀⟩_{t₀}|j₁⟩_{t₁(j₀)} ⋯ |j_{n-1}⟩_{t_{n-1}(j_{n-2})} ⊗_{ℓ_j} |wait⟩_{t_{ℓ_j}}`. -/
def carvedUpTo (a : Qubits n) (m : ℕ) : Tree n :=
  fun v => if (v.1 : ℕ) < m ∧ v = pathNode a v.1 then Trit.ofBit (a v.1) else Trit.wait

/-- The switches of the conventional qRAM on the address `a`: every switch of level `k` is set by
bit `k` (p. 2: the state `|j₀⟩_{s₀}|j₁⟩_{s₁}^{⊗2} ⋯ |j_{n-1}⟩_{s_{n-1}}^{⊗2^{n-1}}`). -/
def fanned (a : Qubits n) : Tree n :=
  fun v => Trit.ofBit (a v.1)

/-- The address and data registers placed in the device with every switch waiting:
`|y⟩ ↦ |a⟩|wait ⋯ wait⟩|x⟩` for `y = a x` (address on the first `n` wires, data on the last `w`). -/
noncomputable def embedWait (φ : State (n + w)) : Space n w :=
  WithLp.toLp 2 fun c => if c.tree = allWait then φ (Fin.append c.addr c.bus) else 0

end QCertBench.BBQRAM
