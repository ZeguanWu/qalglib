import QCertBench.GRAPHSTATE.Model
import QCertBench.PATTERN.Model

/-!
# OPENGRAPH: open graphs, measurement planes and odd neighbourhoods (definitions)

Item `OPENGRAPH` (`items/OPENGRAPH/ITEM.md`), library block `opengraph` (shared model of the MBQC
families MBFLOW and MBUNIV; blocks `flow`, `gflow` and `patternsem` use it). This file only
defines; the only proofs in it are that the adjacency of a pattern's underlying graph is symmetric
and loopless. `QCertBench.OPENGRAPH.Statement` states the item's claims about these definitions.
Later MBQC items build on this file, so every definition below is part of the frozen statement.

## Sources

* M. Mhalla, S. Perdrix, *Finding optimal flows efficiently*, arXiv:0709.2670v1 (library source
  `MP08`): §2, Definition 1 ("An open graph is a triplet `(G, I, O)`, where `G = (V, E)` is a
  undirected graph, and `I, O ⊆ V`"), p. 2; `Odd(K) = {u, |N(u) ∩ K| = 1 mod 2}`, p. 3.
* V. Danos, E. Kashefi, *Determinism in the one-way model*, arXiv:quant-ph/0506062v2 (`DK06`),
  §III, p. 2: "An open graph state `(G, I, O)` consists of an undirected graph `G` together with
  two subsets of nodes `I` and `O`, called inputs and outputs"; "`E_G := ∏_{(i,j)∈G} E_ij` for the
  global entanglement operator associated to `G`"; "One may think of an open graph state as the
  beginning of the definition of a pattern … Conversely, any pattern has a unique underlying open
  graph state, obtained by forgetting preparations, measurements and corrections"; Theorem 1's
  pattern `(…) E_G N^0_{I^c}`.
* D. E. Browne, E. Kashefi, M. Mhalla, S. Perdrix, *Generalized flow and determinism in
  measurement-based quantum computation*, arXiv:quant-ph/0702212v1 (`BKMP07`): §2, p. 3, the
  states `|+_{θ,φ}⟩ = cos(θ/2)|0⟩ + e^{iφ} sin(θ/2)|1⟩` and `|−_{θ,φ}⟩ = sin(θ/2)|0⟩ −
  e^{iφ} cos(θ/2)|1⟩`, `|+⟩_i = |+_{π/2,0}⟩_i`, the measurements `M_i^{λ,α}` on the planes
  `λ ∈ {(X,Y), (X,Z), (Y,Z)}` with `|±_{(X,Y),α}⟩ := |±_{π/2,α}⟩`, `|±_{(X,Z),α}⟩ := |±_{α,0}⟩`,
  `|±_{(Y,Z),α}⟩ := |±_{α,π/2}⟩`, outcome `0` for `|+_{θ,φ}⟩⟨+_{θ,φ}|`, and the plane assignment
  `λ : O^c → {(X,Y), (X,Z), (Y,Z)}`; p. 4, `U` "a unitary embedding (or isometry) from `𝔥_I` to
  `𝔥_V` collecting the branch preparations, and entanglements"; §3, p. 6, `K_i := X_i(∏_{j∈G(i)}
  Z_j)`, Eq. (1) `K_i E_G N_{I^c} = E_G N_{I^c}`, and `Odd(K) = {u, |N_G(u) ∩ K| = 1 mod 2}`.

Formulas checked against rendered PDF pages on 2026-11-08 (MP08 p. 2; DK06 p. 2; BKMP07 pp. 3, 4
and 6), the rest against layout text.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Open graphs** (`OpenGraph V`): a simple graph `G` (Mathlib's `SimpleGraph V`) on a vertex type
  `V`, with inputs and outputs `I, O : Finset V` (possibly overlapping). The registers of block
  `vreg` need `[Fintype V] [DecidableEq V]`, and the edge product needs `[DecidableRel og.G.Adj]`;
  both are instance arguments of the definitions below, as in item `GRAPHSTATE`.
* **Plane assignments** (`PlaneAssignment V`): a function `V → Plane` with item `PATTERN`'s plane
  labels; only its values on `V ∖ O` are used (BKMP07's `λ : O^c → …`).
* **The states `|±_{θ,φ}⟩`** (`ketTP`) for all real `θ, φ`, outcome `0` for `+`; the plane bases
  (`ketPlane`) as BKMP07 defines them; the measurement `M^{λ,α}` (`measPlane`) by the orthogonal
  projections onto them, like item `PATTERN`'s `measPM`. Angles are real numbers (BKMP07 prints
  `0 ≤ α ≤ π`; its correction equations produce `-α` and `α + π`, issue FLOW-4).
* **`Odd(K)`** (`oddNbhd`): the vertices `u` with `|N_G(u) ∩ K| = 1 mod 2`, a `Finset`.
* **`E_G`** is item `GRAPHSTATE`'s `czProd G`; **`K_i`** is `GRAPHSTATE`'s `corrOp G i`.
* **`N_{I^c}`** (`prepPlus`) maps a state of the inputs to a state of `V`: the input register
  tensored with `|+⟩` on every non-input (block `vreg`'s `splitEquiv I`, inputs on the left), and
  **`E_G N_{I^c}`** (`entPrep`) applies `E_G` to it.
* **The underlying open graph of a pattern** (`underlying P`), for item `PATTERN`'s patterns: the
  vertices are the computation space `P.V` (as a subtype), `{i, j}` is an edge when the pattern has a
  command `E_ij` or `E_ji`, and the inputs and outputs are `P.I` and `P.O`.
* **An open graph as the beginning of a pattern** (`OpenGraph.toPattern`): the computation space
  `V`, the preparations `N_i` of the non-inputs (`prepCmds`), one command `E_ij` per edge
  (`entCmds`, in an order and orientation fixed once by `Fintype.equivFin`), then the given
  commands: DK06's `(…) E_G N_{I^c}`.
-/

namespace QCertBench.OPENGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.PATTERN

noncomputable section

universe u

/-! ## Open graphs (MP08 Definition 1; DK06 §III) -/

/-- **An open graph** `(G, I, O)` (MP08 §2, Definition 1, p. 2: "a triplet `(G, I, O)`, where
`G = (V, E)` is a undirected graph, and `I, O ⊆ V` are respectively called input and output
vertices"; DK06 §III, p. 2, "open graph state"). The vertex set is the type `V`; the graph is a
simple graph (Mathlib's `SimpleGraph V`: undirected, no loops, no multiple edges). -/
structure OpenGraph (V : Type u) : Type u where
  /-- The graph `G = (V, E)`. -/
  G : SimpleGraph V
  /-- The input vertices `I ⊆ V`. -/
  I : Finset V
  /-- The output vertices `O ⊆ V`. -/
  O : Finset V

/-- **A plane assignment** `λ : O^c → {(X,Y), (X,Z), (Y,Z)}` (BKMP07 §2, p. 3: "a function `λ`
which specifies the 'plane' of the measurement on each measured qubits (i.e. the complement of the
output qubits `O`)"), with item `PATTERN`'s labels `Plane`. It is a function on all of `V`; only
its values on the non-outputs are used. -/
abbrev PlaneAssignment (V : Type u) : Type u :=
  V → Plane

/-! ## Odd neighbourhoods (MP08 p. 3; BKMP07 §3, p. 6) -/

section Odd

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **The odd neighbourhood** `Odd(K) = {u ∈ V : |N_G(u) ∩ K| = 1 mod 2}` of a set of vertices `K`
(BKMP07 §3, p. 6; MP08 p. 3: "the set of vertices having an odd number of neighbors in `K`"). -/
def oddNbhd (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) : Finset V :=
  Finset.univ.filter fun u => (G.neighborFinset u ∩ K).card % 2 = 1

end Odd

/-! ## Measurement planes (BKMP07 §2, p. 3) -/

/-- **The states `|±_{θ,φ}⟩`** (BKMP07 §2, p. 3): `ketTP θ φ 0 = |+_{θ,φ}⟩ = cos(θ/2)|0⟩ +
e^{iφ} sin(θ/2)|1⟩` and `ketTP θ φ 1 = |−_{θ,φ}⟩ = sin(θ/2)|0⟩ − e^{iφ} cos(θ/2)|1⟩`, "the opposite
point in the Bloch Sphere"; the bit is the outcome ("`|+_{θ,φ}⟩⟨+_{θ,φ}|_i` corresponds to the
outcome `0`, while `|−_{θ,φ}⟩⟨−_{θ,φ}|_i` corresponds to `1`"). Defined for all real `θ, φ`
(BKMP07 prints `0 ≤ θ ≤ π`, `0 ≤ φ ≤ 2π`). -/
def ketTP (θ φ : ℝ) (b : Fin 2) : State 1 :=
  if b = 0 then
    ((Real.cos (θ / 2) : ℝ) : ℂ) • ket ![0] +
      (Complex.exp ((φ : ℂ) * Complex.I) * ((Real.sin (θ / 2) : ℝ) : ℂ)) • ket ![1]
  else
    ((Real.sin (θ / 2) : ℝ) : ℂ) • ket ![0] -
      (Complex.exp ((φ : ℂ) * Complex.I) * ((Real.cos (θ / 2) : ℝ) : ℂ)) • ket ![1]

/-- **The basis of the measurement `M^{λ,α}` in the plane `λ`** (BKMP07 §2, p. 3):
`|±_{(X,Y),α}⟩ := |±_{π/2,α}⟩`, `|±_{(X,Z),α}⟩ := |±_{α,0}⟩`, `|±_{(Y,Z),α}⟩ := |±_{α,π/2}⟩`. The
`(X, Y)` plane is the measurement `M^α` of block `pattern` (item `PATTERN`'s `ketPM`; claim
`XYPlane`). -/
def ketPlane : Plane → ℝ → Fin 2 → State 1
  | .XY, α => ketTP (Real.pi / 2) α
  | .XZ, α => ketTP α 0
  | .YZ, α => ketTP α (Real.pi / 2)

/-- **The measurement `M^{λ,α}`** (BKMP07 §2, p. 3: "defined by orthogonal projections into"
`|±_{λ,α}⟩`): outcome `b` has the projection `|b_{λ,α}⟩⟨b_{λ,α}|`. Like item `PATTERN`'s `measPM`, the
measurement is destructive in a run: block `patternsem` applies the bra `⟨b_{λ,α}|` to the measured
qubit. -/
def measPlane (p : Plane) (α : ℝ) (b : Fin 2) : State 1 →L[ℂ] State 1 :=
  act (ketbra (ketPlane p α b))

/-! ## `N_{I^c}` and `E_G N_{I^c}` (DK06 §III; BKMP07 Eq. (1)) -/

section Prep

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **`N_{I^c}`**: the state `ψ` of the inputs `I`, with every non-input prepared in `|+⟩` (block
`pattern`'s `N_i`; BKMP07 p. 3, "`|+⟩_i = |+_{π/2,0}⟩_i`"), as a state of `V`:
`ψ ⊗ |+⟩^{V∖I}` on `{a ∈ I} ⊕ {a ∉ I}`, carried to `V` by block `vreg`'s `splitEquiv I` (DK06 p. 2:
"qubits in `I` are given in an arbitrary state"). -/
def prepPlus (I : Finset V) (ψ : VState {a // a ∈ I}) : VState V :=
  relabel (splitEquiv I) (vtensor ψ (prodState fun _ => plus))

/-- **`E_G N_{I^c}`** (DK06 §III and Theorem 1; BKMP07 Eq. (1)): `N_{I^c}`, then the entangling
operator `E_G = ∏_{{i,j}∈E(G)} E_ij` of item `GRAPHSTATE` (`czProd`). It maps a state of the inputs
to a state of all of `V`; for `I = ∅` it prepares the graph state `|G⟩` (claim `EntanglingMap`). -/
def entPrep (og : OpenGraph V) [DecidableRel og.G.Adj] (ψ : VState {a // a ∈ og.I}) : VState V :=
  vact (czProd og.G) (prepPlus og.I ψ)

end Prep

/-! ## The underlying open graph of a pattern (DK06 §III, p. 2) -/

section Underlying

variable {Q : Type u} [DecidableEq Q]

/-- The edge of an entangling command: `{i, j}` for `E_ij` (`none` for the other commands). -/
def edgeOf : Cmd Q → Option (Sym2 Q)
  | Cmd.E i j _ => some s(i, j)
  | _ => none

/-- The edges `{i, j}` of the entangling commands `E_ij` of a command list. -/
def edgesIn (l : List (Cmd Q)) : Finset (Sym2 Q) :=
  (l.filterMap edgeOf).toFinset

/-- **The underlying open graph of a pattern** (DK06 §III, p. 2: "any pattern has a unique
underlying open graph state, obtained by forgetting preparations, measurements and corrections").
The vertices are the computation space `P.V`, as a subtype; `{a, b}` is an edge when the pattern has
an entangling command `E_ab` or `E_ba` (once or more); the inputs and outputs are those of `P` (on
`P.V`). -/
def underlying (P : Pattern Q) : OpenGraph {a // a ∈ P.V} where
  G :=
    { Adj := fun a b => a ≠ b ∧ s(a.1, b.1) ∈ edgesIn P.cmds
      symm := ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  I := P.I.subtype (· ∈ P.V)
  O := P.O.subtype (· ∈ P.V)

instance (P : Pattern Q) : DecidableRel (underlying P).G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ s(a.1, b.1) ∈ edgesIn P.cmds))

end Underlying

/-! ## An open graph as the beginning of a pattern (DK06 §III, p. 2) -/

namespace OpenGraph

variable {V : Type u} [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj]

/-- The edges of `G` as ordered pairs `(i, j)`, `i ≠ j`, one per edge: oriented and listed by a
numbering of `V` fixed once (`Fintype.equivFin V`). The order and orientation do not matter: the
`E_ij` commute and `E_ij = E_ji`. -/
def edgePairs : List {p : V × V // p.1 ≠ p.2} :=
  ((Finset.univ.filter fun p : V × V =>
      og.G.Adj p.1 p.2 ∧ Fintype.equivFin V p.1 < Fintype.equivFin V p.2).subtype
    fun p => p.1 ≠ p.2).toList

/-- **`E_G` as commands**: one entangling command `E_ij` per edge `{i, j}` of `G`. -/
def entCmds : List (Cmd V) :=
  og.edgePairs.map fun p => Cmd.E p.1.1 p.1.2 p.2

/-- **`N_{I^c}` as commands**: one preparation `N_i` per non-input `i` (DK06 and BKMP07 write every
preparation). -/
def prepCmds : List (Cmd V) :=
  og.Iᶜ.toList.map Cmd.N

/-- **The pattern `rest · E_G N_{I^c}`** (DK06 §III, p. 2: "One may think of an open graph state as
the beginning of the definition of a pattern, where one has already decided how many qubits will be
used (`V`), how they will be entangled (`E_G`), and which will be inputs and which outputs (`I` and
`O`)"): computation space `V`, inputs `I`, outputs `O`, and the commands `N_{I^c}`, then `E_G`,
then `rest`, in run order (block `pattern`'s convention, first command first). -/
def toPattern (rest : List (Cmd V)) : Pattern V :=
  ⟨Finset.univ, og.I, og.O, og.prepCmds ++ og.entCmds ++ rest⟩

end OpenGraph

end

end QCertBench.OPENGRAPH
