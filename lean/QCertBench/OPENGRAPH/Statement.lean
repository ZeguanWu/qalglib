import QCertBench.OPENGRAPH.Model

/-!
# OPENGRAPH: open graphs, measurement planes and odd neighbourhoods (statement)

Item `OPENGRAPH` (`items/OPENGRAPH/ITEM.md`), library block `opengraph`. The definitions are in
`QCertBench.OPENGRAPH.Model`, whose header records the model. This file states; it proves nothing.
`QCertBench.OPENGRAPH.Main` proves `statement : Statement`.

## What is stated

The block: (D) an open graph `(G, I, O)` is a simple graph `G` on `V` with `I, O ⊆ V` (MP08
Definition 1; DK06 §III); `E_G = ∏_{{i,j}∈E(G)} E_ij`, and every pattern has an underlying open
graph, obtained by forgetting its preparations, measurements and corrections (DK06). BKMP07 adds a
plane assignment `λ : V ∖ O → {(X,Y), (X,Z), (Y,Z)}` with the bases `|±_{(X,Y),α}⟩ = |±_{π/2,α}⟩`,
`|±_{(X,Z),α}⟩ = |±_{α,0}⟩`, `|±_{(Y,Z),α}⟩ = |±_{α,π/2}⟩`; the `(X,Y)` plane is the measurement of
block `pattern`. `Odd(K) = {u ∈ V : |N_G(u) ∩ K| odd}`. (T) With `K_i = X_i ∏_{j∈N_G(i)} Z_j`,
`K_i E_G N_{I^c} = E_G N_{I^c}` (BKMP07 Eq. (1); it needs `i ∉ I`).

* (D) `OddNeighbourhood`: `Odd(K)` is the set of vertices with an odd number of neighbours in `K`;
  `Odd(∅) = ∅`, `Odd({v}) = N_G(v)`, and `Odd` turns symmetric differences into symmetric
  differences (local derivations for the later items, R7).
* (D) `PlaneBases`, `PlaneObservables`, `XYPlane`, `PlaneAngles`: `|±_{θ,φ}⟩` is an orthonormal basis
  with Bloch vector `±(sin θ cos φ, sin θ sin φ, cos θ)` ("the opposite point in the Bloch
  Sphere"); each plane basis is orthonormal, `M^{λ,α}` is a projective measurement, and its outcome
  `b` projects onto `(1 + (-1)^b (cos α P + sin α P'))/2` for the plane's two Pauli operators; the
  `(X, Y)` basis is item `PATTERN`'s `|±_α⟩` exactly, and `|+_{π/2,0}⟩` is the `|+⟩` of `N_i`; the
  measurements depend on `α` modulo `2π`, and in the `(X, Z)` and `(Y, Z)` planes the vectors change
  sign under `α ↦ α + 2π`.
* (D) `EntanglingMap`: `E_G N_{I^c}` is linear and isometric from `𝓗_I` to `𝓗_V` (BKMP07 p. 4:
  "a unitary embedding (or isometry) from `𝔥_I` to `𝔥_V` collecting the branch preparations, and
  entanglements"), `N_{I^c}` has the entries of `ψ ⊗ |+⟩^{V∖I}`, and for `I = ∅` it gives item
  `GRAPHSTATE`'s graph state `|G⟩`.
* (T) `StabilizerEq1`: BKMP07 Eq. (1) for `i ∉ I`, and the printed form without `i ∉ I` is false
  (issue FLOW-4).
* (D) `UnderlyingOpenGraph`: the underlying open graph of a pattern has an edge `{a, b}` exactly when
  the pattern has a command `E_ab` or `E_ba`, keeps `I` and `O`, and does not change when the
  preparations, measurements and corrections are forgotten (DK06 p. 2).
* (D) `OpenGraphPatterns`: `N_{I^c}` and `E_G` as pattern commands (DK06 p. 2, "the beginning of
  the definition of a pattern"): one `E_ij` per edge, whose `∧Z` gates multiply to `E_G`, one `N_i`
  per non-input, and the pattern `rest · E_G N_{I^c}` has underlying open graph `(G, I, O)` when
  `rest` has no entangling command.
-/

namespace QCertBench.OPENGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.PAULI QCertBench.VREG
  QCertBench.GRAPHSTATE QCertBench.PATTERN
open scoped InnerProductSpace

universe u

/-! ## (D) Odd neighbourhoods -/

/-- **The odd neighbourhood** (BKMP07 §3, p. 6: "`Odd(K) = {u, |N_G(u) ∩ K| = 1 mod 2}`"; MP08 p. 3:
"the set of vertices having an odd number of neighbors in `K`"). `u ∈ Odd(K)` exactly when `u` has an
odd number of neighbours in `K`; `Odd(∅) = ∅`; `Odd({v}) = N_G(v)`; and
`Odd(K Δ L) = Odd(K) Δ Odd(L)` (the parity of `|N_G(u) ∩ K|` is additive in `K` over `ℤ₂`). -/
def OddNeighbourhood : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ (K : Finset V) (u : V), u ∈ oddNbhd G K ↔ Odd (G.neighborFinset u ∩ K).card) ∧
    oddNbhd G ∅ = ∅ ∧
    (∀ v : V, oddNbhd G {v} = G.neighborFinset v) ∧
    ∀ K L : Finset V, oddNbhd G (symmDiff K L) = symmDiff (oddNbhd G K) (oddNbhd G L)

/-! ## (D) Measurement planes -/

/-- **The states `|±_{θ,φ}⟩` and the plane bases** (BKMP07 §2, p. 3: "We define an arbitrary pure
single qubit state by `|+_{θ,φ}⟩ = …`, and denote its orthogonal state (the opposite point in the
Bloch Sphere) with `|−_{θ,φ}⟩`"; "`M_i^{λ,α}`, on plane `λ` … defined by orthogonal projections
into" `|±_{λ,α}⟩`). For all real `θ, φ`, `|+_{θ,φ}⟩, |−_{θ,φ}⟩` is an orthonormal basis, and
`|±_{θ,φ}⟩⟨±_{θ,φ}| = (1 ± (sin θ cos φ X + sin θ sin φ Y + cos θ Z))/2`, so the two states are
opposite points of the Bloch sphere. For every plane and angle, the plane basis is orthonormal,
`M^{λ,α}` is a projective measurement in CIRCUIT's sense, and outcome `b` projects onto
`|b_{λ,α}⟩`. -/
def PlaneBases : Prop :=
  (∀ θ φ : ℝ, Orthonormal ℂ (ketTP θ φ)) ∧
  (∀ (θ φ : ℝ) (b : Fin 2),
    ketbra (ketTP θ φ b) =
      (1 / 2 : ℂ) • (1 + ((-1 : ℂ) ^ (b : ℕ)) •
        (((Real.sin θ * Real.cos φ : ℝ) : ℂ) • op1 pauliXMat +
          ((Real.sin θ * Real.sin φ : ℝ) : ℂ) • op1 pauliYMat +
          ((Real.cos θ : ℝ) : ℂ) • op1 pauliZMat))) ∧
  ∀ (p : Plane) (α : ℝ),
    Orthonormal ℂ (ketPlane p α) ∧ IsProjMeas (measPlane p α) ∧
    ∀ (b : Fin 2) (ψ : State 1), measPlane p α b ψ = ⟪ketPlane p α b, ψ⟫_ℂ • ketPlane p α b

/-- **The measurement planes** (BKMP07 §2, p. 3: "on plane `λ ∈ {(X,Y), (X,Z), (Y,Z)}`"). The
projection of outcome `b` of `M^{λ,α}` is `(1 + (-1)^b (cos α P + sin α P'))/2`: the measurement of
the observable `cos α P + sin α P'` in the plane `λ`, with `(P, P') = (X, Y)` for `(X, Y)`,
`(Z, X)` for `(X, Z)` and `(Z, Y)` for `(Y, Z)`. -/
def PlaneObservables : Prop :=
  ∀ (α : ℝ) (b : Fin 2),
    ketbra (ketPlane Plane.XY α b) =
      (1 / 2 : ℂ) • (1 + ((-1 : ℂ) ^ (b : ℕ)) •
        (((Real.cos α : ℝ) : ℂ) • op1 pauliXMat + ((Real.sin α : ℝ) : ℂ) • op1 pauliYMat)) ∧
    ketbra (ketPlane Plane.XZ α b) =
      (1 / 2 : ℂ) • (1 + ((-1 : ℂ) ^ (b : ℕ)) •
        (((Real.cos α : ℝ) : ℂ) • op1 pauliZMat + ((Real.sin α : ℝ) : ℂ) • op1 pauliXMat)) ∧
    ketbra (ketPlane Plane.YZ α b) =
      (1 / 2 : ℂ) • (1 + ((-1 : ℂ) ^ (b : ℕ)) •
        (((Real.cos α : ℝ) : ℂ) • op1 pauliZMat + ((Real.sin α : ℝ) : ℂ) • op1 pauliYMat))

/-- **The `(X, Y)` plane is block `pattern`'s measurement** (BKMP07 p. 3: `|±_{(X,Y),α}⟩ :=
|±_{π/2,α}⟩` and "`|+⟩_i = |+_{π/2,0}⟩_i`"; DKP07 §2.1: `|±_α⟩ = (|0⟩ ± e^{iα}|1⟩)/√2`). The
`(X, Y)` basis is item `PATTERN`'s `ketPM` exactly (no phase), so `M^{(X,Y),α} = M^α`; and
`|+_{π/2,0}⟩` is item `GRAPHSTATE`'s `|+⟩`, which is `PATTERN`'s `|+_0⟩`. -/
def XYPlane : Prop :=
  (∀ (α : ℝ) (b : Fin 2), ketPlane Plane.XY α b = ketPM α b) ∧
  (∀ α : ℝ, measPlane Plane.XY α = measPM α) ∧
  ketTP (Real.pi / 2) 0 0 = plus ∧ plus = ketPM 0 0

/-- **Angles modulo `2π`** (issue FLOW-4: BKMP07 prints `0 ≤ α ≤ π`, but its correction equations
produce `-α` and `α + π`, so angles are read modulo `2π`). The measurement `M^{λ,α}` depends on `α`
only modulo `2π`; in the `(X, Y)` plane so does the basis; in the `(X, Z)` and `(Y, Z)` planes the
basis vectors change sign under `α ↦ α + 2π` (a global phase `-1`, since `θ/2` moves by `π`). -/
def PlaneAngles : Prop :=
  (∀ (p : Plane) (α β : ℝ), (α : Real.Angle) = β → measPlane p α = measPlane p β) ∧
  (∀ α β : ℝ, (α : Real.Angle) = β → ketPlane Plane.XY α = ketPlane Plane.XY β) ∧
  ∀ p : Plane, p ≠ Plane.XY → ∀ (α : ℝ) (b : Fin 2),
    ketPlane p (α + 2 * Real.pi) b = -ketPlane p α b

/-! ## (D) `E_G N_{I^c}` -/

/-- **`E_G N_{I^c}`** (DK06 §III, p. 2 and Theorem 1; BKMP07 §2, p. 4: "`U` is a unitary embedding
(or isometry) from `𝔥_I` to `𝔥_V` collecting the branch preparations, and entanglements"; block
edge `opengraph → graphstate`: "for `I = ∅` it prepares `|G⟩`"). For every open graph:
`N_{I^c} ψ` has entry `2^{-|V∖I|/2} ψ(x|_I)` at the label `x` (the input state tensored with `|+⟩`
on every non-input); `E_G N_{I^c}` is linear and preserves inner products; and when there are no
inputs it is the graph state, scaled by the one amplitude of the input. -/
def EntanglingMap : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj],
    (∀ (ψ : VState {a // a ∈ og.I}) (x : VQubits V),
      prepPlus og.I ψ x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ og.Iᶜ.card * ψ (fun a => x a.1)) ∧
    (∀ (c : ℂ) (φ ψ : VState {a // a ∈ og.I}),
      entPrep og (c • φ + ψ) = c • entPrep og φ + entPrep og ψ) ∧
    (∀ φ ψ : VState {a // a ∈ og.I}, ⟪entPrep og φ, entPrep og ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ) ∧
    (og.I = ∅ → ∀ (ψ : VState {a // a ∈ og.I}) (x : VQubits {a // a ∈ og.I}),
      entPrep og ψ = ψ x • graphState og.G)

/-! ## (T) BKMP07 Eq. (1) -/

/-- **BKMP07 Eq. (1)** (§3, p. 6: "the graph stabiliser at qubit `i` is defined as
`K_i := X_i(∏_{j∈G(i)} Z_j)` and one has the following relation: `K_i E_G N_{I^c} = E_G N_{I^c}`"),
with item `GRAPHSTATE`'s `K_i` (`corrOp`; its claim `CorrelationOperators` gives the printed form).
For every open graph, every non-input `i` and every input state `ψ`, `K_i E_G N_{I^c} ψ =
E_G N_{I^c} ψ`. The printed relation, without `i ∉ I`, is false (issue FLOW-4): it fails for the
open graph with one vertex, which is an input. -/
def StabilizerEq1 : Prop :=
  (∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj] (i : V),
    i ∉ og.I → ∀ ψ : VState {a // a ∈ og.I},
      vact (corrOp og.G i) (entPrep og ψ) = entPrep og ψ) ∧
  ¬ ∀ (og : OpenGraph (Fin 1)) [DecidableRel og.G.Adj] (i : Fin 1) (ψ : VState {a // a ∈ og.I}),
      vact (corrOp og.G i) (entPrep og ψ) = entPrep og ψ

/-! ## (D) Patterns and open graphs -/

/-- **The underlying open graph of a pattern** (DK06 §III, p. 2: "any pattern has a unique
underlying open graph state, obtained by forgetting preparations, measurements and corrections"; the
example `X_1^{s_2} M_2^0 E_12 N_2^0` has "the graph `G` with nodes `{1, 2}`, inputs and outputs
`{1}`, and `E_G = E_12`"). For every pattern of item `PATTERN`: two vertices of `P.V` are adjacent
exactly when the pattern has a command `E_ab` or `E_ba`; the inputs and outputs are those of `P`; the
open graph is that of the pattern with only its entangling commands kept; and for a pattern on its
computation space (`OnSpace`) no input, output or entangling command is lost. -/
def UnderlyingOpenGraph : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q),
    (∀ a b : {x // x ∈ P.V}, (underlying P).G.Adj a b ↔
      ∃ h : a.1 ≠ b.1, Cmd.E a.1 b.1 h ∈ P.cmds ∨ Cmd.E b.1 a.1 h.symm ∈ P.cmds) ∧
    (∀ a : {x // x ∈ P.V},
      (a ∈ (underlying P).I ↔ a.1 ∈ P.I) ∧ (a ∈ (underlying P).O ↔ a.1 ∈ P.O)) ∧
    underlying P =
      underlying (Pattern.mk P.V P.I P.O (P.cmds.filter fun c => (edgeOf c).isSome)) ∧
    (P.OnSpace →
      (underlying P).I.map (Function.Embedding.subtype _) = P.I ∧
      (underlying P).O.map (Function.Embedding.subtype _) = P.O ∧
      ∀ (i j : Q) (h : i ≠ j), Cmd.E i j h ∈ P.cmds →
        ∃ (hi : i ∈ P.V) (hj : j ∈ P.V), (underlying P).G.Adj ⟨i, hi⟩ ⟨j, hj⟩)

/-- **An open graph as the beginning of a pattern** (DK06 §III, p. 2: "One may think of an open
graph state as the beginning of the definition of a pattern, where one has already decided how many
qubits will be used (`V`), how they will be entangled (`E_G`), and which will be inputs and which
outputs (`I` and `O`)"; Theorem 1's pattern `(…) E_G N^0_{I^c}`). For every open graph: `entCmds`
has one entangling command per edge of `G` and no other command, and the `∧Z` gates `E_ij` of
its pairs multiply to `E_G`; `prepCmds` prepares each non-input once and nothing else; and for any
commands `rest` without entangling commands, the underlying open graph of `rest · E_G N_{I^c}` is
`(G, I, O)` (on `{a // a ∈ univ}`). -/
def OpenGraphPatterns : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj],
    (∀ c ∈ og.entCmds, (edgeOf c).isSome) ∧
    (og.entCmds.filterMap edgeOf).Nodup ∧
    edgesIn og.entCmds = og.G.edgeFinset ∧
    (og.edgePairs.map fun p => cz p.1.1 p.1.2).prod = czProd og.G ∧
    (∀ c ∈ og.prepCmds, (Cmd.prepOf c).isSome) ∧
    (og.prepCmds.filterMap Cmd.prepOf).Nodup ∧
    preparedIn og.prepCmds = og.Iᶜ ∧
    ∀ rest : List (Cmd V), edgesIn rest = ∅ →
      (∀ a b : {x // x ∈ (og.toPattern rest).V},
        (underlying (og.toPattern rest)).G.Adj a b ↔ og.G.Adj a.1 b.1) ∧
      ∀ a : {x // x ∈ (og.toPattern rest).V},
        (a ∈ (underlying (og.toPattern rest)).I ↔ a.1 ∈ og.I) ∧
        (a ∈ (underlying (og.toPattern rest)).O ↔ a.1 ∈ og.O)

/-- The statement of item `OPENGRAPH`. -/
def Statement : Prop :=
  OddNeighbourhood.{u} ∧ PlaneBases ∧ PlaneObservables ∧ XYPlane ∧ PlaneAngles ∧
    EntanglingMap.{u} ∧ StabilizerEq1.{u} ∧ UnderlyingOpenGraph.{u} ∧ OpenGraphPatterns.{u}

end QCertBench.OPENGRAPH
