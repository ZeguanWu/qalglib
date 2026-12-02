import QCertBench.CIRCTOPATTERN.Model

/-!
# CIRCTOPATTERN: from circuits to patterns with flow (statement)

Item `CIRCTOPATTERN` (`items/CIRCTOPATTERN/ITEM.md`), library block `circtopattern`. The definitions
are in `QCertBench.CIRCTOPATTERN.Model`. This file states; it proves nothing.
`QCertBench.CIRCTOPATTERN.Main` proves `statement : Statement`.

## What is claimed (reading choice R1)

For every circuit `C` of `J(α)` and `∧Z` gates on `n` wires, with `G₂` its number of `J` gates:

* `GraphShape` (Definition 7.2; Proposition 7.4's count): `G_C` has `n + G₂` vertices, one per input
  and one per `J` gate, and `n` outputs.
* `Translation` (Definition 7.1; Proposition 7.3, first part; Proposition 7.4's counts): the
  translation, every pattern it rewrites to (item STANDARD's `⇒⋆`, its standard form included) and
  the signal-shifted form of each (item SIGNALSHIFT's `signalShift`; Definition 7.1's pattern is that
  of the standard form):
  * have `n + G₂` qubits, the inputs `0, …, n − 1` and the outputs of `G_C`;
  * have `G_C` as entanglement graph: their `E` commands are exactly the edges of `G_C`;
  * have `G₂` measurement commands, each in the `(X, Y)` plane, on a non-output qubit, with the
    angle of `G_C` there (`−α` for the `J(α)` gate whose Input vertex it is).
* `WireFlow` (Proposition 7.3, second part): the wires' successor is a flow of `G_C` (item FLOW's
  `IsFlow`, for some strict order).
* `FlowDeterminism` (the flow theorem, item FLOW): for that flow, a measurement order along it exists,
  and for every such order the pattern of the flow on `G_C` with the `J` angles (item FLOW's
  `flowPattern`, BK09's "the dependency structure is the one obtained from the Flow Theorem") is
  uniformly and strongly deterministic.

**Not claimed** (R8): that the pattern realizes the circuit (it needs the tensor case of
compositionality, issue MC-3); that Definition 7.1's standardized pattern itself is deterministic
(it would need the soundness of rewriting, item STANDARD's excluded Proposition 10); Proposition
7.4's "`n` corrections commands" (no argument in the proof, and false as printed: an empty circuit has
none); the depth bound of Proposition 7.4 and Lemma 7.5 (issue MBU-4).
-/

namespace QCertBench.CIRCTOPATTERN

open QCertBench.CIRCUIT QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.JUNIV
  QCertBench.FLOW QCertBench.PATTERNSEM

/-- **`G_C` has a vertex for each input and each `J` gate** (BK09 Definition 7.2; Proposition 7.4:
"we start with `n` qubits corresponding to each wire … any `J` gate extends the wire by adding a new
qubit"), and one output per wire. -/
def GraphShape : Prop :=
  ∀ (n : ℕ) (C : Circuit JGate n),
    gcVerts C = Finset.range (n + numJ C) ∧ (gcOut C).card = n

/-- **BK09 Definition 7.1, Proposition 7.3 (first part) and Proposition 7.4 (qubits and
measurements)**: for every pattern `P` that the translation rewrites to (item STANDARD's `⇒⋆`; the
translation itself and its standard form among them), `P` and its signal-shifted form have the
qubits, inputs and outputs of `G_C`, the edges of `G_C` as their `E` commands (Proposition 7.3: "`G_C`
is the entanglement graph for the measurement pattern that is obtained from Definition 7.1"), and
`G₂` measurement commands (Proposition 7.4: "`n + G₂` qubits, `G₂` measurement commands"), each in the
`(X, Y)` plane on a non-output qubit with its angle in `G_C`. -/
def Translation : Prop :=
  ∀ (n : ℕ) (C : Circuit JGate n) (P : Pattern ℕ), STANDARD.RewritesStar (translate C) P →
    ∀ R ∈ [P, SIGNALSHIFT.signalShift P],
      R.V = gcVerts C ∧ R.I = Finset.range n ∧ R.O = gcOut C ∧ edgesIn R.cmds = gcEdges C ∧
        (R.cmds.filterMap Cmd.measOf).length = numJ C ∧
        ∀ (i : ℕ) (p : Plane) (a : ℝ) (s t : Signal ℕ), Cmd.M i p a s t ∈ R.cmds →
          p = .XY ∧ a = (run C).angle i ∧ i ∈ R.V ∧ i ∉ R.O

/-- **BK09 Proposition 7.3, second part**: "input-output paths of vertices sitting on the same wire
define the flow of `G_C`": the wires' successor `gcSucc C` is a flow of `G_C` (item FLOW's DK06
Definition 2) for some strict order. -/
def WireFlow : Prop :=
  ∀ (n : ℕ) (C : Circuit JGate n), ∃ gt : GV C → GV C → Prop, IsFlow (gcOpen C) (gcSucc C) gt

/-- **The flow theorem for the translated circuit** (block `circtopattern`: "By the flow theorem the
pattern is uniformly and strongly deterministic"; BK09 p. 18: "The dependency structure is the one
obtained from the Flow Theorem"): for a flow order of the wires, a measurement order along it exists,
and for every one the pattern of the flow on `G_C` with the `J` angles (item FLOW's `flowPattern`) is
uniformly and strongly deterministic. -/
def FlowDeterminism : Prop :=
  ∀ (n : ℕ) (C : Circuit JGate n), ∃ gt : GV C → GV C → Prop,
    IsFlow (gcOpen C) (gcSucc C) gt ∧ (∃ ord : List (GV C), IsMeasOrder (gcOpen C) gt ord) ∧
      ∀ ord : List (GV C), IsMeasOrder (gcOpen C) gt ord →
        Uniformly StronglyDeterministic (flowPattern (gcOpen C) (gcSucc C) ord (gcAngle C))

/-- The statement of item `CIRCTOPATTERN`. -/
def Statement : Prop :=
  GraphShape ∧ Translation ∧ WireFlow ∧ FlowDeterminism

end QCertBench.CIRCTOPATTERN
