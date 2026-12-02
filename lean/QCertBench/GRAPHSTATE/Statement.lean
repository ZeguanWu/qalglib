import QCertBench.GRAPHSTATE.Model

/-!
# GRAPHSTATE: graph states and their stabilizer (statement)

Item `GRAPHSTATE` (`items/GRAPHSTATE/ITEM.md`), library block `graphstate`. The definitions are in
`QCertBench.GRAPHSTATE.Model`, whose header records the model. This file states; it proves
nothing. `QCertBench.GRAPHSTATE.Main` proves `statement : Statement`.

## What is stated

The block: (D) for a simple graph `G = (V, E)` with neighbourhoods `N_a`,
`|G⟩ = ∏_{{a,b}∈E} U_ab |+⟩^V` with `U_ab = diag(1, 1, 1, -1)`, the `U_ab` commute and
`U_ab² = 1` (HDERVB06 Eqs. (22), (24)); `K_a = σ_x^a ∏_{b∈N_a} σ_z^b`. (T) `|G⟩` is the unique
common eigenvector with eigenvalue `+1` of the `|V|` commuting, independent Pauli operators `K_a`,
and `𝒮 = ⟨K_a⟩`, a group of `2^{|V|}` Pauli operators not containing `-1`, is its stabilizer
(HDERVB06 Proposition 2). Proof route: `σ_x^a |+⟩^V = |+⟩^V`, and `U_ab` conjugates
`K_a ↦ σ_z^b K_a`, `K_b ↦ σ_z^a K_b` and fixes the other `K_c` (Eqs. (25)–(26)).

* (D) `PlusState`, `PhaseGate`, `GraphStates`, `CorrelationOperators`: `|+⟩`; `U_ab` as CIRCUIT's
  `ctrl (phase π)` on `a, b`, as `diag(1, 1, 1, -1)` and as Eq. (22), symmetric, commuting,
  `U_ab² = 1`; `|G⟩` is a unit vector, the empty graph gives `|+⟩^V`, and `U_ab` adds or removes
  the edge `{a, b}` (HDERVB06 p. 14); `K_a` in the source's form, Hermitian, `K_a² = 1`, commuting.
* (T) `EdgeConjugation`: HDERVB06 Eqs. (25)–(26), the step of the proof of Proposition 2.
* (T) `GraphStateStabilized`: `K_a |G⟩ = |G⟩`, and every common `+1` eigenvector is a multiple of
  `|G⟩` (Proposition 2 on the vertex register).
* (T) `StabilizerGroup`: on CIRCUIT's register along any `e : V ≃ Fin n`, the `K_a` are commuting,
  independent elements of PAULI's `pauliGroup n` that fix `|G⟩`; the group `𝒮` they generate is
  abelian, omits `-1`, has `2^{|V|}` elements and equals PAULI's `pauliStabilizer` of `|G⟩`; and
  `|G⟩` is the only unit vector they fix, up to a global phase.
-/

namespace QCertBench.GRAPHSTATE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG

noncomputable section

universe u

/-! ## (D) Definitions -/

/-- **`|+⟩`** (HDERVB06 p. 14: "the pure state with state vector `|+⟩` as eigenvector of `σ_x`
with eigenvalue `+1`"): `|+⟩ = (|0⟩ + |1⟩)/√2`, a unit vector with `σ_x |+⟩ = |+⟩`. -/
def PlusState : Prop :=
  plus = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ket ![1]) ∧ ‖plus‖ = 1 ∧
    act (op1 pauliXMat) plus = plus

/-- **The phase gate `U_ab`** (HDERVB06 Eq. (22), the matrix on p. 13, and p. 14; HEB04 Eq. (10)).
CIRCUIT's controlled phase gate `ctrl (phase π)` is `diag(1, 1, 1, -1)`; placed on two distinct
vertices `a, b` (VREG's `place`, first wire `a`) it is `U_ab`; `U_ab = P^a_{z,+} + P^a_{z,-} σ_z^b`
with `P_{z,±} = (1 ± σ_z)/2` (Eq. (22); HDERVB06 Eq. (7)); `U_ab = U_ba`, `U_ab² = 1`,
`U_ab = U_ab†`, all the `U_ab` commute, and the `U_e` of an edge `e = {a, b}` is `U_ab`. -/
def PhaseGate : Prop :=
  (Gate.ctrl (Gate.phase Real.pi)).mat =
      Matrix.diagonal (fun y => if y = ![1, 1] then -1 else 1) ∧
    ∀ (V : Type u) [Fintype V] [DecidableEq V],
      (∀ (a b : V) (h : a ≠ b),
        cz a b = place (sitePair a b h) (Gate.ctrl (Gate.phase Real.pi)).mat) ∧
      (∀ a b : V, a ≠ b →
        cz a b = onSite a ((1 / 2 : ℂ) • (1 + pauliZMat)) +
          onSite a ((1 / 2 : ℂ) • (1 - pauliZMat)) * onSite b pauliZMat) ∧
      (∀ a b : V, cz a b = cz b a) ∧
      (∀ a b : V, cz a b * cz a b = 1) ∧
      (∀ a b : V, (cz a b)ᴴ = cz a b) ∧
      (∀ a b c d : V, Commute (cz a b) (cz c d)) ∧
      ∀ a b : V, czEdge s(a, b) = cz a b

/-- **Graph states** (HDERVB06 §2.1, "Graph states (I)", Eq. (24), and p. 14). `|G⟩` is a unit
vector; for the empty graph `∏_E U_ab = 1` and `|G⟩ = |+⟩^V` ("the initial state with state vector
`|+⟩^V` … can also be regarded as the graph state that corresponds to the empty graph"); and for
`a ≠ b`, `U_ab` "creates as well as deletes the edge `{a, b}`": if `G'` is `G` with the edge
`{a, b}` added modulo 2 (`E' = E Δ {{a, b}}`, HEB04 Eq. (3)), then `∏_{E'} U = U_ab ∏_E U` and
`U_ab |G⟩ = |G'⟩`. -/
def GraphStates : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V],
    (∀ (G : SimpleGraph V) [DecidableRel G.Adj], ‖graphState G‖ = 1) ∧
    czProd (⊥ : SimpleGraph V) = 1 ∧
    graphState (⊥ : SimpleGraph V) = prodState (fun _ => plus) ∧
    ∀ (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj] (a b : V), a ≠ b →
      G'.edgeSet = symmDiff G.edgeSet {s(a, b)} →
      czProd G' = cz a b * czProd G ∧ vact (cz a b) (graphState G) = graphState G'

/-- **The correlation operators** (HDERVB06 Proposition 2, p. 15: "`K_a = σ_x^a σ_z^{N_a} :=
σ_x^a ∏_{b∈N_a} σ_z^b`", "independent commuting observables"; HEB04 Eq. (5)). `K_a` is `σ_x` on
`a` times VREG's `σ_z^{N_a}`; it is Hermitian with `K_a² = 1`, and the `K_a` commute. -/
def CorrelationOperators : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ a : V, corrOp G a = onSite a pauliXMat * onSet (G.neighborFinset a) pauliZMat) ∧
    (∀ a : V, (corrOp G a)ᴴ = corrOp G a ∧ corrOp G a * corrOp G a = 1) ∧
    ∀ a b : V, Commute (corrOp G a) (corrOp G b)

/-! ## (T) HDERVB06 Proposition 2 -/

/-- **HDERVB06 Eqs. (25)–(26)** (proof of Proposition 2, p. 15; HEB04 Eqs. (12)–(13)). For `a ≠ b`:
`U_ab K_a U_ab† = σ_z^b K_a`, `U_ab K_b U_ab† = σ_z^a K_b`, `U_ab K_c U_ab† = K_c` for
`c ∉ {a, b}` ("`K_c` commutes with `U_ab`"); so conjugation by `U_ab` turns the `K_c` of `G` into
those of the graph `G'` "where the edge `{a, b}` is added modulo 2". -/
def EdgeConjugation : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    a ≠ b →
      cz a b * corrOp G a * (cz a b)ᴴ = onSite b pauliZMat * corrOp G a ∧
      cz a b * corrOp G b * (cz a b)ᴴ = onSite a pauliZMat * corrOp G b ∧
      (∀ c : V, c ≠ a → c ≠ b → cz a b * corrOp G c * (cz a b)ᴴ = corrOp G c) ∧
      ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj], G'.edgeSet = symmDiff G.edgeSet {s(a, b)} →
        ∀ c : V, cz a b * corrOp G c * (cz a b)ᴴ = corrOp G' c

/-- **HDERVB06 Proposition 2 on the vertex register.** `|G⟩` is a common eigenvector of the `K_a`
with eigenvalue `+1`, and it is the unique one: every vector `φ` with `K_a φ = φ` for all `a` is a
multiple of `|G⟩`, and a unit vector is `|G⟩` up to a global phase. -/
def GraphStateStabilized : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ a : V, vact (corrOp G a) (graphState G) = graphState G) ∧
    (∀ φ : VState V, (∀ a : V, vact (corrOp G a) φ = φ) → ∃ c : ℂ, φ = c • graphState G) ∧
    ∀ φ : VState V, ‖φ‖ = 1 → (∀ a : V, vact (corrOp G a) φ = φ) → VEqUpToPhase φ (graphState G)

/-- **HDERVB06 Proposition 2: the stabilizer in PAULI's Pauli group** (the block: "the `|V|`
commuting, independent Pauli operators `K_a`, and `𝒮 = ⟨K_a : a ∈ V⟩`, a group of `2^{|V|}` Pauli
operators not containing `-1`, is its stabilizer"). Along any bijection `e : V ≃ Fin n` to
CIRCUIT's wires: `K_a` becomes VREG's relabelled `K_a`; the `K_a` are elements of `pauliGroup n`
that commute, are independent (PAULI's `IsIndependent`: none lies in the group generated by the
others) and fix `|G⟩`; `|G⟩` is the only unit vector they all fix, up to a global phase; `𝒮` lies
in `pauliGroup n`, is abelian, does not contain `-1`, has `2^{|V|}` elements, and is PAULI's
`pauliStabilizer` of `|G⟩` (all Pauli operators that fix it). -/
def StabilizerGroup : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (e : V ≃ Fin n),
    (∀ a : V, ((corrPauli G e a : UOp n) : Op n) = relabelOp e (corrOp G a)) ∧
    (∀ a : V, corrPauli G e a ∈ pauliGroup n) ∧
    (∀ a b : V, corrPauli G e a * corrPauli G e b = corrPauli G e b * corrPauli G e a) ∧
    IsIndependent (corrPauli G e) ∧
    (∀ a : V,
      act ((corrPauli G e a : UOp n) : Op n) (relabel e (graphState G)) = relabel e (graphState G)) ∧
    (∀ φ : State n, ‖φ‖ = 1 → (∀ a : V, act ((corrPauli G e a : UOp n) : Op n) φ = φ) →
      EqUpToPhase φ (relabel e (graphState G))) ∧
    graphStabilizer G e ≤ pauliGroup n ∧
    (∀ U ∈ graphStabilizer G e, ∀ U' ∈ graphStabilizer G e, U * U' = U' * U) ∧
    (∀ U ∈ graphStabilizer G e, (U : Op n) ≠ -1) ∧
    Nat.card (graphStabilizer G e) = 2 ^ Fintype.card V ∧
    graphStabilizer G e = pauliStabilizer (relabel e (graphState G))

/-- The statement of item `GRAPHSTATE`. -/
def Statement : Prop :=
  PlusState ∧ PhaseGate.{u} ∧ GraphStates.{u} ∧ CorrelationOperators.{u} ∧
    EdgeConjugation.{u} ∧ GraphStateStabilized.{u} ∧ StabilizerGroup.{u}

end

end QCertBench.GRAPHSTATE
