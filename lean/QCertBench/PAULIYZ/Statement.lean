import QCertBench.PAULIYZ.Defs

/-!
# PAULIYZ (with PAULIX): the statement

Combined item `PAULIYZ` (`items/PAULIYZ/ITEM.md`): one named claim per library block,
`PauliYZ` (block `pauliyz`, item 197) and `PauliX` (block `paulix`, item 198). The definitions are
in `QCertBench.PAULIYZ.Defs`; both files are frozen.

## The source claims

HEB04 (arXiv:quant-ph/0307130v7), Proposition 1, p. 5: "Let `G = (V, E)` be a graph, and let `|G⟩`
be its graph state vector. If a measurement of `σ_x^{(a)}`, `σ_y^{(a)}`, or `σ_z^{(a)}` on the qubit
associated with vertex `a ∈ V` is performed, then the resulting state vector, depending on the
outcome `±1`, is given by `P^{(a)}_{i,±}|G⟩ = |i,±⟩^{(a)} ⊗ U^{(a)}_{i,±}|G′⟩`, `i = x, y, z`
(35). The resulting graph is given by `G′ = G − {a}` for `σ_z^{(a)}`, `G Δ E(N_a, N_a) − {a}` for
`σ_y^{(a)}` (36), and for `σ_x^{(a)}` by `G′ = G Δ E(N_{b_0}, N_a) Δ E(N_{b_0} ∩ N_a, N_{b_0} ∩ N_a)
Δ E({b_0}, N_a − {b_0}) − {a}` (37), for any `b_0 ∈ N_a`, if `a ∈ V` is not an isolated vertex. If
`a` is an isolated vertex, then the outcome of the `σ_x^{(a)}`-measurement is `+1`, and the state is
left unchanged." (p. 6). HEB04 works up to scalar factors (p. 5); the text after Proposition 1
(p. 6) says "both measurement results `±1` of a local Pauli measurement are attained with
probability 1/2", apart from `σ_x` at an isolated vertex. Eqs. (51)–(53), p. 11, rewrite the
results as `|τ_{b_0}(τ_a ∘ τ_{b_0}(G) − a)⟩` for `σ_x`.

HDERVB06 (arXiv:quant-ph/0602096v1), Proposition 7, p. 35: "A projective measurement of `σ_x`,
`σ_y`, or `σ_z` on the qubit associated with a vertex `a` in a graph `G` yields up to local unitaries
`U^a_{i,±}` a new graph state `|G′⟩` on the remaining vertices", Eqs. (96)–(98) with the factor
`1/√2` and Eqs. (99)–(101). Its proof (p. 36) gives the `σ_z` rule exactly (Eq. (102)) and the
`σ_y` rule only up to a global phase (Eq. (105), "`∝`"); the `σ_x` rule "can be derived along the
same lines using eq. (103)".

## The claims

* `PauliYZ` (block `pauliyz`):
  * `ZRule`: Eqs. (96), (99) as printed, exactly: `P^a_{z,±}|G⟩ = (1/√2) |z,±⟩^a ⊗ U^a_{z,±}|G ∖ a⟩`.
  * `YRule`: Eqs. (97), (100) up to a global phase: `P^a_{y,±}|G⟩ = c |y,±⟩^a ⊗ U^a_{y,±}|τ_a(G) ∖ a⟩`
    with `|c| = 1/√2`. `τ_a(G) ∖ a` is HEB04's `G Δ E(N_a, N_a) − {a}` (item LOCALCOMP's `localComp`,
    `E(N_a, N_a)` read as all pairs).
  * `YZMeasurement`: the measurements of `σ_z` and `σ_y` at `a` are projective (CIRCUIT's
    `IsProjMeas`); each outcome has probability `1/2` (CIRCUIT's `prob`); the state after the
    outcome (CIRCUIT's `post`) is `|z,±⟩^a ⊗ U^a_{z,±}|G ∖ a⟩` exactly and
    `|y,±⟩^a ⊗ U^a_{y,±}|τ_a(G) ∖ a⟩` up to a global phase.
* `PauliX` (block `paulix`):
  * `XRule`: for `b_0 ∈ N_a`, Eqs. (98), (101) and HEB04 Eq. (53) up to a global phase,
    `P^a_{x,±}|G⟩ = c |x,±⟩^a ⊗ U^a_{x,±}|τ_{b_0}(τ_a ∘ τ_{b_0}(G) − a)⟩` with `|c| = 1/√2`; and the
    same with HEB04's Eq. (37) graph (HEB04 Eqs. (33)–(35), (37)).
  * `XGraphForm`: the two graphs agree: `τ_{b_0}(τ_a ∘ τ_{b_0}(G) − a)` is HEB04's Eq. (37) graph.
  * `XIsolated`: at an isolated vertex, `P^a_{x,+}|G⟩ = |G⟩`, `P^a_{x,−}|G⟩ = 0`, and
    `|G⟩ = |x,+⟩^a ⊗ |G ∖ a⟩` ("the state is left unchanged").
  * `XMeasurement`: the measurement of `σ_x` at `a` is projective; at a non-isolated vertex each
    outcome has probability `1/2` and leaves the `XRule` state up to a global phase; at an isolated
    vertex the outcome `+1` has probability `1` and the state after it is `|G⟩`.

Not claimed: HEB04 Table I and HDERVB06 Table II (commutation relations for later measurements) and
sequences of measurements (not in the blocks); "the resulting graph states arising from different
choices of `b_0` and `b_0′` will be equivalent up to the local unitary `U_{b_0′}U†_{b_0}`" (HEB04
p. 6; HDERVB06 p. 35), asserted without proof (rule 5; issue PAULIYZ-1).
-/

namespace QCertBench.PAULIYZ

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP

noncomputable section

universe u

/-! ## Block `pauliyz` -/

/-- **The `σ_z` rule** (HDERVB06 Eqs. (96), (99), p. 35, proved exactly by Eq. (102), p. 36; HEB04
Eqs. (31), (35), (36)): `P^a_{z,±}|G⟩ = (1/√2) |z,±⟩^a ⊗ U^a_{z,±}|G ∖ a⟩`. -/
def ZRule : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (s : Fin 2),
    pauliMeas a 3 s (graphState G) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        withVertex a (zKet s) (vact (uZ G a s) (graphState (deleteVertex G a)))

/-- **The `σ_y` rule** (HDERVB06 Eqs. (97), (100), p. 35, with its proof Eqs. (104)–(105), p. 36;
HEB04 Eqs. (32), (35), (36)), up to a global phase: `P^a_{y,±}|G⟩ = c |y,±⟩^a ⊗ U^a_{y,±}|τ_a(G) ∖ a⟩`
with `|c| = 1/√2`. -/
def YRule : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (s : Fin 2),
    ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ∧
      pauliMeas a 2 s (graphState G) =
        c • withVertex a (yKet s) (vact (uY G a s) (graphState (deleteVertex (localComp G a) a)))

/-- **The `σ_z` and `σ_y` measurements** (HDERVB06 p. 35: "a projective measurement"; HEB04 p. 6:
"both measurement results `±1` of a local Pauli measurement are attained with probability 1/2";
HDERVB06 p. 36, "with probability `1/2`"): projective (CIRCUIT's `IsProjMeas`), each outcome with
probability `1/2`, and the state after it (CIRCUIT's `post`) is the rule's state, exactly for `σ_z`
and up to a global phase for `σ_y`. -/
def YZMeasurement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V),
    IsProjMeas (pauliMeas a 3) ∧ IsProjMeas (pauliMeas a 2) ∧
    (∀ s : Fin 2, prob (pauliMeas a 3) (graphState G) s = 1 / 2 ∧
      post (pauliMeas a 3) (graphState G) s =
        withVertex a (zKet s) (vact (uZ G a s) (graphState (deleteVertex G a)))) ∧
    ∀ s : Fin 2, prob (pauliMeas a 2) (graphState G) s = 1 / 2 ∧
      VEqUpToPhase (post (pauliMeas a 2) (graphState G) s)
        (withVertex a (yKet s) (vact (uY G a s) (graphState (deleteVertex (localComp G a) a))))

/-- **The claim of block `pauliyz`.** -/
def PauliYZ : Prop :=
  ZRule.{u} ∧ YRule.{u} ∧ YZMeasurement.{u}

/-! ## Block `paulix` -/

/-- **The `σ_x` rule** at a non-isolated vertex `a`, for any `b_0 ∈ N_a` (HDERVB06 Eqs. (98), (101),
p. 35; HEB04 Eqs. (33)–(35), (37), p. 5, and Eq. (53), p. 11), up to a global phase:
`P^a_{x,±}|G⟩ = c |x,±⟩^a ⊗ U^a_{x,±}|τ_{b_0}(τ_a ∘ τ_{b_0}(G) − a)⟩` with `|c| = 1/√2`, and the same
with HEB04's Eq. (37) graph. -/
def XRule : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b0 : V)
    (h : G.Adj a b0) (s : Fin 2),
    (∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ∧
      pauliMeas a 1 s (graphState G) =
        c • withVertex a (xKet s) (vact (uX G h s) (graphState (xGraph G h)))) ∧
    ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ∧
      pauliMeas a 1 s (graphState G) =
        c • withVertex a (xKet s) (vact (uX G h s) (graphState (heb37Graph G a b0)))

/-- **The two forms of the graph** (HEB04 Eq. (37), p. 5, and Eq. (53), p. 11; HDERVB06 Eq. (98)):
`τ_{b_0}(τ_a ∘ τ_{b_0}(G) − a) = G Δ E(N_{b_0}, N_a) Δ E(N_{b_0} ∩ N_a, N_{b_0} ∩ N_a)
Δ E({b_0}, N_a − {b_0}) − {a}`. -/
def XGraphForm : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b0 : V)
    (h : G.Adj a b0),
    xGraph G h = heb37Graph G a b0

/-- **`σ_x` at an isolated vertex** (HEB04 Proposition 1, p. 6: "the outcome of the
`σ_x^{(a)}`-measurement is `+1`, and the state is left unchanged"; HDERVB06 p. 35 and footnote 19,
p. 36: "`|G⟩ = |+⟩^a ⊗ |G′⟩^{V∖a}` … a `σ_x`-measurement yields `+1` with probability 1"). -/
def XIsolated : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V),
    (∀ b, ¬ G.Adj a b) →
      pauliMeas a 1 0 (graphState G) = graphState G ∧ pauliMeas a 1 1 (graphState G) = 0 ∧
        graphState G = withVertex a (xKet 0) (graphState (deleteVertex G a))

/-- **The `σ_x` measurement**: projective; at a non-isolated vertex each outcome has probability
`1/2` (HEB04 p. 6) and leaves the `XRule` state up to a global phase; at an isolated vertex the
outcome `+1` has probability `1` and leaves `|G⟩`. -/
def XMeasurement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V),
    IsProjMeas (pauliMeas a 1) ∧
    (∀ (b0 : V) (h : G.Adj a b0) (s : Fin 2),
      prob (pauliMeas a 1) (graphState G) s = 1 / 2 ∧
      VEqUpToPhase (post (pauliMeas a 1) (graphState G) s)
        (withVertex a (xKet s) (vact (uX G h s) (graphState (xGraph G h))))) ∧
    ((∀ b, ¬ G.Adj a b) →
      prob (pauliMeas a 1) (graphState G) 0 = 1 ∧ post (pauliMeas a 1) (graphState G) 0 = graphState G)

/-- **The claim of block `paulix`.** -/
def PauliX : Prop :=
  XRule.{u} ∧ XGraphForm.{u} ∧ XIsolated.{u} ∧ XMeasurement.{u}

/-- **The statement of the combined item**: one claim per block. -/
def Statement : Prop :=
  PauliYZ.{u} ∧ PauliX.{u}

end

end QCertBench.PAULIYZ
