import QCertBench.LOCALCOMP.Model

/-!
# LOCALCOMP: local complementation as a local Clifford unitary (statement)

Item `LOCALCOMP` (`items/LOCALCOMP/ITEM.md`), library block `localcomp`. The definitions are in
`QCertBench.LOCALCOMP.Model` (and GRAPHSTATE's, VREG's and PAULI's `Model.lean`), whose headers
record the model. This file states; it proves nothing. `QCertBench.LOCALCOMP.Main` proves
`statement : Statement`.

## What is stated

The block: (D) the local complement `τ_a(G)` replaces the subgraph induced on `N_a` by its
complement and leaves the rest unchanged; on adjacency matrices over `𝔽₂`,
`g_a(θ) = θ + θΛ_aθ + Λ` (VDD04 Definition 1); `τ_a` does not change `N_a` and is an involution.
(T) The LC rule: `|τ_a(G)⟩ = U^τ_a(G)|G⟩` up to a global phase, with the local Clifford unitary
`U^τ_a(G) = e^{−i π/4 σ_x^a} ∏_{b∈N_a} e^{i π/4 σ_z^b}` (HDERVB06 Proposition 5, Eqs. (42)–(43);
HEB04 Proposition 8, Eq. (49)). Proof: conjugation by `U^τ_a` fixes `K_c` for `c ∉ N_a` and maps
`K_b` to `K'_a K'_b` for `b ∈ N_a`, so it carries the stabilizer of `|G⟩` onto that of `|τ_a(G)⟩`
(HEB04 Eqs. (94)–(96); HDERVB06 Eq. (44)). VDD04 Theorem 2 gives the same action on generator
matrices in the binary picture.

* `LocalComplement`: (D) on graphs: the induced subgraph on `N_a` is complemented (Mathlib's
  `induce` and `ᶜ`) and every other pair keeps its adjacency; HEB04's `E' = E Δ E(N_a, N_a)`;
  `N_a` is unchanged; `τ_a ∘ τ_a = id`.
* `MatrixForm`: (D) on adjacency matrices over `ZMod 2` (VDD04 Definition 1): exactly one diagonal
  `Λ` clears the diagonal of `θ + θΛ_aθ + Λ`, and with it the result is the adjacency matrix of
  `τ_a(G)`.
* `BinaryTheorem2`: VDD04 Theorem 2 as a statement about binary matrices only:
  `Q_a = [[I, diag(θ_a)], [Λ_a, I]]` has invertible `2 × 2` blocks, `Λ_aθ + I` is invertible and
  `(θ + diag(θ_a))(Λ_aθ + I)⁻¹` is the adjacency matrix of `τ_a(G)` (with zero diagonal). Its
  meaning for states rests on VDD04 Eq. (1) and the Clifford–symplectic correspondence, which
  VDD04 cites without proof (issue GS-4), so no claim about states is drawn from it.
* `QuarterRotations`: HDERVB06 Eq. (40): `e^{±i π/4 σ_j}` squares to `±iσ_j` (it is a square root
  of `±iσ_j`, issue GS-2) and is in PAULI's one-qubit Clifford group.
* `LCOperator`: HDERVB06 Eq. (43): `U^τ_a(G)` is the tensor product of the one-site factors
  (`e^{−i π/4 σ_x}` at `a`, `e^{i π/4 σ_z}` on `N_a`, `1` elsewhere), unitary, `∝ √K_a`
  (`(U^τ_a)² = c K_a` with `|c| = 1`), and a local Clifford unitary: in PAULI's Clifford group on
  CIRCUIT's wires along any bijection `e : V ≃ Fin n` (HDERVB06 Eq. (37)).
* `Conjugation`: HDERVB06 Eq. (44) and the display after it; HEB04 Eqs. (94)–(95):
  `U K_c U† = K'_c` for `c ∉ N_a` and `U K_b U† = K'_a K'_b` for `b ∈ N_a`, on the vertex register,
  with `K'` the correlation operators of `τ_a(G)`.
* `StabilizerMap`: the same in PAULI's `U(2ⁿ)` along any `e : V ≃ Fin n`, and HEB04 Eq. (96):
  conjugation by `U^τ_a` maps GRAPHSTATE's stabilizer `𝒮` of `|G⟩` onto that of `|τ_a(G)⟩`.
* `LCRule`: HDERVB06 Proposition 5 and HEB04 Proposition 8, up to a global phase (VREG's
  `VEqUpToPhase`; PAULI's `EqUpToPhase` on CIRCUIT's register along any `e`); and the first
  sentence of Proposition 5, "one obtains an LC-equivalent graph state": `|τ_a(G)⟩` is exactly
  `(⊗_v B_v)|G⟩` for one-qubit Clifford unitaries `B_v`. The printed Eq. (42) as an exact equality
  `|τ_a(G)⟩ = U^τ_a(G)|G⟩` is false (an isolated vertex `a` gives the phase `e^{−iπ/4}`;
  `Sanity.printed_eq42_false`), so it is not stated (issue LOCALCOMP-1).
* `LCSequence`: HDERVB06 p. 22, "a sequence LC-rule applications yields an LC-equivalent graph
  state" (the "if" direction of Proposition 5's second sentence). The "only if" direction is VDD04
  Theorem 3 (block `lcequiv`, not a target, issue GS-4) and is not stated.
-/

namespace QCertBench.LOCALCOMP

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

universe u

/-- **(D) Local complementation on graphs** (HDERVB06 p. 20; HEB04 p. 10; VDD04 Definition 1).
`τ_a(G)` "complement[s] the subgraph of `G` induced by the neighborhood `N_a` of `a`": the subgraph
of `τ_a(G)` induced on `N_a` is the complement of `G[N_a]` (Mathlib's `induce` and `ᶜ`), and every
pair of vertices not both in `N_a` keeps its adjacency ("leaving the rest of the graph unchanged");
HEB04's edge form `E' = E Δ E(N_a, N_a)`, with `E(N_a, N_a)` all pairs of distinct vertices of
`N_a` (issue GS-5); `τ_a` does not change `N_a`; and `τ_a` is an involution (VDD04 p. 4: "The
transformations `g_i` are obviously their own inverses"). -/
def LocalComplement : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V) (a : V),
    (localComp G a).induce (G.neighborSet a) = (G.induce (G.neighborSet a))ᶜ ∧
    (∀ b c : V, ¬ (G.Adj a b ∧ G.Adj a c) → ((localComp G a).Adj b c ↔ G.Adj b c)) ∧
    (localComp G a).edgeSet =
      symmDiff G.edgeSet {e : Sym2 V | ¬ e.IsDiag ∧ ∀ v ∈ e, G.Adj a v} ∧
    (localComp G a).neighborSet a = G.neighborSet a ∧
    localComp (localComp G a) a = G

/-- **(D) The matrix form** (VDD04 Definition 1, p. 4): "In terms of adjacency matrices, `g_i` maps
`θ ∈ Θ` to `g_i(θ) = θ + θΛ_iθ + Λ`, where `Λ_i` has a 1 on the `i`th diagonal entry and zeros
elsewhere and `Λ` is a diagonal matrix such as to yield zeros on the diagonal of `g_i(θ)`". Over
`ZMod 2`, with `θ` the adjacency matrix of `G`: exactly one diagonal `Λ = diag(d)` gives zeros on
the diagonal, and for it `θ + θΛ_aθ + Λ` is the adjacency matrix of `τ_a(G)`. -/
def MatrixForm : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V),
    let θ : Matrix V V (ZMod 2) := G.adjMatrix (ZMod 2)
    let Λa : Matrix V V (ZMod 2) := diagonal (Pi.single a 1)
    (∃! d : V → ZMod 2, ∀ j : V, (θ + θ * Λa * θ + diagonal d) j j = 0) ∧
    ∀ d : V → ZMod 2, (∀ j : V, (θ + θ * Λa * θ + diagonal d) j j = 0) →
      θ + θ * Λa * θ + diagonal d = (localComp G a).adjMatrix (ZMod 2)

/-- **VDD04 Theorem 2** (p. 5), in the binary picture only: "`g_i(θ) = Q_i(θ)`, where
`Q_i = [[I, diag(θ_i)], [Λ_i, I]] ∈ C^l`", with `Q(θ) := (Aθ + B)(Cθ + D)⁻¹` (Eq. (3)), `C^l` the
`2n × 2n` binary matrices with diagonal blocks whose `2 × 2` submatrices
`[[A_jj, B_jj], [C_jj, D_jj]]` are invertible (p. 3; over `ZMod 2`, determinant
`A_jj D_jj + B_jj C_jj = 1`), and `θ ∈ dom(Q)` meaning `Cθ + D` invertible and `Q(θ)` with zero
diagonal (p. 4). The blocks are diagonal by construction. -/
def BinaryTheorem2 : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V),
    let θ : Matrix V V (ZMod 2) := G.adjMatrix (ZMod 2)
    let A : Matrix V V (ZMod 2) := 1
    let B : Matrix V V (ZMod 2) := diagonal fun j => θ a j
    let C : Matrix V V (ZMod 2) := diagonal (Pi.single a 1)
    let D : Matrix V V (ZMod 2) := 1
    (∀ j : V, A j j * D j j + B j j * C j j = 1) ∧
    IsUnit (C * θ + D) ∧
    (∀ j : V, ((A * θ + B) * (C * θ + D)⁻¹) j j = 0) ∧
    (A * θ + B) * (C * θ + D)⁻¹ = (localComp G a).adjMatrix (ZMod 2)

/-- **HDERVB06 Eq. (40)** (p. 19): `√(±iσ_j) = e^{±i π/4 σ_j}`, `j = 1, 2, 3`. Each is a square
root of `±iσ_j` (issue GS-2: "`(±iσ)^{1/2}`" with this branch), and each is a one-qubit Clifford
unitary (an element of PAULI's `cliffordGroup 1`, the normalizer of the Pauli group in `U(2)`,
HDERVB06 Eq. (38)). -/
def QuarterRotations : Prop :=
  ∀ j : Fin 4, j ≠ 0 →
    expPauli (Real.pi / 4) j * expPauli (Real.pi / 4) j = Complex.I • pauliMat j ∧
    expPauli (-(Real.pi / 4)) j * expPauli (-(Real.pi / 4)) j = (-Complex.I) • pauliMat j ∧
    (∃ U : UOp 1, (U : Op 1) = op1 (expPauli (Real.pi / 4) j) ∧ U ∈ cliffordGroup 1) ∧
    ∃ U : UOp 1, (U : Op 1) = op1 (expPauli (-(Real.pi / 4)) j) ∧ U ∈ cliffordGroup 1

/-- **HDERVB06 Eq. (43)** (p. 21; HEB04 Eq. (49)): `U^τ_a(G) = e^{−i π/4 σ_x^a} e^{i π/4 σ_z^{N_a}}`
"`∝ √K_a` is a local Clifford unitary". Stated as: `U^τ_a(G)` is the tensor product of the one-site
factors `e^{−i π/4 σ_x}` at `a`, `e^{i π/4 σ_z}` on `N_a` and `1` elsewhere (each in
`cliffordGroup 1` by `QuarterRotations`); it is unitary; `(U^τ_a)² = c K_a` with `|c| = 1` (the
reading of "`∝ √K_a`", issue GS-2); and along any bijection `e : V ≃ Fin n` it is an element of
PAULI's Clifford group on `n` wires, so it maps the Pauli group onto itself (HDERVB06 Eq. (37)). -/
def LCOperator : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V),
    lcOp G a = siteProd (fun v => if v = a then expPauli (-(Real.pi / 4)) 1
      else if G.Adj a v then expPauli (Real.pi / 4) 3 else 1) ∧
    lcOp G a ∈ unitaryGroup (VQubits V) ℂ ∧
    (∃ c : ℂ, ‖c‖ = 1 ∧ lcOp G a * lcOp G a = c • corrOp G a) ∧
    ∀ (n : ℕ) (e : V ≃ Fin n),
      ∃ U : UOp n, (U : Op n) = relabelOp e (lcOp G a) ∧ U ∈ cliffordGroup n

/-- **The conjugation step of the proof** (HDERVB06 Eq. (44) and the display after it, p. 21;
HEB04 Eqs. (94)–(95), p. 15), on the vertex register: with `K'_c` the correlation operators of
`τ_a(G)`, `U^τ_a K_c (U^τ_a)† = K'_c` for `c ∉ N_a` (including `c = a`), and
`U^τ_a K_b (U^τ_a)† = K'_a K'_b` for `b ∈ N_a`. -/
def Conjugation : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V),
    (∀ c : V, ¬ G.Adj a c →
      lcOp G a * corrOp G c * (lcOp G a)ᴴ = corrOp (localComp G a) c) ∧
    ∀ b : V, G.Adj a b →
      lcOp G a * corrOp G b * (lcOp G a)ᴴ = corrOp (localComp G a) a * corrOp (localComp G a) b

/-- **The stabilizer is carried over** (HEB04 Eq. (96), p. 15: `⟨U K_G^{(c)} U†⟩_{c∈V} =
⟨K_{G'}^{(c)}⟩_{c∈V}`; HDERVB06 p. 22), in PAULI's `U(2ⁿ)` on CIRCUIT's wires along any bijection
`e : V ≃ Fin n`: for every unitary `U` whose matrix is `U^τ_a(G)` on the wires, `U K_c U⁻¹ = K'_c`
for `c ∉ N_a`, `U K_b U⁻¹ = K'_a K'_b` for `b ∈ N_a`, and conjugation by `U` maps GRAPHSTATE's
stabilizer `𝒮` of `|G⟩` onto the stabilizer of `|τ_a(G)⟩`. -/
def StabilizerMap : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (n : ℕ) (e : V ≃ Fin n) (U : UOp n), (U : Op n) = relabelOp e (lcOp G a) →
    (∀ c : V, ¬ G.Adj a c → U * corrPauli G e c * U⁻¹ = corrPauli (localComp G a) e c) ∧
    (∀ b : V, G.Adj a b →
      U * corrPauli G e b * U⁻¹ = corrPauli (localComp G a) e a * corrPauli (localComp G a) e b) ∧
    (graphStabilizer G e).map (MulAut.conj U).toMonoidHom = graphStabilizer (localComp G a) e

/-- **The LC rule** (HDERVB06 Proposition 5, Eq. (42), p. 21; HEB04 Proposition 8, Eq. (49),
p. 10): `|τ_a(G)⟩ = U^τ_a(G)|G⟩` up to a global phase, on the vertex register (VREG's
`VEqUpToPhase`) and on CIRCUIT's register along any bijection `e : V ≃ Fin n` (PAULI's
`EqUpToPhase`); and "by local complementation of a graph `G` at some vertex `a ∈ V` one obtains an
LC-equivalent graph state": `|τ_a(G)⟩ = (⊗_v B_v)|G⟩` exactly, for one-qubit Clifford unitaries
`B_v` (HDERVB06 p. 19: "`|G'⟩ = U|G⟩`" with `U` in the local Clifford group). -/
def LCRule : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V),
    VEqUpToPhase (graphState (localComp G a)) (vact (lcOp G a) (graphState G)) ∧
    (∀ (n : ℕ) (e : V ≃ Fin n),
      EqUpToPhase (relabel e (graphState (localComp G a)))
        (act (relabelOp e (lcOp G a)) (relabel e (graphState G)))) ∧
    ∃ B : V → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ v : V, ∃ U : UOp 1, (U : Op 1) = op1 (B v) ∧ U ∈ cliffordGroup 1) ∧
      graphState (localComp G a) = vact (siteProd B) (graphState G)

/-- **A sequence of LC-rule applications** (HDERVB06 p. 22: "This proves that a sequence LC-rule
applications yields an LC-equivalent graph state"; the "if" direction of the second sentence of
Proposition 5): for vertices `a_1, …, a_k` (the list `l`, applied from its head), the graph state of
`G' = τ_{a_k} ∘ ⋯ ∘ τ_{a_1}(G)` is `(⊗_v B_v)|G⟩` for one-qubit Clifford unitaries `B_v`. `G'` is
given with its own decidable adjacency. -/
def LCSequence : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V)
    (G' : SimpleGraph V) [DecidableRel G'.Adj], G' = l.foldl localComp G →
    ∃ B : V → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ v : V, ∃ U : UOp 1, (U : Op 1) = op1 (B v) ∧ U ∈ cliffordGroup 1) ∧
      graphState G' = vact (siteProd B) (graphState G)

/-- The statement of item `LOCALCOMP`. -/
def Statement : Prop :=
  LocalComplement.{u} ∧ MatrixForm.{u} ∧ BinaryTheorem2.{u} ∧ QuarterRotations ∧
    LCOperator.{u} ∧ Conjugation.{u} ∧ StabilizerMap.{u} ∧ LCRule.{u} ∧ LCSequence.{u}

end

end QCertBench.LOCALCOMP
