import QCertBench.CLUSTER2DUNIV.Model

/-!
# KITAEVCHAIN: measurement patterns on glued graphs (definitions)

Item `KITAEVCHAIN` (`items/KITAEVCHAIN/ITEM.md`), library block `kitaevmbqc` (family MBSIM), second part:
the glued-graph pattern framework (scope decision of 2026-11-16, `items/KITAEVCHAIN/SCOPE_2026-11-16.md`).
This file only defines; `QCertBench.KITAEVCHAIN.Statement` states the claims. Items KITAEVGEN and
HUBBARDMBQC build on these definitions, so every definition below is part of the frozen statement.

## Why

LQRSS22 (arXiv:2110.14642v2) builds its patterns for `N` sites from drawn panels (Figs. S3–S6), each a
set of sites of the square lattice. The panels are "combined" (SM p. 8): the output qubit of one
panel is the input qubit of the next (Fig. 2(a), "information flow"). For the Kitaev chain with
`N ≥ 4`, and for `N = 3` with `M ≥ 2`, the drawn panels cannot be placed in one square lattice with
these identifications (issue MBS-15). So the faithful reading of the combined pattern is the graph
state of the **glued graph**: the panels' own lattice graphs, glued at the shared qubits. The cluster
model of items CLUSTER, GADGETTHM and CLUSTER2DUNIV only knows induced subgraphs of `ℤ^d`, and its
concatenation (`CLUSTER2DUNIV.ConcatOutput`) needs gates on all logical qubits. This file defines
RBB03's Scheme 1 on any finite graph, with gates that may act on some of the logical qubits only.

## Sources

* R. Raussendorf, D. E. Browne, H. J. Briegel, arXiv:quant-ph/0301052v2 (library source `RBB03`): §II D,
  Scheme 1 (Eqs. (40)–(46)) and the concatenation of gate simulations (Eqs. (52)–(68)), pp. 7–10; on
  any graph state through §I's remark that cluster states are graph states (p. 4) and M. Hein, J. Eisert,
  H. J. Briegel, arXiv:quant-ph/0307130v7 (`HEB04`) Eq. (9) (the graph state `∏_{E} U_ab |+⟩^V`).
* LQRSS22: SM §III.A, pp. 6–9 (the panels of Figs. S3–S4 and their combination).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Qubits and edges.** The qubits are named by any type `Q` with decidable equality. A pattern has a
  finite set `C ⊆ Q` of qubits and a finite set `E` of edges (unordered pairs, Mathlib's `Sym2 Q`), each
  inside `C`; its graph is `edgeGraph C E` (two distinct qubits of `C` are adjacent when their pair is
  in `E`), and its entangler is item GRAPHSTATE's `czProd` of that graph (`∏_{{a,b}∈E} U_ab`).
* **An open pattern** (`OPat Q n`) has `n` logical qubits: inputs and outputs, each an embedding of
  `Fin n` into `C` (the order of the logical qubits). Inputs and outputs may overlap: wire `i` is
  **idle** when `inp i = out i` (that qubit is neither measured nor entangled by the gate). Every qubit
  that is not an output is measured.
* **Scheme 1 on a graph** (`OPat.output`): the input read in on the input qubits and `|+⟩` on the
  others (RBB03 Eq. (41); item GADGETTHM's `readIn`), entangled by `czProd`, then projected on the
  outcomes `s` of the measurements `r` of all non-outputs (item GADGETTHM's `measProj`, RBB03
  Eqs. (43)–(44)). Directions and outcomes are functions on `Q`; only their values on the measured
  qubits are read. The inputs are measured like every other non-output, in the direction `r` gives
  (Scheme 1's `σ_x` is the choice `r = x̂` there).
* **Realizing a gate** (`OPat.Realizes`): item CLUSTER2DUNIV's `Realizes` on this graph: on the branch
  `s`, the output is `μ(x|_{C∖C_O}) · (U |ψ_in⟩)(x ∘ out)` for every input, with `μ ≠ 0` independent of the
  input (RBB03 Eqs. (45)–(46)).
* **Gluing** (`OPat.glue`): a pattern `B` on `k` of the `n` logical qubits, chosen by `σ : Fin k ↪ Fin n`,
  is glued to a pattern `A` on all `n` at `A`'s outputs: the union of the qubits and of the edges, the
  inputs of `A`, and as outputs those of `B` on the wires of `σ` and those of `A` elsewhere. The gate on
  the wires of `σ` is item CIRCUIT's `embed σ U`.
* **Pieces from the lattice** (`OPat.ofCluster`): a gate cluster of item GADGETTHM on `C ⊆ ℤ^d` with the
  lattice edges of `C` (`latEdges`, the induced subgraph, item CLUSTER), so that the patterns of items
  CLUSTERGATES, ZZPATTERN and COMPACTIFY become pieces. `OPat.map` places a pattern along a map of the
  qubit names that is injective on its qubits.
* **Panels and the glued graph** (`Panel`, `gluedVerts`, `gluedEdges`): a drawn panel is a finite set of
  lattice sites with a map placing each site in `Q`; sites of different panels that are the same qubit
  have the same image. The glued graph of a finite family of panels has the union of the images of
  their sites as qubits and the union of the images of their lattice edges as edges.
-/

namespace QCertBench.KITAEVCHAIN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.CLUSTER QCertBench.GADGETTHM

noncomputable section

universe u v

/-! ## Graphs given by edge sets -/

section Graph

variable {Q : Type u} [DecidableEq Q]

/-- **The graph of the edge set `E` on the qubits `C`**: two distinct qubits of `C` are adjacent when
their unordered pair is in `E`. -/
def edgeGraph (C : Finset Q) (E : Finset (Sym2 Q)) : SimpleGraph C where
  Adj a b := a ≠ b ∧ s(a.1, b.1) ∈ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (C : Finset Q) (E : Finset (Sym2 Q)) : DecidableRel (edgeGraph C E).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ s(a.1, b.1) ∈ E))

end Graph

/-! ## Open patterns -/

/-- **An open pattern on `n` logical qubits**: qubits `C ⊆ Q`, edges `E` inside `C`, and the input and
output qubits in the order of the logical qubits. Wire `i` is idle when `inp i = out i`. -/
structure OPat (Q : Type u) [DecidableEq Q] (n : ℕ) where
  /-- The qubits. -/
  C : Finset Q
  /-- The edges of the graph. -/
  E : Finset (Sym2 Q)
  /-- Every edge joins qubits of `C`. -/
  edges_sub : E ⊆ C.sym2
  /-- The input qubits, in the order of the logical qubits. -/
  inp : Fin n ↪ C
  /-- The output qubits, in the order of the logical qubits. -/
  out : Fin n ↪ C

namespace OPat

variable {Q : Type u} [DecidableEq Q] {n : ℕ} (P : OPat Q n)

/-- The output qubits `C_O`. -/
def CO : Finset P.C :=
  Finset.univ.map P.out

/-- The graph of the pattern. -/
abbrev graph : SimpleGraph P.C :=
  edgeGraph P.C P.E

/-- **The prepared state** (RBB03 Eq. (41), item GADGETTHM's `readIn`): `ψ_in` on the input qubits and
`|+⟩` on the other qubits, in coordinates `ψ_in(x ∘ inp) · (1/√2)^{|C|−n}`. -/
def readIn (ψ : State n) : VState P.C :=
  WithLp.toLp 2 fun x => ψ (fun i => x (P.inp i)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (P.C.card - n)

/-- **Scheme 1 on the graph of the pattern** (RBB03 Eqs. (41)–(44)): the prepared state, entangled by
`∏_{{a,b}∈E} U_ab` (item GRAPHSTATE's `czProd`), projected on the outcomes `s` of the measurements `r`
of all qubits that are not outputs (item GADGETTHM's `measProj`); unnormalized. -/
def output (r : Q → EuclideanSpace ℝ (Fin 3)) (s : Q → Fin 2) (ψ : State n) : VState P.C :=
  vact (GADGETTHM.measProj (Finset.univ \ P.CO) (fun a => r a) (fun a => s a) * czProd P.graph)
    (P.readIn ψ)

/-- **The pattern realizes `U` on the branch `s`** (RBB03 Eqs. (45)–(46), item CLUSTER2DUNIV's
`Realizes` on this graph): the output is `μ(x|_{C∖C_O}) · (U |ψ_in⟩)(x ∘ out)` for every input, with
`μ ≠ 0` the same for every input. -/
def Realizes (r : Q → EuclideanSpace ℝ (Fin 3)) (s : Q → Fin 2) (U : Op n) : Prop :=
  ∃ μ : ({a : P.C // a ∉ P.CO} → Fin 2) → ℂ, μ ≠ 0 ∧
    ∀ (ψ : State n) (x : VQubits P.C),
      P.output r s ψ x = μ (fun a => x a.1) * act U ψ (fun i => x (P.out i))

end OPat

/-! ## Gluing -/

section Glue

variable {Q : Type u} [DecidableEq Q]

/-- `C₁` inside `C₁ ∪ C₂`. -/
def inclL (C₁ C₂ : Finset Q) : C₁ ↪ (C₁ ∪ C₂ : Finset Q) :=
  ⟨fun a => ⟨a.1, Finset.mem_union_left _ a.2⟩,
    fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩

/-- `C₂` inside `C₁ ∪ C₂`. -/
def inclR (C₁ C₂ : Finset Q) : C₂ ↪ (C₁ ∪ C₂ : Finset Q) :=
  ⟨fun a => ⟨a.1, Finset.mem_union_right _ a.2⟩,
    fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩

variable {n k : ℕ}

/-- The output of wire `j` of the glued pattern: `B`'s output of the wire `i` with `σ i = j`, and `A`'s
output if `j` is not a wire of `σ`. -/
def glueOut (A : OPat Q n) (B : OPat Q k) (σ : Fin k ↪ Fin n) (j : Fin n) : (A.C ∪ B.C : Finset Q) :=
  if h : ∃ i, σ i = j then inclR A.C B.C (B.out h.choose) else inclL A.C B.C (A.out j)

lemma glueOut_injective (A : OPat Q n) (B : OPat Q k) (σ : Fin k ↪ Fin n)
    (hov : ∀ a ∈ A.C, a ∈ B.C → ∃ i, (A.out (σ i) : Q) = a) : Function.Injective (glueOut A B σ) := by
  have key : ∀ j j' (hj : ∃ i, σ i = j), ¬ (∃ i, σ i = j') →
      glueOut A B σ j ≠ glueOut A B σ j' := by
    intro j j' hj hj' h
    rw [glueOut, glueOut, dite_eq_left hj, dite_eq_right hj'] at h
    have hv : ((A.out j' : A.C) : Q) = (B.out hj.choose : Q) := (congrArg Subtype.val h).symm
    obtain ⟨i', hi'⟩ := hov _ (A.out j').2 (hv ▸ (B.out hj.choose).2)
    exact hj' ⟨i', A.out.injective (Subtype.ext hi')⟩
  intro j j' h
  by_cases hj : ∃ i, σ i = j <;> by_cases hj' : ∃ i, σ i = j'
  · rw [glueOut, glueOut, dite_eq_left hj, dite_eq_left hj'] at h
    rw [← hj.choose_spec, ← hj'.choose_spec, B.out.injective ((inclR A.C B.C).injective h)]
  · exact absurd h (key j j' hj hj')
  · exact absurd h.symm (key j' j hj' hj)
  · rw [glueOut, glueOut, dite_eq_right hj, dite_eq_right hj'] at h
    exact A.out.injective ((inclL A.C B.C).injective h)

/-- **`B` glued to `A` on the wires `σ`** (RBB03 Eqs. (52)–(53), for a gate on some of the logical
qubits): the qubits `C_A ∪ C_B`, the edges `E_A ∪ E_B`, the inputs of `A`, and the outputs of `B` on the
wires of `σ` and of `A` elsewhere. The hypothesis `hov` (the two patterns share only outputs of `A` on
the wires of `σ`) makes the outputs distinct. -/
def OPat.glue (A : OPat Q n) (B : OPat Q k) (σ : Fin k ↪ Fin n)
    (hov : ∀ a ∈ A.C, a ∈ B.C → ∃ i, (A.out (σ i) : Q) = a) : OPat Q n where
  C := A.C ∪ B.C
  E := A.E ∪ B.E
  edges_sub e he := by
    rw [Finset.mem_sym2_iff]
    rcases Finset.mem_union.1 he with h | h
    · exact fun a ha => Finset.mem_union_left _ (Finset.mem_sym2_iff.1 (A.edges_sub h) a ha)
    · exact fun a ha => Finset.mem_union_right _ (Finset.mem_sym2_iff.1 (B.edges_sub h) a ha)
  inp := A.inp.trans (inclL A.C B.C)
  out := ⟨glueOut A B σ, glueOut_injective A B σ hov⟩

/-- **Idle wires**: `n` qubits `w i` with no edges, each the input and the output of its wire. -/
def OPat.idle (w : Fin n ↪ Q) : OPat Q n where
  C := Finset.univ.map w
  E := ∅
  edges_sub := Finset.empty_subset _
  inp := ⟨fun i => ⟨w i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩,
    fun _ _ h => w.injective (congrArg Subtype.val h)⟩
  out := ⟨fun i => ⟨w i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩,
    fun _ _ h => w.injective (congrArg Subtype.val h)⟩

end Glue

/-! ## Placing patterns, and pieces from the lattice -/

section Place

variable {Q : Type u} [DecidableEq Q] {Q' : Type v} [DecidableEq Q']

/-- The qubits of `C` inside their image under a map injective on `C`. -/
def imageEmb (C : Finset Q) (f : Q → Q') (hf : Set.InjOn f C) : C ↪ (C.image f : Finset Q') :=
  ⟨fun a => ⟨f a, Finset.mem_image_of_mem f a.2⟩,
    fun a b h => Subtype.ext (hf a.2 b.2 (congrArg Subtype.val h))⟩

/-- **A pattern placed along `f`** (injective on its qubits): the images of its qubits and edges, the
same logical qubits. -/
def OPat.map {n : ℕ} (P : OPat Q n) (f : Q → Q') (hf : Set.InjOn f P.C) : OPat Q' n where
  C := P.C.image f
  E := P.E.image (Sym2.map f)
  edges_sub e he := by
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    rw [Finset.mem_sym2_iff]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.1 ha
    exact Finset.mem_image_of_mem f (Finset.mem_sym2_iff.1 (P.edges_sub he') b hb)
  inp := P.inp.trans (imageEmb P.C f hf)
  out := P.out.trans (imageEmb P.C f hf)

end Place

/-- **The lattice edges of `C ⊆ ℤ^d`**: the pairs `{a, b}` of sites of `C` with `b − a ∈ γ_d` (RBB03
Eq. (5)), the edges of item CLUSTER's induced graph `clusterGraph C`. -/
def latEdges {d : ℕ} (C : Finset (Site d)) : Finset (Sym2 (Site d)) :=
  ((C ×ˢ C).filter fun p => p.2 - p.1 ∈ gamma d).image fun p => s(p.1, p.2)

lemma latEdges_sub {d : ℕ} (C : Finset (Site d)) : latEdges C ⊆ C.sym2 := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
  rw [Finset.mem_sym2_iff]
  intro a ha
  rcases Sym2.mem_iff.1 ha with rfl | rfl
  · exact h1
  · exact h2

/-- **A gate cluster on the lattice as a pattern** (items GADGETTHM, CLUSTER): the sites of `C`, the
lattice edges of `C`, the same inputs and outputs. -/
def OPat.ofCluster {d n : ℕ} (C : Finset (Site d)) (g : GateCluster C n) : OPat (Site d) n where
  C := C
  E := latEdges C
  edges_sub := latEdges_sub C
  inp := g.inp
  out := g.out

/-! ## Panels and the glued graph -/

/-- **A drawn panel placed in the glued graph**: its sites in `ℤ^d` (the drawing) and the qubit of the
glued graph that each site is. -/
structure Panel (Q : Type u) (d : ℕ) where
  /-- The drawn sites. -/
  sites : Finset (Site d)
  /-- The qubit of each site. -/
  place : Site d → Q

section Glued

variable {Q : Type u} [DecidableEq Q] {d : ℕ}

/-- The qubits of a panel. -/
def Panel.verts (P : Panel Q d) : Finset Q :=
  P.sites.image P.place

/-- The edges of a panel: the images of its lattice edges. -/
def Panel.edges (P : Panel Q d) : Finset (Sym2 Q) :=
  (latEdges P.sites).image (Sym2.map P.place)

/-- **The qubits of the glued graph** of the panels `P i`, `i ∈ I`. -/
def gluedVerts {ι : Type v} (I : Finset ι) (P : ι → Panel Q d) : Finset Q :=
  I.biUnion fun i => (P i).verts

/-- **The edges of the glued graph**: the union of the panels' edges. -/
def gluedEdges {ι : Type v} (I : Finset ι) (P : ι → Panel Q d) : Finset (Sym2 Q) :=
  I.biUnion fun i => (P i).edges

/-- **The glued graph** of the panels `P i`, `i ∈ I`. -/
abbrev gluedGraph {ι : Type v} (I : Finset ι) (P : ι → Panel Q d) : SimpleGraph (gluedVerts I P) :=
  edgeGraph (gluedVerts I P) (gluedEdges I P)

lemma gluedEdges_sub {ι : Type v} (I : Finset ι) (P : ι → Panel Q d) :
    gluedEdges I P ⊆ (gluedVerts I P).sym2 := by
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 he
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
  rw [Finset.mem_sym2_iff]
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.1 ha
  exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image_of_mem _
    (Finset.mem_sym2_iff.1 (latEdges_sub _ he') b hb)⟩

end Glued

end

end QCertBench.KITAEVCHAIN
