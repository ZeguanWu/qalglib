import QCertBench.SPANALG.Defs

/-!
# LEARNGRAPH: certificates, learning graphs, flows and their complexities (definitions)

Item `LEARNGRAPH` (`items/LEARNGRAPH/ITEM.md`), library block `learngraph`, the target of family
`LEARNGRAPH`. This file only defines; it states and proves nothing. `QCertBench.LEARNGRAPH.Statement`
states the item's claims about these definitions.

## Source

A. Belovs, *Span programs for functions with constant-sized 1-certificates*, arXiv:1105.4024v1
(library source `Bel12`), checked against rendered PDF pages on 2026-11-09:

* §2.1, p. 2: `f : [m]ⁿ → [2]`, `[m] = {0, 1, …, m − 1}`, the input variables are `[n]`. "An
  assignment is a function `σ : [n] ⊃ S → [m]`." "We say input `x` agrees with assignment `σ` if
  `σ(i) = x_i` for all `i ∈ S`." "Assignment `σ` is called a `b`-certificate for `f` if any input
  consistent with `σ` is mapped to `b` by `f`."
* §2.2, p. 3: `wsize_b(P, D) = max_{x ∈ D : f(x) = b} wsize(P, x)` and
  `wsize(P, D) = √(wsize₀(P, D) wsize₁(P, D))`, "This is not a standard definition, but it appears as
  equation (2.8) in [10]" (`Rei09` (2.8), p. 8).
* §3.1, p. 4: a learning graph "is a directed acyclic connected graph with vertices being subsets of
  the set of input variables". "For any `j ∈ [n] \ S`, vertex `S` can be connected to `S ∪ {j}` by an
  arc." "Each arc `e` is assigned a positive real number `w_e` – its weight." "For any
  `x ∈ f⁻¹(1)`, there exists a 1-certificate for `x` contained in a vertex of the learning graph. We
  call such vertices accepting." "Let `E` be the set of arcs. The negative complexity of the learning
  graph is defined as `∑_{e∈E} w_e`." A flow `p_e` for `x ∈ f⁻¹(1)`: "vertex `∅` is the only source of
  the flow, and it has intensity 1. In other words, the sum of `p_e` over all `e`'s leaving `∅` is 1";
  "vertex `S` is a sink iff it is accepting. That is, if `S ≠ ∅` and `S` does not contain a
  1-certificate for `x` then, for vertex `S`, the sum of `p_e` over all in-coming arcs equals the sum
  of `p_e` over all out-going arcs." "The complexity of the flow is defined as `∑_{e∈E} p_e²/w_e`. The
  complexity for input `x` is the minimum complexity over all possible flows satisfying these
  conditions. The positive complexity of the learning graph is the maximum complexity over all `x`'s
  such that `f(x) = 1`." "For any correct learning graph, one can define its complexity as the
  geometrical mean of its positive and negative complexities."
* §3.3, p. 6 (non-Boolean case): "Fix a representation of elements of `[m]` using `k = ⌈log m⌉` bits.
  For `j ∈ [n]`, construct a set `B_j` of `k` Boolean variables representing `x_j`. Consider Boolean
  function `f' : [2]^{∪_j B_j} → [2]` obtained from `f` by encoding the inputs variables."

## Model (each point is a reading choice listed in `ITEM.md`)

* **Inputs and partial functions.** An input is `x : Fin n → α` (`α = Fin m`, or `Fin 2` in the
  Boolean case). A (partial) function is a pair `D`, `f` with `D` a finite set of inputs and `f`
  read only on `D`; the source's total `f : [m]ⁿ → {0, 1}` is `D = univ` (R2).
* **Assignments.** The assignment with domain `S` and values `σ` on `S` is the pair `(S, σ)` with
  `σ : Fin n → α`; the values of `σ` outside `S` are ignored. A 1-certificate for `x` is an assignment
  that agrees with `x` and is a 1-certificate; a certificate is relative to `D` (R2).
* **Learning graphs.** The arcs are a finite set of pairs `e = (S, j)` with `j ∉ S`: the arc from `S`
  to `S ∪ {j}` that loads `j`. Weights are positive reals. The vertices are `∅` and the ends of the
  arcs. Acyclicity is automatic (every arc adds an element); connectivity is not required, since no
  claim uses it (R4).
* **Flows.** A flow is any real function on arcs (`p_e ≥ 0` is Remark 2's optional assumption). The
  sink condition is read by its "That is" sentence: flow conservation at every non-accepting `S ≠ ∅`
  (R5).
* **Complexities.** `posComplexityAt` is the `sInf` of the flow complexities, `posComplexity` the
  `iSup` over the 1-inputs in `D` (`0` if there are none), `complexity` the geometric mean. The
  minimum over flows exists only if a flow exists; the claims assume a flow for every 1-input, so the
  complexity is defined (R3).
* **Span programs** are `SPANALG`'s (`Rei09` Definition 2.1) with `Rei09`'s witness size with uniform
  costs `s = 1⃗` (Definition 2.3), in which free input vectors cost nothing (R6). `wsizeB` and
  `wsizeGM` are Bel12's `wsize_b(P, D)` and `wsize(P, D)`.
* **Encoding.** Variable `j` of an `m`-ary input becomes the `k` Boolean variables
  `finProdFinEquiv (j, i)`, `i < k`, of `Fin (n * k)`; `encodeInput enc x` writes bit `i` of
  `enc (x j)` there (R7).
-/

namespace QCertBench.LEARNGRAPH

open Finset QCertBench.SPANALG

noncomputable section

/-! ## Assignments and certificates (`Bel12` §2.1) -/

section Certificates

variable {n : ℕ} {α : Type*}

/-- **`Bel12` §2.1**: input `x` agrees with the assignment with domain `S` and values `σ` on `S`:
`σ(i) = x_i` for all `i ∈ S`. -/
def Agrees (S : Finset (Fin n)) (σ x : Fin n → α) : Prop :=
  ∀ i ∈ S, σ i = x i

/-- **`Bel12` §2.1**: the assignment with domain `S` and values `σ` is a `b`-certificate for `f` on
`D`: every input in `D` that agrees with it is mapped to `b`. -/
def IsCertificate (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α)) (b : Fin 2)
    (S : Finset (Fin n)) (σ : Fin n → α) : Prop :=
  ∀ y ∈ D, Agrees S σ y → f y = b

/-- **`Bel12` §3.1**: vertex `S` is accepting for `x`: "a 1-certificate for `x`" (an assignment that
agrees with `x` and is a 1-certificate) is "contained in" `S` (its domain is a subset of `S`). -/
def Accepting (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α)) (S : Finset (Fin n))
    (x : Fin n → α) : Prop :=
  ∃ T ⊆ S, ∃ σ : Fin n → α, Agrees T σ x ∧ IsCertificate f D 1 T σ

end Certificates

/-! ## Learning graphs (`Bel12` §3.1) -/

/-- **`Bel12` §3.1**: a learning graph on the input variables `Fin n`. Arc `e = (S, j)`, with
`j ∉ S`, goes from vertex `S` to vertex `S ∪ {j}` and loads `j`; it has the positive weight
`weight e`. -/
structure LearningGraph (n : ℕ) where
  /-- The arcs `(S, j)`, from `S` to `S ∪ {j}`. -/
  arcs : Finset (Finset (Fin n) × Fin n)
  /-- The weight `w_e` of each arc. -/
  weight : Finset (Fin n) × Fin n → ℝ
  /-- An arc loads a new element: `j ∈ [n] \ S`. -/
  loads_new : ∀ e ∈ arcs, e.2 ∉ e.1
  /-- "Each arc `e` is assigned a positive real number `w_e`." -/
  weight_pos : ∀ e ∈ arcs, 0 < weight e

namespace LearningGraph

variable {n : ℕ} {α : Type*} (G : LearningGraph n)

/-- The head `S ∪ {j}` of the arc `e = (S, j)`. -/
def head (e : Finset (Fin n) × Fin n) : Finset (Fin n) :=
  insert e.2 e.1

/-- The vertices of the learning graph: `∅` and the ends of its arcs. -/
def vertices : Finset (Finset (Fin n)) :=
  insert ∅ (G.arcs.image Prod.fst ∪ G.arcs.image head)

/-- **`Bel12` §3.1**: the learning graph computes `f` correctly on `D`: "For any `x ∈ f⁻¹(1)`, there
exists a 1-certificate for `x` contained in a vertex of the learning graph." -/
def IsCorrect (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α)) : Prop :=
  ∀ x ∈ D, f x = 1 → ∃ S ∈ G.vertices, Accepting f D S x

/-- **`Bel12` §3.1**: the negative complexity `∑_{e∈E} w_e`. -/
def negComplexity : ℝ :=
  ∑ e ∈ G.arcs, G.weight e

/-- The flow into vertex `S`: the sum of `p_e` over the arcs ending at `S`. -/
def inflow (p : Finset (Fin n) × Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ e ∈ G.arcs with head e = S, p e

/-- The flow out of vertex `S`: the sum of `p_e` over the arcs leaving `S`. -/
def outflow (p : Finset (Fin n) × Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ e ∈ G.arcs with e.1 = S, p e

/-- **`Bel12` §3.1**: `p` is a flow for the input `x`: the flow out of `∅` is 1, and at every vertex
`S ≠ ∅` that does not contain a 1-certificate for `x` the in-flow equals the out-flow. -/
def IsFlow (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α)) (x : Fin n → α)
    (p : Finset (Fin n) × Fin n → ℝ) : Prop :=
  G.outflow p ∅ = 1 ∧ ∀ S : Finset (Fin n), S ≠ ∅ → ¬ Accepting f D S x → G.inflow p S = G.outflow p S

/-- **`Bel12` §3.1**: the complexity of the flow, `∑_{e∈E} p_e²/w_e`. -/
def flowCost (p : Finset (Fin n) × Fin n → ℝ) : ℝ :=
  ∑ e ∈ G.arcs, p e ^ 2 / G.weight e

/-- **`Bel12` §3.1**: "The complexity for input `x` is the minimum complexity over all possible flows
satisfying these conditions", as an `sInf`. -/
def posComplexityAt (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α)) (x : Fin n → α) : ℝ :=
  sInf {c | ∃ p, G.IsFlow f D x p ∧ c = G.flowCost p}

/-- Every 1-input in `D` has a flow, so that the minimum defining its complexity is over a nonempty
set (`ITEM.md`, R3). -/
def HasFlows (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α)) : Prop :=
  ∀ x ∈ D, f x = 1 → ∃ p, G.IsFlow f D x p

/-- **`Bel12` §3.1**: "The positive complexity of the learning graph is the maximum complexity over
all `x`'s such that `f(x) = 1`", over the 1-inputs in `D` (`0` if there are none). -/
def posComplexity (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α)) : ℝ :=
  ⨆ x : {x // x ∈ D ∧ f x = 1}, G.posComplexityAt f D x.1

/-- **`Bel12` §3.1**: the complexity, "the geometrical mean of its positive and negative
complexities". -/
def complexity (f : (Fin n → α) → Fin 2) (D : Finset (Fin n → α)) : ℝ :=
  Real.sqrt (G.negComplexity * G.posComplexity f D)

end LearningGraph

/-! ## Real span programs and Belovs' witness size (`Bel12` §2.2) -/

section SpanPrograms

variable {n : ℕ} {ι I : Type*} [Fintype ι] [Fintype I] [DecidableEq I]

/-- A vector with real entries. -/
def IsRealVec {m : Type*} (v : m → ℂ) : Prop :=
  ∀ k, (v k).im = 0

/-- A real span program (`Bel12` §2.2: `V = ℝⁿ`): the target and the input vectors are real. -/
def IsRealProgram (P : SpanProgram n ι I) : Prop :=
  IsRealVec P.target ∧ ∀ i, IsRealVec (P.vec i)

/-- **`Bel12` §2.2**: `wsize_b(P, D) = max_{x ∈ D : f(x) = b} wsize(P, x)`, with `Rei09`'s witness
size for uniform costs (`0` if no input of `D` has `f(x) = b`). -/
def wsizeB (P : SpanProgram n ι I) (D : Finset (Fin n → Fin 2)) (f : (Fin n → Fin 2) → Fin 2)
    (b : Fin 2) : ℝ :=
  ⨆ x : {x // x ∈ D ∧ f x = b}, P.wsize 1 x.1

/-- **`Bel12` §2.2**: `wsize(P, D) = √(wsize₀(P, D) wsize₁(P, D))` (`Rei09` (2.8)). -/
def wsizeGM (P : SpanProgram n ι I) (D : Finset (Fin n → Fin 2)) (f : (Fin n → Fin 2) → Fin 2) :
    ℝ :=
  Real.sqrt (wsizeB P D f 0 * wsizeB P D f 1)

end SpanPrograms

/-! ## Encoding `m`-ary inputs in bits (`Bel12` §3.3, non-Boolean case) -/

/-- **`Bel12` §3.3**: the Boolean input that represents the `m`-ary input `x` with the `k`-bit
representation `enc`: variable `x_j` becomes the `k` variables `B_j = {finProdFinEquiv (j, i) : i < k}`,
and bit `i` of `enc (x j)` is written on `finProdFinEquiv (j, i)`. -/
def encodeInput {n m k : ℕ} (enc : Fin m → Fin k → Fin 2) (x : Fin n → Fin m) :
    Fin (n * k) → Fin 2 :=
  fun v => enc (x (finProdFinEquiv.symm v).1) (finProdFinEquiv.symm v).2

end

end QCertBench.LEARNGRAPH
