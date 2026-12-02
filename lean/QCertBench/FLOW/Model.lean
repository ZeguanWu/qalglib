import QCertBench.PATTERNSEM.Model

/-!
# FLOW: flow and the flow theorem (definitions)

Item `FLOW` (`items/FLOW/ITEM.md`), library block `flow` (families MBFLOW and MBUNIV). This file only
defines; it states and proves nothing. `QCertBench.FLOW.Statement` states the item's claims about
these definitions. Item GFLOW builds on this file, so every definition below is part of the frozen
statement.

## Source

V. Danos, E. Kashefi, *Determinism in the one-way model*, arXiv:quant-ph/0506062**v2** (library
source `DK06`), §§II–III, pp. 1–3, and p. 5:
* p. 1: "`N_i^α` prepares qubit `i` in state `|+_α⟩_i`, where `|±_α⟩` stand for
  `(1/√2)(|0⟩ ± e^{iα}|1⟩)`"; "the convention that `|+_α⟩⟨+_α|_i` corresponds to the outcome `0`".
* p. 2, Definition 2: "An open graph state `(G, I, O)` has flow if there exists a map
  `f : O^c → I^c` (from measured qubits to prepared qubits) and a partial order `>` over `V` such
  that for all `i ∈ O^c`: (F0) `(i, f(i)) ∈ G`; (F1) `f(i) > i`; (F2) for all neighbours of `f(i)`
  except `i` (`k ∈ G(f(i)) ∖ {i}`), we also have `k > i`."
* pp. 2–3, Theorem 1: "Suppose the open graph state `(G, I, O)` has flow `(f, >)`, then the pattern
  `𝔓_{f,G,>,α⃗} := ∏^>_{i∈O^c} (X^{s_i}_{f(i)} ∏_{k∈G(f(i))∖{i}} Z_k^{s_i} M_i^{α_i}) E_G N^0_{I^c}`
  where the product follows the dependency order `>`, is runnable, uniformly and strongly
  deterministic, and realizes the unitary embedding
  `U_{G,I,O,α⃗} := (∏_{i∈O^c} ⟨+_{α_i}|_i) E_G N^0_{I^c}`."
* p. 5: "Indeed, by (F2), a flow `(f, >)` is one-to-one."

Formulas checked against rendered PDF pages on 2026-11-11 (pp. 1–3 and 5).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Open graphs** are item OPENGRAPH's `OpenGraph V` on a finite vertex type `V`; `G(i)` is the
  neighbourhood `og.G.Adj i`.
* **A flow** (`IsFlow og f gt`): `f : V → V`, used only on `O^c` (DK06's `f : O^c → I^c`), and the
  relation `gt x i` for DK06's `x > i` ("`x` is measured or corrected after `i`"). DK06's "partial
  order" is a strict one (`f(i) > i` with `f(i) ≠ i`): Mathlib's `IsStrictOrder`, irreflexive and
  transitive.
* **The product along `>`** (`IsMeasOrder og gt ord`): a list of the non-outputs, each once, earliest
  first, with no element after one that is `>` it: a linear extension of `>` on `O^c`. The factor of
  `i` comes before the factors of the qubits after `i`.
* **The pattern** (`flowPattern og f ord α`): item OPENGRAPH's `og.toPattern rest`, the commands
  `N_{I^c}`, then `E_G`, then `rest`, in run order (first command first; PATTERN's convention). For
  each `i` in the order `ord`, `rest` has DK06's factor `X^{s_i}_{f(i)} ∏_{k} Z_k^{s_i} M_i^{α_i}`
  read right to left (`qubitCmds`): the measurement `M_i^{α_i}` of PATTERN's `(X, Y)` plane with no
  signals, then `Z_k^{s_i}` for each `k ∈ G(f(i)) ∖ {i}` (in the order of `Finset.toList`; they act on
  different qubits), then `X^{s_i}_{f(i)}`, all with the signal `s_i` (PATTERN's `Signal.out i`).
* **The branch map** `U_{G,I,O,α⃗}` (`flowMap og α`): item VREG's partial bra `braR` of the product
  state `⊗_{i∈O^c} |+_{α_i}⟩` (PATTERN's `ketPM (α i) 0`, DK06's `|+_{α_i}⟩`) applied to item
  OPENGRAPH's `E_G N_{I^c} ψ` (`entPrep`), with the qubits split into `O` and `O^c` by VREG's
  `splitEquiv O`. It maps the input register `𝔥_I` to the output register `𝔥_O`.
  `flowMat og α` is its matrix in the computational bases, for the realized map and the isometry.
-/

namespace QCertBench.FLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **DK06 Definition 2**: `(f, >)` is a flow of the open graph `(G, I, O)`. `>` is a strict partial
order on `V` (`gt x i` reads `x > i`), and for every `i ∈ O^c`: `f(i) ∈ I^c`, (F0) `i ∼ f(i)`,
(F1) `f(i) > i`, (F2) `k > i` for every neighbour `k ≠ i` of `f(i)`. -/
def IsFlow (og : OpenGraph V) (f : V → V) (gt : V → V → Prop) : Prop :=
  IsStrictOrder V gt ∧
    ∀ i, i ∉ og.O →
      f i ∉ og.I ∧ og.G.Adj i (f i) ∧ gt (f i) i ∧ ∀ k, og.G.Adj (f i) k → k ≠ i → gt k i

/-- **The product along `>`**: `ord` lists the non-outputs, each once, earliest first, and no
element comes after one that is `>` it (a linear extension of `>` on `O^c`). -/
def IsMeasOrder (og : OpenGraph V) (gt : V → V → Prop) (ord : List V) : Prop :=
  ord.Nodup ∧ (∀ i, i ∈ ord ↔ i ∉ og.O) ∧ ord.Pairwise fun a b => ¬ gt a b

/-- **The factor of qubit `i`** of DK06's pattern, `X^{s_i}_{f(i)} ∏_{k∈G(f(i))∖{i}} Z_k^{s_i}
M_i^{α_i}`, in run order: the measurement `M_i^{α_i}` in the `(X, Y)` plane with no signals, then
`Z_k^{s_i}` for `k ∈ G(f(i)) ∖ {i}`, then `X^{s_i}_{f(i)}`. -/
def qubitCmds (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V) (α : V → ℝ) (i : V) :
    List (Cmd V) :=
  Cmd.M i .XY (α i) Signal.zero Signal.zero ::
    ((((og.G.neighborFinset (f i)).erase i).toList.map fun k => Cmd.Z k (Signal.out i)) ++
      [Cmd.X (f i) (Signal.out i)])

/-- **DK06's pattern** `𝔓_{f,G,>,α⃗} = ∏^>_{i∈O^c} (X^{s_i}_{f(i)} ∏_{k∈G(f(i))∖{i}} Z_k^{s_i}
M_i^{α_i}) E_G N^0_{I^c}`, with the product along the order `ord`: item OPENGRAPH's
`og.toPattern`, the commands `N_{I^c}`, `E_G`, then the factors of the qubits of `ord` in turn. -/
def flowPattern (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V) (ord : List V)
    (α : V → ℝ) : Pattern V :=
  og.toPattern (ord.flatMap (qubitCmds og f α))

/-- **`U_{G,I,O,α⃗} = (∏_{i∈O^c} ⟨+_{α_i}|_i) E_G N^0_{I^c}`** (DK06 Theorem 1): the partial bra of
`⊗_{i∈O^c} |+_{α_i}⟩` on the non-outputs of `E_G N_{I^c} ψ`, a vector of the output register. -/
def flowMap (og : OpenGraph V) [DecidableRel og.G.Adj] (α : V → ℝ)
    (ψ : VState {a // a ∈ og.I}) : VState {a // a ∈ og.O} :=
  braR (prodState fun a : {a // a ∉ og.O} => ketPM (α a) 0)
    (relabel (splitEquiv og.O).symm (entPrep og ψ))

/-- The matrix of `U_{G,I,O,α⃗}` in the computational bases: entry `(y, x)` is `⟨y| U |x⟩`. -/
def flowMat (og : OpenGraph V) [DecidableRel og.G.Adj] (α : V → ℝ) :
    Matrix (VQubits {a // a ∈ og.O}) (VQubits {a // a ∈ og.I}) ℂ :=
  Matrix.of fun y x => flowMap og α (vket x) y

end

end QCertBench.FLOW
