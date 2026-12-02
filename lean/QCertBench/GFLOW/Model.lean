import QCertBench.FLOW.Model

/-!
# GFLOW: generalized flow and the determinism theorem (definitions)

Item `GFLOW` (`items/GFLOW/ITEM.md`), library block `gflow` (families MBFLOW and MBUNIV). This file
only defines; it states and proves nothing. `QCertBench.GFLOW.Statement` states the item's claims
about these definitions.

## Source

D. E. Browne, E. Kashefi, M. Mhalla, S. Perdrix, *Generalized flow and determinism in
measurement-based quantum computation*, arXiv:quant-ph/0702212**v1** (library source `BKMP07`), §2
(pp. 3–5), §3 (pp. 6–7) and §4 (pp. 8–9); and M. Mhalla, S. Perdrix, *Finding optimal flows
efficiently*, arXiv:0709.2670**v1** (library source `MP08`), Definition 3 (p. 3).
* BKMP07 p. 3: `|+_{θ,φ}⟩ = cos(θ/2)|0⟩ + e^{iφ} sin(θ/2)|1⟩`, `|−_{θ,φ}⟩ = sin(θ/2)|0⟩ −
  e^{iφ} cos(θ/2)|1⟩`; `|±_{(Y,Z),α}⟩ := |±_{α,π/2}⟩`; "`|+_{θ,φ}⟩⟨+_{θ,φ}|_i` corresponds to the
  outcome `0`".
* BKMP07 p. 6: "`Odd(K) = {u, |N_G(u) ∩ K| = 1 mod 2}`".
* BKMP07 pp. 6–7, Definition 3: "`(G, I, O, λ)` has generalized flow if there exists a map
  `g : O^c → 𝒫^{I^c}` … and a partial order `<` over `V` such that for all `i ∈ O^c`, (G1) if
  `j ∈ g(i)` and `i ≠ j` then `i < j`, (G2) if `j ≤ i` and `i ≠ j` then `j ∉ Odd(g(i))`, (G3) if
  `λ(i) = (X, Y)` then `i ∉ g(i)` and `i ∈ Odd(g(i))`, (G4) if `λ(i) = (X, Z)` then `i ∈ g(i)` and
  `i ∈ Odd(g(i))`, (G5) if `λ(i) = (Y, Z)` then `i ∈ g(i)` and `i ∉ Odd(g(i))`."
* MP08 p. 3, Definition 3, condition 2: "if `j ∈ Odd(g(i))` then `j = i` or `i ≺ j`".
* BKMP07 p. 8, Theorem 2: "the pattern `𝔓_{g,G} := ∏^>_{i∈O^c} (X^{s_i}_{g(i)∖{i}}
  Z^{s_i}_{Odd(g(i))} M_i^{λ(i),α_i}) E_G N_{I^c}`, where the product follows the dependency order
  `>`, is runnable, uniformly, strongly and stepwise deterministic, and realizes the unitary
  embedding `U_G := (∏_{i∈O^c} ⟨+_{λ(i),α_i}|_i) E_G N_{I^c}`."

Formulas checked against rendered PDF pages on 2026-11-11 (BKMP07 pp. 3–9 and 11; MP08 p. 3).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Open graphs and planes** are item OPENGRAPH's `OpenGraph V` and `PlaneAssignment V` on a finite
  vertex type `V`; `Odd(K)` is OPENGRAPH's `oddNbhd`.
* **A gflow** (`IsGFlow og lam g gt`): `g : V → Finset V`, used only on `O^c`, with `g(i) ⊆ I^c` as
  a condition; the relation `gt j i` for "`j` is in the future of `i`" (BKMP07's `i < j`, MP08's
  `i ≺ j`, item FLOW's `j > i`), a strict partial order (Mathlib's `IsStrictOrder`). (G1) and
  (G3)–(G5) are BKMP07's; the printed (G2) is replaced by MP08's strict-future condition (G2′):
  `j ∈ Odd(g(i))`, `j ≠ i` ⇒ `j` is in the future of `i` (issue FLOW-2).
* **The product along `>`** is item FLOW's `IsMeasOrder og gt ord`: a list of the non-outputs, each
  once, earliest first, a linear extension of the order on `O^c`.
* **The pattern** (`gflowPattern og lam g ord α`): item OPENGRAPH's `og.toPattern rest`, the commands
  `N_{I^c}`, then `E_G`, then `rest`, in run order (first command first). For each `i` in the order
  `ord`, `rest` has BKMP07's factor `X^{s_i}_{g(i)∖{i}} Z^{s_i}_{Odd(g(i))} M_i^{λ(i),α_i}` read right
  to left (`gflowCmds`): the measurement `M_i` in the plane `λ(i)` at the angle `α_i` with no
  signals, then `Z_k^{s_i}` for each `k ∈ Odd(g(i))`, then `X_k^{s_i}` for each `k ∈ g(i) ∖ {i}`
  (each list in the order of `Finset.toList`), all with the signal `s_i` (PATTERN's `Signal.out i`).
* **The branch map** `U_G` (`gflowMap og lam α`): item VREG's partial bra `braR` of the product
  state `⊗_{i∈O^c} |+_{λ(i),α_i}⟩` (OPENGRAPH's `ketPlane (lam i) (α i) 0`) applied to item
  OPENGRAPH's `E_G N_{I^c} ψ` (`entPrep`), with the qubits split into `O` and `O^c` by VREG's
  `splitEquiv O`, as item FLOW's `flowMap`. `gflowMat` is its matrix in the computational bases.
* **The case of the target** (`AllYZ og lam`): every non-output is measured in the `(Y, Z)` plane.
-/

namespace QCertBench.GFLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM QCertBench.FLOW

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **BKMP07 Definition 3, with MP08's (G2′)**: `(g, >)` is a generalized flow of the open graph
`(G, I, O, λ)`. `gt` is a strict partial order on `V` (`gt j i`: `j` is in the future of `i`), and for
every `i ∈ O^c`: `g(i) ⊆ I^c`; (G1) every `j ∈ g(i)` other than `i` is in the future of `i`; (G2′) every
`j ∈ Odd(g(i))` other than `i` is in the future of `i`; (G3) `λ(i) = (X, Y)` ⇒ `i ∉ g(i)`,
`i ∈ Odd(g(i))`; (G4) `λ(i) = (X, Z)` ⇒ `i ∈ g(i)`, `i ∈ Odd(g(i))`; (G5) `λ(i) = (Y, Z)` ⇒
`i ∈ g(i)`, `i ∉ Odd(g(i))`. -/
def IsGFlow (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (g : V → Finset V) (gt : V → V → Prop) : Prop :=
  IsStrictOrder V gt ∧
    ∀ i, i ∉ og.O →
      (∀ j ∈ g i, j ∉ og.I) ∧
      (∀ j ∈ g i, j ≠ i → gt j i) ∧
      (∀ j ∈ oddNbhd og.G (g i), j ≠ i → gt j i) ∧
      (lam i = .XY → i ∉ g i ∧ i ∈ oddNbhd og.G (g i)) ∧
      (lam i = .XZ → i ∈ g i ∧ i ∈ oddNbhd og.G (g i)) ∧
      (lam i = .YZ → i ∈ g i ∧ i ∉ oddNbhd og.G (g i))

/-- **The case BKMP07's proof of Theorem 2 covers** (p. 9: "all the measurements are assumed to be in
`(Y, Z)` plane"): every non-output is measured in the `(Y, Z)` plane. -/
def AllYZ (og : OpenGraph V) (lam : PlaneAssignment V) : Prop :=
  ∀ i, i ∉ og.O → lam i = .YZ

/-- **The factor of qubit `i`** of BKMP07's pattern, `X^{s_i}_{g(i)∖{i}} Z^{s_i}_{Odd(g(i))}
M_i^{λ(i),α_i}`, in run order: the measurement `M_i^{λ(i),α_i}` with no signals, then `Z_k^{s_i}` for
`k ∈ Odd(g(i))`, then `X_k^{s_i}` for `k ∈ g(i) ∖ {i}`. -/
def gflowCmds (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (g : V → Finset V) (α : V → ℝ) (i : V) : List (Cmd V) :=
  Cmd.M i (lam i) (α i) Signal.zero Signal.zero ::
    (((oddNbhd og.G (g i)).toList.map fun k => Cmd.Z k (Signal.out i)) ++
      (((g i).erase i).toList.map fun k => Cmd.X k (Signal.out i)))

/-- **BKMP07's pattern** `𝔓_{g,G} = ∏^>_{i∈O^c} (X^{s_i}_{g(i)∖{i}} Z^{s_i}_{Odd(g(i))}
M_i^{λ(i),α_i}) E_G N_{I^c}`, with the product along the order `ord`: item OPENGRAPH's
`og.toPattern`, the commands `N_{I^c}`, `E_G`, then the factors of the qubits of `ord` in turn. -/
def gflowPattern (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (g : V → Finset V) (ord : List V) (α : V → ℝ) : Pattern V :=
  og.toPattern (ord.flatMap (gflowCmds og lam g α))

/-- **`U_G = (∏_{i∈O^c} ⟨+_{λ(i),α_i}|_i) E_G N_{I^c}`** (BKMP07 Theorem 2): the partial bra of
`⊗_{i∈O^c} |+_{λ(i),α_i}⟩` on the non-outputs of `E_G N_{I^c} ψ`, a vector of the output register. -/
def gflowMap (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V) (α : V → ℝ)
    (ψ : VState {a // a ∈ og.I}) : VState {a // a ∈ og.O} :=
  braR (prodState fun a : {a // a ∉ og.O} => ketPlane (lam a) (α a) 0)
    (relabel (splitEquiv og.O).symm (entPrep og ψ))

/-- The matrix of `U_G` in the computational bases: entry `(y, x)` is `⟨y| U_G |x⟩`. -/
def gflowMat (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V) (α : V → ℝ) :
    Matrix (VQubits {a // a ∈ og.O}) (VQubits {a // a ∈ og.I}) ℂ :=
  Matrix.of fun y x => gflowMap og lam α (vket x) y

end

end QCertBench.GFLOW
