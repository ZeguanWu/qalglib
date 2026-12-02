import QCertBench.KITAEVGEN.Model

/-!
# KITAEVGEN: statement

Item `KITAEVGEN` (`items/KITAEVGEN/ITEM.md`), library block `kitaevmbqc`, third part (every `N ≥ 2` and
`M ≥ 1`). The definitions are in `QCertBench.KITAEVGEN.Model`, whose header records the model, and in
items KITAEVMBQC (`trotterStep`, `phiM`, `gMu`, `slcsCount`, `ccsCount`, `localRank`) and KITAEVCHAIN
(`OPat`, `gluedVerts`, `gluedEdges`). This file states; it proves nothing.
`QCertBench.KITAEVGEN.Main` proves `statement : Statement`.

Source: LQRSS22 = arXiv:2110.14642v2, main text §III, Eqs. (1)–(4), Fig. 2(a) (p. 3), Table I (p. 5);
Supplemental Material §III.A, Eqs. (S30)–(S53), Figs. S3–S4 (SM pp. 6–9, PDF pp. 13–16), §V.A (SM p. 14,
PDF p. 21).

## What is stated (reading choices in `ITEM.md`)

* `Chain`: for every `N ≥ 2`, `M ≥ 1`, `w > 0`, `μ ≥ 0`, `t` and every outcome string, the pattern of
  Figs. S4(a), (N−3)×S4(b), S4(c) (Fig. S3(a) for `N = 2`), repeated `M` times and glued at the shared
  qubits (the glued graph, MBS-15), measured at the angles of Eq. (4)/(S38)/(S46) with the sums
  (S47)–(S53), realizes `U_Σ [∏_j R_xx^{(j,j+1)}(−2φ_M) ∏_k R_z^{(k)}(−2g_μ φ_M)]^M`, the `M`-step Trotter product
  Eq. (2), with the output byproduct `U_Σ` computed from the outcomes, up to a factor independent of
  the input (item KITAEVCHAIN's `Realizes`, which holds the global phase); and every nonzero input
  gives a nonzero output (issue MBS-9).
* `Adaptive`: the direction of every qubit depends only on the outcomes of qubits measured in earlier
  rounds (Eq. (4): `S_θ` "accumulates all measurement outcomes").
* `Counts` (Table I; SM §V.A; MBS-8 (e)): `(18N − 10)M + N` qubits and `(18N − 10)M` measured; `(17N − 10)M`
  measurements on the square-lattice cluster (the step inputs not counted) and `(7N − 1)M` on the
  compactified cluster (the boxes with symbols), with item KITAEVMBQC's `slcsCount` and `ccsCount`.

Not stated (`ITEM.md`): the Trotter error (MBS-4); the circuit gate counts, runtime and `O(N²)` saving
(MBS-5); the numerics (MBS-6); the realization on an actual compactified cluster (as in KITAEVMBQC).
-/

namespace QCertBench.KITAEVGEN

open Matrix QCertBench.CIRCUIT QCertBench.GADGETTHM QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN

noncomputable section

/-- **The Kitaev chain's measurement pattern for every `N` and `M`** (main text p. 3, Fig. 2(a): "can be
concatenated, see Supplemental Material"; SM §III.A, Eqs. (S46)–(S53), Fig. S4, "repeated `M` times"): for
`N ≥ 2`, `M ≥ 1`, `w > 0`, `μ ≥ 0`, every `t` and every outcome string `s`, the `M`-step pattern on the glued
graph (`kPat`, directions `chainDir`) realizes `U_Σ U_g^M`, with `U_g` the Trotter step (S30) (item
KITAEVMBQC's `trotterStep`) and `U_Σ` the byproduct after the `M` steps (`kExpsN s M`), up to a factor
independent of the input; and every nonzero input gives a nonzero output (issue MBS-9). -/
def Chain : Prop :=
  ∀ (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) (w μ t : ℝ), 0 < w → 0 ≤ μ → ∀ s : KQ → Fin 2,
    (kPat N M hN hM).Realizes (chainDir N (phiM w t M) (gMu w μ) s) s
        (uSigmaN N (kExpsN N s M) * trotterStep N w μ t M ^ M) ∧
      ∀ ψ : State N, ψ ≠ 0 → (kPat N M hN hM).output (chainDir N (phiM w t M) (gMu w μ) s) s ψ ≠ 0

/-- **The pattern is adaptive** (Eq. (4)): the direction of every qubit of the `M`-step pattern depends
only on the outcomes of qubits of the pattern measured in earlier rounds (`chainRank`). -/
def Adaptive : Prop :=
  ∀ (N M : ℕ) (φ g : ℝ) (s s' : KQ → Fin 2) (a : KQ), a ∈ kVerts N M →
    (∀ b ∈ kVerts N M, chainRank N b < chainRank N a → s b = s' b) →
      chainDir N φ g s a = chainDir N φ g s' a

/-- **The measurement counts** (Table I; SM §V.A: "The total measurement count is then
`20 + 17(N − 3) + 21 = 17N − 10`. `M`-times repetition produces `(17N − 10)M`", and the compactified count
"`10 + 8(N − 3) + 11 − (N − 2) = 7N − 1`. `M`-times repetition produces `(7N − 1)M`"), computed from the
`M`-step pattern of `Chain`: `(18N − 10)M + N` qubits and `(18N − 10)M` measured; `(17N − 10)M` on the
square-lattice cluster (the measured qubits less the `NM` step inputs, MBS-8 (e)) and `(7N − 1)M` on the
compactified cluster (the measurements off `x̂`). -/
def Counts : Prop :=
  ∀ (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M),
    (kVerts N M).card = (18 * N - 10) * M + N ∧
    ((kGateN N M hN hM).CI ∪ (kGateN N M hN hM).CM).card = (18 * N - 10) * M ∧
    slcsCount (kGateN N M hN hM) (fun a => (a : KQ) ∈ chainInputs N M) = (17 * N - 10) * M ∧
    ccsCount (kGateN N M hN hM) (fun a => chainAdaptive N a) = (7 * N - 1) * M

/-- The statement of item `KITAEVGEN` (block `kitaevmbqc`, every `N ≥ 2` and `M ≥ 1`). -/
def Statement : Prop :=
  Chain ∧ Adaptive ∧ Counts

end

end QCertBench.KITAEVGEN
