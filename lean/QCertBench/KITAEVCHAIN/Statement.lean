import QCertBench.KITAEVCHAIN.Model

/-!
# KITAEVCHAIN: statement

Item `KITAEVCHAIN` (`items/KITAEVCHAIN/ITEM.md`), library block `kitaevmbqc`, second part (scope option
(C) of 2026-11-16, `items/KITAEVCHAIN/SCOPE_2026-11-16.md`). The definitions are in
`QCertBench.KITAEVCHAIN.Framework` and `QCertBench.KITAEVCHAIN.Model`, whose headers record the model.
This file states; it proves nothing. `QCertBench.KITAEVCHAIN.Main` proves `statement : Statement`.

Sources: RBB03 = arXiv:quant-ph/0301052v2, §II D (Scheme 1, Eqs. (40)–(46); concatenation, Eqs. (52)–
(68)); LQRSS22 = arXiv:2110.14642v2, SM §III.A, Eqs. (S30)–(S36) (SM pp. 6–7, PDF pp. 13–14) and the
combination of the panels of Figs. S3–S4 (SM p. 8).

## What is stated (reading choices in `ITEM.md`)

The glued-graph pattern framework (block `kitaevmbqc`'s concatenation step, issue MBS-15):
* `Gluing`: a pattern on some of the logical qubits, glued to a pattern on all of them at its outputs,
  realizes the product of the two gates (RBB03 Eq. (68) for gates on some wires; idle wires allowed).
* `LatticePiece`: a gate simulation on a cluster `C ⊆ ℤ^d` (item CLUSTER2DUNIV's `Realizes`) is the same
  as the pattern on `C` with its lattice edges, the inputs measured along `x̂`.
* `Transport`: realizing a gate is kept when the qubits are renamed injectively and the edges,
  inputs, outputs, directions and outcomes are carried along.
* `Idle`: qubits with no edges, each the input and the output of its wire, realize the identity.
* `NonzeroOutput`: a pattern realizing a unitary gives a nonzero output for every nonzero input, on
  every branch (issue MBS-9 for patterns built with this framework).

The operator identity:
* `Decomposition`: Eq. (S33) with (S34)–(S36), and Eq. (S32) for `N = 2`, for every `N ≥ 2`.

Not stated (`ITEM.md`): the Kitaev chain's measurement pattern for general `N` (one step from the panels
of Fig. S4, `M` steps, the sums (S46)–(S53), adaptivity and the counts `(17N−10)M`, `(7N−1)M`), which is
item KITAEVGEN (queue no. 237); the Trotter error (MBS-4); the circuit gate counts and runtime (MBS-5);
the numerics (MBS-6).
-/

namespace QCertBench.KITAEVCHAIN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.KITAEVMBQC

noncomputable section

universe u v

/-- **Gluing** (RBB03 Eqs. (52)–(53), (58)–(68), for a gate on some of the logical qubits): `A` on all `n`
logical qubits realizes `U_A`, and `B` on `k` of them, the wires `σ`, realizes `U_B`, on the same branch
`s` with the same directions `r`. If `B`'s inputs are `A`'s outputs on the wires of `σ`, the two
patterns share no other qubit, and their edge sets are disjoint, then `B` glued to `A` realizes
`U_B U_A`, with `U_B` acting on the wires of `σ` (item CIRCUIT's `embed σ U_B`). -/
def Gluing : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (n k : ℕ) (A : OPat Q n) (B : OPat Q k) (σ : Fin k ↪ Fin n)
    (hov : ∀ a ∈ A.C, a ∈ B.C → ∃ i, (A.out (σ i) : Q) = a)
    (r : Q → EuclideanSpace ℝ (Fin 3)) (s : Q → Fin 2) (UA : Op n) (UB : Op k),
    (∀ i, (A.out (σ i) : Q) = B.inp i) → Disjoint A.E B.E →
    A.Realizes r s UA → B.Realizes r s UB →
    (A.glue B σ hov).Realizes r s (embed σ UB * UA)

/-- **Pieces from the lattice** (items CLUSTER, GADGETTHM, CLUSTER2DUNIV): a gate cluster `g` on
`C ⊆ ℤ^d` realizes `U` with the pattern `r` on the body and the outcomes `s` (item CLUSTER2DUNIV's
`Realizes`, inputs measured along `x̂`) exactly when the pattern of `C` with its lattice edges realizes
`U` with directions `r'` that are `x̂` on the inputs and `r` on the body, and the outcomes `s`. -/
def LatticePiece : Prop :=
  ∀ (d n : ℕ) (C : Finset (Site d)) (g : GateCluster C n) (r : C → EuclideanSpace ℝ (Fin 3))
    (s : C → Fin 2) (U : Op n) (r' : Site d → EuclideanSpace ℝ (Fin 3)) (s' : Site d → Fin 2),
    (∀ a : C, a ∈ g.CI → r' a = xDir) → (∀ a : C, a ∈ g.CM → r' a = r a) → (∀ a : C, s' a = s a) →
    (CLUSTER2DUNIV.Realizes C g r s U ↔ (OPat.ofCluster C g).Realizes r' s' U)

/-- **Transport**: if `f` is injective on the qubits of `P`, the qubits of `P'` are their images, two
qubits of `P` are joined in `P` exactly when their images are joined in `P'`, the inputs and outputs of
`P'` are the images of those of `P`, and the directions and outcomes agree along `f`, then `P'` realizes
every gate that `P` realizes. -/
def Transport : Prop :=
  ∀ (Q : Type u) (Q' : Type v) [DecidableEq Q] [DecidableEq Q'] (n : ℕ) (P : OPat Q n) (P' : OPat Q' n)
    (f : Q → Q') (r : Q → EuclideanSpace ℝ (Fin 3)) (s : Q → Fin 2)
    (r' : Q' → EuclideanSpace ℝ (Fin 3)) (s' : Q' → Fin 2) (U : Op n),
    Set.InjOn f P.C → P'.C = P.C.image f →
    (∀ a ∈ P.C, ∀ b ∈ P.C, (s(f a, f b) ∈ P'.E ↔ s(a, b) ∈ P.E)) →
    (∀ i, (P'.inp i : Q') = f (P.inp i)) → (∀ i, (P'.out i : Q') = f (P.out i)) →
    (∀ a ∈ P.C, r' (f a) = r a) → (∀ a ∈ P.C, s' (f a) = s a) →
    P.Realizes r s U → P'.Realizes r' s' U

/-- **Idle wires**: the qubits `w i` with no edges, each the input and the output of its wire, realize
the identity on every branch. -/
def Idle : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (n : ℕ) (w : Fin n ↪ Q) (r : Q → EuclideanSpace ℝ (Fin 3))
    (s : Q → Fin 2), (OPat.idle w).Realizes r s 1

/-- **Nonzero outputs** (issue MBS-9): a pattern that realizes a unitary `U` on the branch `s` gives a
nonzero output for every nonzero input. -/
def NonzeroOutput : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (n : ℕ) (P : OPat Q n) (r : Q → EuclideanSpace ℝ (Fin 3))
    (s : Q → Fin 2) (U : Op n), U ∈ unitaryGroup (Qubits n) ℂ → P.Realizes r s U →
    ∀ ψ : State n, ψ ≠ 0 → P.output r s ψ ≠ 0

/-- **Eqs. (S32)–(S36)** (SM pp. 6–7), for every `N ≥ 2`: with `φ = φ_M = wt/M` and `g = g_μ = μ/(2w)`, one
Trotter step `U_g` of Eq. (S30) (item KITAEVMBQC's `trotterStep`) is, for `N = 2`, the product (S32), and
for `N ≥ 3`, `W̃_g^{(N−1)} (∏_{j=2}^{N−2} V_g^{(j)}) W_g^{(1)}` (Eq. (S33): `W̃_g^{(2)} W_g^{(1)}` for `N = 3`), the
product over `j` in the time order `V_g^{(N−2)} ⋯ V_g^{(2)}` (MBS-17). -/
def Decomposition : Prop :=
  ∀ (w μ t : ℝ) (M : ℕ),
    trotterStep 2 w μ t M =
        legOut 2 0 * legOut 2 1 * rzzW 2 0 (-2 * phiM w t M) * legIn 2 0 (phiM w t M) (gMu w μ) *
          legIn 2 1 (phiM w t M) (gMu w μ) ∧
    ∀ N : ℕ, 3 ≤ N →
      trotterStep N w μ t M =
        wtGate N (phiM w t M) (gMu w μ) * vChain N (phiM w t M) (gMu w μ) *
          wGate N (phiM w t M) (gMu w μ)

/-- **The glued-graph pattern framework.** -/
def Framework : Prop :=
  Gluing.{u} ∧ LatticePiece ∧ Transport.{u, v} ∧ Idle.{u} ∧ NonzeroOutput.{u}

/-- The statement of item `KITAEVCHAIN` (block `kitaevmbqc`, second part). -/
def Statement : Prop :=
  Framework.{u, v} ∧ Decomposition

end

end QCertBench.KITAEVCHAIN
