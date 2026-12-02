import QCertBench.BKDEPTH.Model

/-!
# BKDEPTH: the depth of patterns and of circuits (statement)

Item `BKDEPTH` (`items/BKDEPTH/ITEM.md`), library block `bkdepth` (family MBUNIV). The definitions
are in `QCertBench.BKDEPTH.Model`; this file states the item's claims and proves nothing.
`QCertBench.BKDEPTH.Main` proves `statement : Statement`.

## Source

BK09 (arXiv:0704.1736v1): §2.1 (p. 4), §3 (pp. 6–8: Lemma 3.1 with its proof, Definitions
3.2–3.3), §4 (Theorem 4.1 with its proof, p. 9), §7 (Proposition 7.4, Lemma 7.5 and Theorem 7.9,
pp. 18–21), §8.1 (Lemma 8.10 with its proof, p. 27). Checked on rendered pages (2026-11-12).

## What is stated (reading choices R1–R10 in `ITEM.md`)

* `PrepLower` (Lemma 3.1, the half its proof argues): the preparation depth is at least the degree
  of every qubit in the entanglement graph, so at least its maximum degree `Δ(G)`.
* `ClusterPrep4` (§3.1, the 2D cluster in depth 4): a command list whose entangling commands join
  neighbouring sites of `ℤ²`, no pair twice, has preparation depth at most `4`. Proved by an explicit
  colouring of the edges by direction and parity, not by Kőnig's theorem (route change, R7).
* `Standardization` (Theorem 4.1): for a valid pattern with its preparations elided that rewrites
  (item STANDARD's `⇒⋆`) to a pattern in standard form, the depth of the standard pattern is at most
  the depth of the wild one.
* `DepthBoundFalse` (Proposition 7.4 and Theorem 7.9, "`D′ ≤ D`", issue MBU-4(a)): false as
  printed. The circuit of one `J(α)` gate has depth `1`; its pattern (Definition 7.1: the
  translation, its standard form, signal shifted; Lemma 7.5 inserts nothing in a circuit without
  `∧Z` gates) has quantum depth `2`.
* `ParityLower` (Lemma 8.10, the lower bound, its one-sentence light-cone proof read as a compressed
  proof): a circuit of unitary gates on at most two qubits each that implements the parity unitary on
  `n` qubits, up to a global phase, has depth at least `log₂ n`.

Not stated (`ITEM.md`, R1):
* Lemma 3.1's upper half for general graphs (`≤ Δ(G) + 1`, Vizing's theorem, cited): a scope
  exclusion with a cited dependency;
* Theorem 7.9 apart from the counterexample (Lemma 7.8 rests on Proposition 7.6, cited from
  Moore–Nilsson; Lemma 7.5 is flawed, MBU-4(b)–(c); the bound `D′ ≤ D + 1` rests on the sketched
  Propositions 6.2–6.3);
* Theorems 8.3 and 8.7 (Lemma 8.2's equivalence and Proposition 6.2 are sketches, Pauli
  simplification is described only through a citation), Propositions 6.2–6.4, 8.4, 8.8, 8.9
  (item CLIFFORDROUND left Propositions 8.4 and 8.8 to this block; they rest on Theorem 8.3);
* Lemma 8.10's pattern of depth 2 (by Proposition 8.8, whose proof cites DKP07 and others).
-/

namespace QCertBench.BKDEPTH

open QCertBench.CIRCUIT QCertBench.PATTERN QCertBench.STANDARD QCertBench.SIGNALSHIFT
  QCertBench.JUNIV QCertBench.CIRCTOPATTERN QCertBench.CLUSTER

universe u

/-- **BK09 Lemma 3.1, the lower half** (p. 7: "At each timestep, a given qubit can interact with at
most one other qubit. In terms of the entanglement graph, this means that at each timestep, a given
node can interact with at most one of its neighbours … the entire preparation corresponds to an edge
colouring of the entanglement graph"; `Δ(G) ≤ χ′(G)`): the preparation depth of a command list is at
least the degree of each qubit in its entanglement graph. -/
def PrepLower : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (l : List (Cmd Q)) (v : Q), entDegree l v ≤ prepDepth l

/-- **The 2D cluster in depth 4** (BK09 §3.1, p. 7: "the two-dimensional grid (called cluster state) …
The cluster state is a bipartite graph and hence by König's theorem [28], its edge-chromatic number
is `Δ(G)`, hence from the above Lemma we conclude that any unitary can be implemented with a cluster
state that can be prepared in depth 4"): a command list whose entangling commands join neighbouring
sites of the square lattice `ℤ²` (item CLUSTER's `lattice 2`), no two of them the same pair of
sites, has preparation depth at most `4`. -/
def ClusterPrep4 : Prop :=
  ∀ l : List (Cmd (Site 2)), (∀ p ∈ entPairs l, (lattice 2).Adj p.1 p.2) →
    ((entPairs l).map fun p => s(p.1, p.2)).Nodup → prepDepth l ≤ 4

/-- **BK09 Theorem 4.1** (p. 9: "Whenever `𝒫 ⇒⋆ 𝒫′` where `𝒫′` is in standard form, the depth of
`𝒫′` is less than or equal to the depth of `𝒫`"): for a valid pattern `P` with its preparations
elided (BK09 and DKP07 prepare the non-input qubits at the start) and a pattern `P′` in standard form
(`EMC`) that `P` rewrites to, the depth of `P′` (preparation plus quantum depth) is at most the depth
of `P` as a wild pattern (the least sum of the depths of its standard parts). -/
def Standardization : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P P' : Pattern Q), P.Valid → NoPrep P → RewritesStar P P' →
    EMC P'.cmds → stdDepth P' ≤ wildDepth P

/-- **"`D′ ≤ D`" is false as printed** (BK09 Proposition 7.4: the pattern of a circuit of depth `D(n)`
has "depth smaller than or equal to `D(n)`"; Theorem 7.9: "`𝒫` has quantum depth `D′` (we know that
`D′ ≤ D`)"; issue MBU-4(a)): the circuit of one `J(α)` gate has depth `1`, and the pattern of
Definition 7.1 for it (every standard pattern its translation rewrites to, signal shifted) has
quantum depth `2`. -/
def DepthBoundFalse : Prop :=
  ∀ α : ℝ, circDepth (singleJ α) = 1 ∧
    ∀ P' : Pattern ℕ, RewritesStar (translate (singleJ α)) P' → Standard P' →
      qdepth (signalShift P') = 2

/-- **BK09 Lemma 8.10, the lower bound** (p. 27: "Assume `C` to be any circuit consisting of 1- and
2-qubit gates that implements this unitary. Then the depth of `C` is in `Ω(log n)`. Proof. Since the
state of the last output qubit depends on every input qubit, and the circuit has only 1– and 2–qubit
gates, the depth of the circuit must be in `Ω(log n)`"): a circuit on the `n` qubits whose gates are
unitaries on at most two qubits and whose operator is the parity unitary times a global phase has
depth at least `log₂ n`, that is `n ≤ 2 ^ depth`. -/
def ParityLower : Prop :=
  ∀ (n : ℕ) (C : Circuit UGate n) (θ : ℝ), (∀ g ∈ C, g.arity ≤ 2) →
    C.eval uGateOp = Complex.exp (θ * Complex.I) • parityOp n → n ≤ 2 ^ circDepth C

/-- **The statement of item `BKDEPTH`**: BK09 Lemma 3.1 (lower half), the 2D cluster in depth 4,
Theorem 4.1, the counterexample to "`D′ ≤ D`" of Proposition 7.4 and Theorem 7.9, and Lemma 8.10
(lower bound). -/
def Statement : Prop :=
  PrepLower.{u} ∧ ClusterPrep4 ∧ Standardization.{u} ∧ DepthBoundFalse ∧ ParityLower

end QCertBench.BKDEPTH
