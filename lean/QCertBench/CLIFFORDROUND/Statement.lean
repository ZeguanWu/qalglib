import QCertBench.CLIFFORDROUND.Defs
import QCertBench.CLUSTERGATES.Statement

/-!
# CLIFFORDROUND: Clifford circuits in a single round of measurements (statement)

Item `CLIFFORDROUND` (`items/CLIFFORDROUND/ITEM.md`), library block `cliffordround`. The definitions
are in `QCertBench.CLIFFORDROUND.Defs`; this file states the item's claims and proves nothing.
`QCertBench.CLIFFORDROUND.Main` proves `statement : Statement`.

## What is claimed (reading choices R1–R10 in `ITEM.md`)

* `CliffordGadgetsPauli` (RBB03 §II I; RB02 §5.1; Eq. (77)): the CNOT, Hadamard and `U_z[π/2]`
  gadgets measure every body qubit along `x̂` or `ŷ` (`σ_x` or `σ_y`), with directions fixed in
  advance, and realize their gates for every outcome string with these fixed patterns (item
  CLUSTERGATES); redundant qubits are measured along `ẑ`; and these gates are never adapted to an
  earlier byproduct (Eq. (77)).
* `CliffordOneRound` (logical depth 1): in a network of Clifford gate simulations no step is
  adapted, so every measurement can be made in the first round: the steps realize the same operator
  whatever byproducts precede them, and it is, up to a global phase, the accumulated byproduct after
  the network `U_{g_N} ⋯ U_{g_1}`.
* `Lemma14Standard` (DKP07 Lemma 14 for standard patterns): a valid standard pattern with only `M^x`
  and `M^y` measurements has a standard implementation of the same map with only independent `M^x`
  and `M^y` measurements and quantum depth at most `2` (Eqs. (15)–(16), then signal shifting).
* `Theorem4If` (DKP07 Theorem 4, the "if" direction, for standard patterns): a unitary implemented by
  a valid standard pattern with only `M^x` and `M^y` measurements is in the Clifford group.

Not claimed (`ITEM.md`, R1): Lemma 14's and Theorem 4's standardization of a general pattern
(soundness of rewriting, item STANDARD's excluded Proposition 10); Theorem 4's "only if" direction
(pattern composition with the tensor case, issue MC-3, and the general Lemma 14); DKP07 Theorem 5
(left for later); BK09 Propositions 8.4 and 8.8 (they rest on Theorem 8.3 of the later block
`bkdepth` and on DKP07 Theorem 4); a layout of a whole circuit on one cluster (item CLUSTERLAYOUT);
RBB03's and RB02's comparisons with known circuit depths.
-/

namespace QCertBench.CLIFFORDROUND

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.PATTERN QCertBench.PATTERNSEM
  QCertBench.STANDARD QCertBench.SIGNALSHIFT QCertBench.GADGETTHM QCertBench.CLUSTERGATES
  QCertBench.CLUSTER2DUNIV

universe u

/-- **The Clifford gadgets measure Pauli operators fixed in advance** (RBB03 §II I: "The measurement
bases to realize the Hadamard- and the `π/2`-phase gate need not be adapted since only operators `σ_x`
and `σ_y` are measured. The same holds for the realization of the CNOT gate"; RB02 §5.1: "The
redundant qubits are measured in `σ_z`"; Eq. (77)):
* every body qubit of the CNOT, `H` and `U_z[π/2]` gadgets is measured along `x̂` or `ŷ`, by a
  pattern that does not depend on any outcome;
* with these patterns the gadgets realize their gates for every outcome string (item CLUSTERGATES);
* redundant qubits are measured along `ẑ` (item CLUSTER2DUNIV's `extendZ`);
* the gates of the Clifford group are not adapted to the byproduct before them (Eq. (77)). -/
def CliffordGadgetsPauli : Prop :=
  (∀ a ∈ gCNOT.CM, rCNOT a = xDir ∨ rCNOT a = yDir) ∧
  (∀ a ∈ gChain.CM, rH a = xDir ∨ rH a = yDir) ∧
  (∀ a ∈ gChain.CM, rS a = xDir ∨ rS a = yDir) ∧
  CNOTGadget ∧ HadamardGadget ∧ PhaseGadget ∧
  (∀ (d : ℕ) (C N : Finset (QCertBench.CLUSTER.Site d)) (hN : N ⊆ C)
      (r : N → EuclideanSpace ℝ (Fin 3)) (a : C), a.1 ∉ N → extendZ hN r a = zDir) ∧
  ∀ (n : ℕ) (g : Sym n) (b : (Fin n → Fin 2) × (Fin n → Fin 2)), IsCliffordSym g → adapt g b = g

/-- **A Clifford circuit has logical depth 1** (RBB03 §II I: "all the Hadamard-, `π/2`-phase- and
CNOT-gates of a quantum circuit can be realized simultaneously in the first measurement round,
regardless of their location in the network. In particular, quantum circuits which consist only of
such gates … can be realized in a single time step"; RB02 §5.1): for a network of Clifford gate
simulations with step byproducts `B_k`, whatever byproduct `b` precedes it, the steps realize the
unadapted operator `fixedOp L` (no measurement basis waits for an outcome), and this is, up to a
global phase, the accumulated byproduct after the network: `fixedOp L · U_Σ(b) =
c · U_Σ(accByp L b) · U_{g_N} ⋯ U_{g_1}`. -/
def CliffordOneRound : Prop :=
  ∀ (n : ℕ) (L : List (Sym n × ((Fin n → Fin 2) × (Fin n → Fin 2)))),
    (∀ p ∈ L, IsCliffordSym p.1) →
    ∀ b : (Fin n → Fin 2) × (Fin n → Fin 2),
      stepsOp L b = fixedOp L ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧ fixedOp L * byp b = c • (byp (accByp L b) * symsOp (L.map Prod.fst))

/-- **DKP07 Lemma 14 for standard patterns** (p. 24: "suppose `𝒫`'s command sequence has
measurements only of the `M^x` and `M^y` kind, then `U` [read: `T`] has a standard implementation,
having only independent measurements, all being of the `M^x` and `M^y` kind (therefore of
computational depth complexity at most 2)"): a valid pattern in standard form (item STANDARD's
`NEMC`) with only `M^x` and `M^y` measurements has a command sequence on the same space, inputs and
outputs that is valid, standard, has only `M^x` and `M^y` measurements, all independent, realizes the
same map (its branch maps are those of the pattern after a bijection of the outcome strings), and has
quantum depth at most `2` (BK09 Definition 3.3: one round of measurements and one of corrections). -/
def Lemma14Standard : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q), P.Valid → NEMC P.cmds → OnlyMxMy P →
    ∃ l : List (Cmd Q),
      (withCmds P l).Valid ∧ NEMC l ∧ OnlyMxMy (withCmds P l) ∧ IndependentMeas (withCmds P l) ∧
      (∃ τ : Outcomes P ≃ Outcomes P, ∀ s, branchMap (withCmds P l) (τ s) = branchMap P s) ∧
      realize (withCmds P l) = realize P ∧ qdepth (withCmds P l) ≤ 2

/-- **DKP07 Theorem 4, the "if" direction, for standard patterns** (p. 25: "Let `U` be a unitary
operator, then `U` is in the Clifford group iff there exists a pattern `𝒫` implementing `U`, having
measurements only of the `M^x` and `M^y` kind"; "For the 'if' direction, we prove that `U` belongs to
the normalizer of the Pauli group, and hence by definition to the Clifford group"): if a valid
pattern in standard form with only `M^x` and `M^y` measurements implements the `n`-qubit unitary `U`,
its inputs and outputs read along any orderings, then `U` is in item PAULI's Clifford group. -/
def Theorem4If : Prop :=
  ∀ (Q : Type u) [DecidableEq Q] (P : Pattern Q) (n : ℕ) (eI : Fin n ≃ {a // a ∈ P.I})
    (eO : Fin n ≃ {a // a ∈ P.O}) (U : UOp n),
    P.Valid → NEMC P.cmds → OnlyMxMy P → Implements P eI eO (U : Op n) → U ∈ cliffordGroup n

/-- **The statement of item `CLIFFORDROUND`**: the cluster version of RBB03 §II I and RB02 §5.1,
DKP07 Lemma 14 for standard patterns, and DKP07 Theorem 4's "if" direction for standard patterns. -/
def Statement : Prop :=
  CliffordGadgetsPauli ∧ CliffordOneRound ∧ Lemma14Standard.{u} ∧ Theorem4If.{u}

end QCertBench.CLIFFORDROUND
