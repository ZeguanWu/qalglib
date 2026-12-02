import QCertBench.CLUSTER2DUNIV.Model
import QCertBench.SIGNALSHIFT.Defs

/-!
# CLIFFORDROUND: Clifford circuits in a single round of measurements (definitions)

Item `CLIFFORDROUND` (`items/CLIFFORDROUND/ITEM.md`), library block `cliffordround` (family MBUNIV).
This file only defines; `QCertBench.CLIFFORDROUND.Statement` states the item's claims. Every
definition below is part of the frozen statement.

## Sources

* R. Raussendorf, D. E. Browne, H. J. Briegel, *Measurement-based quantum computation with cluster
  states*, arXiv:quant-ph/0301052v2 (`RBB03`): §II I (p. 21), "Quantum circuits in the Clifford group
  can be realized in a single step", and Eq. (77) (p. 12), `U'_g = U_g` for the gates of the Clifford
  group.
* R. Raussendorf, H. J. Briegel, *Computational model underlying the one-way quantum computer*,
  arXiv:quant-ph/0108067v2 (`RB02`): §5.1 (p. 27), "`D = 1` for circuits in the Clifford group".
* V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, arXiv:0704.1263v1 (`DKP07`): p. 6
  (`M^x`, `M^y` are the angles `0`, `π/2` of the `(X, Y)` plane), p. 15 (Eqs. (15)–(16)), §6
  (p. 20: the computational depth complexity), §7, Lemma 14 (p. 24, proof p. 25) and Theorem 4
  (p. 25).

Formulas checked against rendered PDF pages on 2026-11-12 (RBB03 pp. 12, 21; DKP07 pp. 6, 15, 20,
24–26).

## Model (each point is a reading choice listed in `ITEM.md`)

* **The cluster version** uses item CLUSTERGATES's gadgets (their measurement patterns `rCNOT`,
  `rH`, `rS`) and item CLUSTER2DUNIV's network of gate simulations (`Sym`, `symOp`, `byp`, `adapt`,
  `propagate`, `accByp`, `stepsOp`, `symsOp`): a step realizes its gate adapted to the byproduct
  accumulated before it, followed by its own byproduct. A gate whose measurement bases are never
  adapted can be measured in the first round; `fixedOp` is the operator of a network whose steps all
  realize their own gates.
* **The measurement calculus** uses item PATTERN's patterns and commands (run order), item
  PATTERNSEM's branch maps and realized map, item STANDARD's standard form (`NEMC`), and item
  SIGNALSHIFT's quantum computation depth (`qdepth`, BK09 Definitions 3.2–3.3). `M^x` and `M^y` are
  the measurements in the `(X, Y)` plane at the angles `0` and `π/2`, with any signals.
* **A pattern implementing a unitary** `U` on `n` qubits (DKP07 Theorem 4): its realized map is
  `ρ ↦ U ρ U†`, its inputs and outputs read as the `n` qubits of `U` along orderings of them
  (`labelsAlong`, `opAlong`, `Implements`). The Clifford group is item PAULI's `cliffordGroup`, the
  normalizer of the Pauli group (DKP07: "the normalizer of the Pauli group, and hence by definition
  … the Clifford group").
-/

namespace QCertBench.CLIFFORDROUND

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM
  QCertBench.STANDARD QCertBench.SIGNALSHIFT QCertBench.CLUSTER2DUNIV

universe u

noncomputable section

/-! ## The cluster version (RBB03 §II I, Eq. (77); RB02 §5.1) -/

/-- **A gate of the Clifford group** among the network's gates (RBB03 Eq. (77), §II I): CNOT, `H` or
`U_z[π/2]`, that is, any gate but the general rotation. -/
def IsCliffordSym {n : ℕ} (g : Sym n) : Prop :=
  ∀ (i : Fin n) (ξ η ζ : ℝ), g ≠ .rot i ξ η ζ

/-- **The operator of a network whose steps are not adapted**: each step realizes its own gate,
followed by its byproduct, the first step acting first (`stepsOp` with `adapt g b = g` everywhere). -/
def fixedOp {n : ℕ} : List (Sym n × ((Fin n → Fin 2) × (Fin n → Fin 2))) → Op n
  | [] => 1
  | (g, B) :: L => fixedOp L * (byp B * symOp g)

/-! ## The measurement calculus (DKP07 §7) -/

variable {Q : Type u}

/-- **Only measurements of the `M^x` and `M^y` kind** (DKP07 p. 6: "For `α = 0, π/2` one obtains the
`X` and `Y` Pauli measurements"; §7): every measurement command is in the `(X, Y)` plane, at the
angle `0` or `π/2`, with any signals. -/
def OnlyMxMy (P : Pattern Q) : Prop :=
  ∀ c ∈ P.cmds, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q),
    c = .M i p α s t → p = .XY ∧ (α = 0 ∨ α = Real.pi / 2)

/-- **Independent measurements** (DKP07 Lemma 14): no measurement command carries a signal, so no
measurement depends on another's outcome. -/
def IndependentMeas (P : Pattern Q) : Prop :=
  ∀ c ∈ P.cmds, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q),
    c = .M i p α s t → s = Signal.zero ∧ t = Signal.zero

/-- The pattern with the computation space, inputs and outputs of `P` and the commands `l`. -/
def withCmds (P : Pattern Q) (l : List (Cmd Q)) : Pattern Q :=
  ⟨P.V, P.I, P.O, l⟩

/-! ## A pattern implementing a unitary (DKP07 Theorem 4) -/

/-- The labels of the qubits of `S` as labels of `n` qubits along an ordering `e` of `S`: qubit `k`
gets the label of `e k`. -/
def labelsAlong {S : Finset Q} {n : ℕ} (e : Fin n ≃ {a // a ∈ S}) :
    VQubits {a // a ∈ S} ≃ Qubits n :=
  Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))

/-- **An `n`-qubit operator read as a map from the inputs to the outputs** of a pattern, along
orderings `eI` of the inputs and `eO` of the outputs: entry `(y, x)` is `U (y ∘ eO) (x ∘ eI)`. -/
def opAlong (P : Pattern Q) {n : ℕ} (eI : Fin n ≃ {a // a ∈ P.I}) (eO : Fin n ≃ {a // a ∈ P.O})
    (U : Op n) : Matrix (VQubits {a // a ∈ P.O}) (VQubits {a // a ∈ P.I}) ℂ :=
  Matrix.reindex (labelsAlong eO).symm (labelsAlong eI).symm U

variable [DecidableEq Q]

/-- **`𝒫` implements the unitary `U`** (DKP07 Theorem 4, with the realized map of Definition 4,
item PATTERNSEM's `realize`): `[[𝒫]](ρ) = U ρ U†` for every operator `ρ` of the inputs, the inputs
and outputs read as the `n` qubits of `U` along the orderings `eI` and `eO`. -/
def Implements (P : Pattern Q) {n : ℕ} (eI : Fin n ≃ {a // a ∈ P.I})
    (eO : Fin n ≃ {a // a ∈ P.O}) (U : Op n) : Prop :=
  ∀ ρ : Matrix (VQubits {a // a ∈ P.I}) (VQubits {a // a ∈ P.I}) ℂ,
    realize P ρ = opAlong P eI eO U * ρ * (opAlong P eI eO U)ᴴ

end

end QCertBench.CLIFFORDROUND
