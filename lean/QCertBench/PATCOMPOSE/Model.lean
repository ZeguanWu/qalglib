import QCertBench.PATTERNSEM.Model

/-!
# PATCOMPOSE: composing patterns (definitions)

Item `PATCOMPOSE` (`items/PATCOMPOSE/ITEM.md`), library block `patcompose` (a target of the MCALC
family). This file only defines; `QCertBench.PATCOMPOSE.Statement` states the item's claims. The
patterns, their runs, branch maps and realized maps are items `PATTERN`'s and `PATTERNSEM`'s, used
by name. Later items (CZCNOTPAT and others) build on these definitions, so every definition below is
part of the frozen statement.

## Source

V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, arXiv:0704.1263v1 (library source
`DKP07`): §2.3, Definitions 2–3 and the text around them, p. 8; §3.4, Theorem 1 with its proof,
p. 12. Checked on rendered pages on 2026-11-12.

## Model (each point is a reading choice listed in `ITEM.md`)

* **One ambient type of qubit names.** Item `PATTERN`'s patterns have their computation space,
  inputs and outputs as finite sets of one type `Q` ("so that composition (`V₁ ∪ V₂`, DKP07
  Definition 2) is a union", `PATTERN/Model.lean`). DKP07's "`V₁ ∩ V₂ = O₁ = I₂`" is then an
  equation of finite sets (`Composable`), and the composite's space is the union.
* **The composite** `compose P₂ P₁` is DKP07's `𝒫₂𝒫₁` (Definition 2): `V = V₁ ∪ V₂`, `I = I₁`,
  `O = O₂`, and "commands are concatenated", `𝒫₁`'s first. Item `PATTERN` lists commands in the
  order they run, so the list is `P₁.cmds ++ P₂.cmds`.
* **The tensor product** `tensor P₁ P₂` is DKP07's `𝒫₁ ⊗ 𝒫₂` (Definition 3), for `V₁ ∩ V₂ = ∅`
  (`Tensorable`): the unions of the spaces, inputs and outputs, and the concatenated commands.
* **Renaming** along an injection `f : Q ↪ Q'` (DKP07 p. 8: "by renaming the pattern qubits, one can
  always make them composable"; "by renaming qubits in a way that these sets are made disjoint"):
  every qubit name `i` becomes `f i`, in the three sets, in the commands and in the domains of the
  signals; angles, planes and constant bits are kept.
* **The identification of the registers of `O₁` and `I₂`** (DKP07 p. 12: "`𝔥_{O₁} = 𝔥_{I₂}`"):
  item `PATTERNSEM`'s `castReg`, the relabelling of the register of a set to that of an equal set,
  and on operators `castOp`, conjugation by it.
* **The branches of the composite** (DKP07 p. 12: "the pasted diagram describes the same branches
  as does the one associated to the composite"): a branch `s` of `𝒫₂𝒫₁` (an outcome string on
  `V ∖ O₂`) splits as the branch `s₁` of `𝒫₁` and `s₂` of `𝒫₂` (`SplitsAs`) when the outcome maps
  agree on `V₁ ∖ O₁` and on `V₂ ∖ O₂`.
-/

namespace QCertBench.PATCOMPOSE

open Matrix QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM

noncomputable section

universe u v

variable {Q : Type u} [DecidableEq Q]

/-! ## Composition and tensor product (DKP07 Definitions 2–3, p. 8) -/

/-- **Composable patterns** (DKP07 p. 8: "Two patterns `𝒫₁` and `𝒫₂` may be composed if
`V₁ ∩ V₂ = O₁ = I₂`"). -/
def Composable (P₁ P₂ : Pattern Q) : Prop :=
  P₁.V ∩ P₂.V = P₁.O ∧ P₁.O = P₂.I

instance (P₁ P₂ : Pattern Q) : Decidable (Composable P₁ P₂) := by
  unfold Composable; infer_instance

/-- **The composite pattern `𝒫₂𝒫₁`** (DKP07 Definition 2: "`V := V₁ ∪ V₂`, `I = I₁`, `O = O₂`,
commands are concatenated"): the commands of `𝒫₁` run first, then those of `𝒫₂`. -/
def compose (P₂ P₁ : Pattern Q) : Pattern Q :=
  ⟨P₁.V ∪ P₂.V, P₁.I, P₂.O, P₁.cmds ++ P₂.cmds⟩

/-- **Patterns that may be tensored** (DKP07 p. 8: "Two patterns `𝒫₁` and `𝒫₂` may be tensored if
`V₁ ∩ V₂ = ∅`"). -/
def Tensorable (P₁ P₂ : Pattern Q) : Prop :=
  Disjoint P₁.V P₂.V

instance (P₁ P₂ : Pattern Q) : Decidable (Tensorable P₁ P₂) := by
  unfold Tensorable; infer_instance

/-- **The tensor pattern `𝒫₁ ⊗ 𝒫₂`** (DKP07 Definition 3: "`V = V₁ ∪ V₂`, `I = I₁ ∪ I₂`, and
`O = O₁ ∪ O₂`, commands are concatenated"). -/
def tensor (P₁ P₂ : Pattern Q) : Pattern Q :=
  ⟨P₁.V ∪ P₂.V, P₁.I ∪ P₂.I, P₁.O ∪ P₂.O, P₁.cmds ++ P₂.cmds⟩

/-! ## Renaming qubits along an injection (DKP07 p. 8) -/

omit [DecidableEq Q] in
/-- A signal with its domain renamed along `f`. -/
def renameSignal {Q' : Type v} (f : Q ↪ Q') (S : Signal Q) : Signal Q' :=
  ⟨S.const, S.dom.map f⟩

omit [DecidableEq Q] in
/-- A command with its qubits and the domains of its signals renamed along `f`. -/
def renameCmd {Q' : Type v} (f : Q ↪ Q') : Cmd Q → Cmd Q'
  | .N i => .N (f i)
  | .E i j h => .E (f i) (f j) (f.injective.ne h)
  | .M i p α s t => .M (f i) p α (renameSignal f s) (renameSignal f t)
  | .X i s => .X (f i) (renameSignal f s)
  | .Z i s => .Z (f i) (renameSignal f s)

omit [DecidableEq Q] in
/-- **A pattern with its qubits renamed** along the injection `f`: the computation space, the
inputs, the outputs, the commands and the domains of the signals. -/
def rename {Q' : Type v} (f : Q ↪ Q') (P : Pattern Q) : Pattern Q' :=
  ⟨P.V.map f, P.I.map f, P.O.map f, P.cmds.map (renameCmd f)⟩

/-! ## The identification of `𝔥_{O₁}` with `𝔥_{I₂}` and the branches of a composite -/

/-- **An operator on the register of `S` as one on the register of `T`**: conjugation by item
`PATTERNSEM`'s `castReg S T` (the relabelling along `S = T`; the zero map when `S ≠ T`). -/
def castOp (S T : Finset Q)
    (ρ : Matrix (VQubits {a // a ∈ S}) (VQubits {a // a ∈ S}) ℂ) :
    Matrix (VQubits {a // a ∈ T}) (VQubits {a // a ∈ T}) ℂ :=
  linMat (castReg S T) * ρ * (linMat (castReg S T))ᴴ

/-- **The branch `s` of the composite `𝒫₂𝒫₁` splits as `s₁` of `𝒫₁` and `s₂` of `𝒫₂`**: the
outcome maps agree on the measured qubits of each pattern. -/
def SplitsAs (P₁ P₂ : Pattern Q) (s : Outcomes (compose P₂ P₁)) (s₁ : Outcomes P₁)
    (s₂ : Outcomes P₂) : Prop :=
  (∀ a ∈ P₁.V \ P₁.O, outcomeMap P₁ s₁ a = outcomeMap (compose P₂ P₁) s a) ∧
    ∀ a ∈ P₂.V \ P₂.O, outcomeMap P₂ s₂ a = outcomeMap (compose P₂ P₁) s a

end

end QCertBench.PATCOMPOSE
