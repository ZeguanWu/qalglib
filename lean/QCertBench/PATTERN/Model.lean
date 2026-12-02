import QCertBench.VREG.Model

/-!
# PATTERN: measurement patterns — commands, signals and definiteness (definitions)

Item `PATTERN` (`items/PATTERN/ITEM.md`), library block `pattern` (shared model of the MBQC
families MCALC, MBFLOW, MBUNIV). This file only defines. `QCertBench.PATTERN.Statement` states the
item's claims about these definitions. Later MBQC items build on this file (block `patternsem`
gives patterns their meaning on block `vreg`'s registers, block `opengraph` reads off their open
graphs), so every definition below is part of the frozen statement.

## Sources

* V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, arXiv:0704.1263v1 (library
  source `DKP07`): §2.1, pp. 5–6 (commands, `|±_α⟩`, outcomes, signals, Eqs. (1)–(5)); Figure 1,
  p. 7 (`S := 0, 1, s_i, S + S`); §2.2, Definition 1 with (D0)–(D3), pp. 6–7 (and the run
  described on p. 7); §3.1, p. 9 (operational semantics: `N_i` sends `q` to `q ⊗ |+⟩_i`, a
  measurement moves its qubit from the active set to the measured set, `s_Γ`); §3.2, p. 10 ("the
  input state is tensored with as many `|+⟩`s as there are non-inputs in `V` (the `N`
  commands)"); §4, Eqs. (7)–(8), p. 13 (patterns printed without their preparations).
* V. Danos, E. Kashefi, *Determinism in the one-way model*, arXiv:quant-ph/0506062v2 (`DK06`),
  §II, pp. 1–2: explicit preparations and runnability (R0)–(R2).
* D. E. Browne, E. Kashefi, M. Mhalla, S. Perdrix, *Generalized flow and determinism in
  measurement-based quantum computation*, arXiv:quant-ph/0702212v1 (`BKMP07`), §2, pp. 3–4:
  measurements `M_i^{λ,α}` in the planes `λ ∈ {(X,Y), (X,Z), (Y,Z)}`, runnable patterns.

Formulas checked against rendered PDF pages on 2026-11-08 (DKP07 pp. 5–7, 9, 13; DK06 pp. 1–2;
BKMP07 pp. 3–4).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Qubit names and the computation space.** Qubits are elements of an ambient type `Q` with
  decidable equality; a pattern has three finite sets `V, I, O : Finset Q` (DKP07 Definition 1:
  "three finite sets `V, I, O`", with the maps `ι`, `o` omitted as DKP07 does), so that
  composition (`V₁ ∪ V₂`, DKP07 Definition 2) is a union. With `Q` a finite type and
  `V = Finset.univ` this is the design note's "finite type of qubits".
* **Commands** (`Cmd`): `N i`, `E i j` with `i ≠ j`, `M i λ α s t` (the dependent measurement
  `ᵗ[M_i^{λ,α}]ˢ` with X-signal `s` and Z-signal `t`; DKP07's measurements are those with
  `λ = XY`), `X i s`, `Z i s` (the corrections `X_i^s`, `Z_i^s`, with `U^0 = I`, `U^1 = U`).
  Angles are real numbers; everything they determine depends on them modulo `2π`.
* **The command sequence** is a list executed head first: `cmds = [A₁, A₂, …, A_n]` is DKP07's
  `A_n ⋯ A_1` ("`A_1` first and `A_n` last"). `Pattern.ofPrinted` reverses a sequence written in
  the printed order.
* **Signals** (`Signal`) are in normal form: a constant bit plus the `ℤ₂`-sum of the outcomes of a
  finite set of qubits, the signal's domain.
* **Preparations.** A non-input qubit is prepared by its `N` command, or, if the pattern has no `N`
  command for it, at the start (DKP07 p. 7: "the non-input qubits are all set to the `|+⟩` state";
  §3.2; Eqs. (7)–(8) and §6 print no preparations). DK06 and BKMP07 write every preparation
  (`Runnable`).
* **Definiteness** (`D0`–`D3`) is checked on the command sequence, position by position, with the
  qubits measured and prepared among the earlier commands. `PrepFresh` is the condition, implicit
  in DKP07's rule `N_i : q ↦ q ⊗ |+⟩_i`, that an `N_i` acts on a qubit that is not yet there (issue
  PATTERN-1). `Valid` collects the conditions under which a run is defined.
* **Live sets** (`live k`): the qubits present (prepared or input, not yet measured) before the
  command at position `k`, computed from the syntax. Block `patternsem` runs a pattern through the
  registers of these sets (block `vreg`'s subtype registers).
* **The measurement** `M^α` (DKP07 §2.1): the orthogonal projections onto `|±_α⟩ = (|0⟩ ±
  e^{iα}|1⟩)/√2` (`ketPM`, `measPM`), outcome `0` for `|+_α⟩`; the dependent angle
  `(-1)^s α + tπ` of Eq. (1) is `depAngle`.
-/

namespace QCertBench.PATTERN

open QCertBench.CIRCUIT QCertBench.DENSITY

noncomputable section

universe u

/-! ## Measurement planes (BKMP07 §2) -/

/-- The plane of a one-qubit measurement (BKMP07 §2, p. 3): `(X, Y)`, `(X, Z)` or `(Y, Z)`. DKP07
and DK06 measure in the `(X, Y)` plane only (`ketPM`); the bases of the other two planes are block
`opengraph`'s. -/
inductive Plane : Type
  /-- The `(X, Y)` plane: the basis `|±_α⟩` of DKP07. -/
  | XY
  /-- The `(X, Z)` plane. -/
  | XZ
  /-- The `(Y, Z)` plane. -/
  | YZ
  deriving DecidableEq, Repr

/-! ## Signals (DKP07 §2.1, Figure 1) -/

/-- **A signal** (DKP07 §2.1 and Figure 1: `S := 0, 1, s_i, S + S`, "the summation is understood as
being done in `ℤ₂`"), in normal form: the constant bit `const` plus the sum of the outcomes `s_i` of
the qubits `i ∈ dom`. Its value for the outcomes `σ` is `const + ∑_{i ∈ dom} σ i` (`eval`), and
`dom` is DKP07's *domain*, "the set of qubits on which it depends". -/
structure Signal (Q : Type u) : Type u where
  /-- The constant bit. -/
  const : Fin 2
  /-- The domain: the qubits whose outcomes are added. -/
  dom : Finset Q

namespace Signal

/-- The signal `0`. -/
def zero {Q : Type u} : Signal Q :=
  ⟨0, ∅⟩

/-- The signal `1`. -/
def one {Q : Type u} : Signal Q :=
  ⟨1, ∅⟩

/-- The outcome `s_i` of the measurement of qubit `i`. -/
def out {Q : Type u} (i : Q) : Signal Q :=
  ⟨0, {i}⟩

/-- The sum `S + T` in `ℤ₂`: the constants add, and an outcome in both domains cancels
(`s_i + s_i = 0`), so the domain is the symmetric difference. -/
def add {Q : Type u} [DecidableEq Q] (S T : Signal Q) : Signal Q :=
  ⟨S.const + T.const, symmDiff S.dom T.dom⟩

instance {Q : Type u} [DecidableEq Q] : Add (Signal Q) :=
  ⟨add⟩

/-- The value of a signal for the outcomes `σ` (DKP07 §3.1: `s_Γ`, "the value of `s` given by the
outcome map `Γ`"): `const + ∑_{i ∈ dom} σ i` in `ℤ₂`. -/
def eval {Q : Type u} (S : Signal Q) (σ : Q → Fin 2) : Fin 2 :=
  S.const + ∑ i ∈ S.dom, σ i

end Signal

/-! ## Commands (DKP07 §2.1, Figure 1; BKMP07 §2) -/

/-- **The commands** of the measurement calculus (DKP07 §2.1 and Figure 1; BKMP07 §2), on qubits
named by `Q`. -/
inductive Cmd (Q : Type u) : Type u
  /-- `N_i`: prepare qubit `i` in the state `|+⟩`. -/
  | N (i : Q)
  /-- `E_ij := ∧Z_ij`: the controlled-`Z` gate on the two distinct qubits `i` and `j`. -/
  | E (i j : Q) (h : i ≠ j)
  /-- `ᵗ[M_i^{λ,α}]ˢ`: the destructive measurement of qubit `i` in the plane `λ` at the angle `α`,
  depending on the X-signal `s` and the Z-signal `t`. In the `(X, Y)` plane it is DKP07's
  `ᵗ[M_i^α]ˢ := M_i^{(-1)^s α + tπ}` (Eq. (1), `depAngle`). -/
  | M (i : Q) (plane : Plane) (α : ℝ) (s t : Signal Q)
  /-- `X_i^s`: the Pauli correction `X` on qubit `i` if the signal `s` is `1` (`X^0 = I`). -/
  | X (i : Q) (s : Signal Q)
  /-- `Z_i^s`: the Pauli correction `Z` on qubit `i` if the signal `s` is `1` (`Z^0 = I`). -/
  | Z (i : Q) (s : Signal Q)

namespace Cmd

variable {Q : Type u}

/-- The qubits a command acts on: `i` for `N_i`, `M_i`, `X_i`, `Z_i`, and `i, j` for `E_ij`. -/
def qubits [DecidableEq Q] : Cmd Q → Finset Q
  | N i => {i}
  | E i j _ => {i, j}
  | M i _ _ _ _ => {i}
  | X i _ => {i}
  | Z i _ => {i}

/-- The qubits whose outcomes a command depends on: the domains of its signals (DKP07 §2.1: "the
domain of the signals of a dependent command … represents the set of measurements which one has to
do before one can determine the actual value of the command"). -/
def dom [DecidableEq Q] : Cmd Q → Finset Q
  | N _ => ∅
  | E _ _ _ => ∅
  | M _ _ _ s t => s.dom ∪ t.dom
  | X _ s => s.dom
  | Z _ s => s.dom

/-- The qubit a preparation prepares (`none` for the other commands). -/
def prepOf : Cmd Q → Option Q
  | N i => some i
  | _ => none

/-- The qubit a measurement measures (`none` for the other commands). -/
def measOf : Cmd Q → Option Q
  | M i _ _ _ _ => some i
  | _ => none

/-- **One step of the live set** (DKP07 §3.1): the command, run on a state of the qubits `S`, leaves
a state of the qubits `S'`. `N_i` adds the qubit `i`, which must not be there (`q ↦ q ⊗ |+⟩_i`);
a measurement removes its qubit ("the measurement moves an index from `V` to `W`"); `E`, `X`, `Z`
act in place on qubits that are there. -/
def LiveStep [DecidableEq Q] : Cmd Q → Finset Q → Finset Q → Prop
  | N i, S, S' => i ∉ S ∧ S' = insert i S
  | E i j _, S, S' => i ∈ S ∧ j ∈ S ∧ S' = S
  | M i _ _ _ _, S, S' => i ∈ S ∧ S' = S.erase i
  | X i _, S, S' => i ∈ S ∧ S' = S
  | Z i _, S, S' => i ∈ S ∧ S' = S

end Cmd

/-- The qubits prepared by the `N` commands of a list. -/
def preparedIn {Q : Type u} [DecidableEq Q] (l : List (Cmd Q)) : Finset Q :=
  (l.filterMap Cmd.prepOf).toFinset

/-- The qubits measured by the measurement commands of a list. -/
def measuredIn {Q : Type u} [DecidableEq Q] (l : List (Cmd Q)) : Finset Q :=
  (l.filterMap Cmd.measOf).toFinset

/-! ## Patterns (DKP07 Definition 1) -/

/-- **A pattern** (DKP07 §2.2, Definition 1): the computation space `V`, the inputs `I` and the
outputs `O` (finite sets of qubits, possibly overlapping), and the command sequence. `cmds` lists
the commands in the order they run: `cmds = [A₁, …, A_n]` is DKP07's `A_n ⋯ A_1`. The conditions
of Definition 1 are the predicates `OnSpace` and `Definite` below. -/
structure Pattern (Q : Type u) : Type u where
  /-- The computation space `V`. -/
  V : Finset Q
  /-- The inputs `I`. -/
  I : Finset Q
  /-- The outputs `O`. -/
  O : Finset Q
  /-- The commands, in the order they run (first command first). -/
  cmds : List (Cmd Q)

namespace Pattern

/-- A pattern from its command sequence in the printed order `A_n ⋯ A_1` (last command first), as
DKP07 writes it. -/
def ofPrinted {Q : Type u} (V I O : Finset Q) (printed : List (Cmd Q)) : Pattern Q :=
  ⟨V, I, O, printed.reverse⟩

variable {Q : Type u} [DecidableEq Q] (P : Pattern Q)

/-- The commands apply to qubits in `V`, and `I, O ⊆ V` (DKP07 Definition 1: "a finite sequence of
commands … applying to qubits in `V`"; the injections `ι : I → V`, `o : O → V`). -/
def OnSpace : Prop :=
  P.I ⊆ P.V ∧ P.O ⊆ P.V ∧ ∀ c ∈ P.cmds, c.qubits ⊆ P.V

/-- The qubits measured before the command at position `k` (positions count from `0`). -/
def measuredBefore (k : ℕ) : Finset Q :=
  measuredIn (P.cmds.take k)

/-- The qubits prepared at the start: the non-inputs of `V` that have no `N` command (DKP07 p. 7:
"the non-input qubits are all set to the `|+⟩` state, then the commands are executed"). -/
def implicitPrep : Finset Q :=
  (P.V \ P.I) \ preparedIn P.cmds

/-- The qubits prepared before the command at position `k`: those prepared at the start and those
prepared by an earlier `N` command. -/
def preparedBefore (k : ℕ) : Finset Q :=
  P.implicitPrep ∪ preparedIn (P.cmds.take k)

/-- **The live set** before the command at position `k`: the inputs and the prepared qubits that
are not yet measured (DKP07 §3: "the finite set of qubits that are still active (i.e. not yet
measured)"). `live 0` is where the run starts and `live n`, `n` the number of commands, where it
ends. -/
def live (k : ℕ) : Finset Q :=
  (P.I ∪ P.preparedBefore k) \ P.measuredBefore k

/-- **(D0)** No command depends on an outcome not yet measured. -/
def D0 : Prop :=
  ∀ k (hk : k < P.cmds.length), P.cmds[k].dom ⊆ P.measuredBefore k

/-- **(D1)** No command acts on a qubit already measured. -/
def D1 : Prop :=
  ∀ k (hk : k < P.cmds.length), ∀ i ∈ P.cmds[k].qubits, i ∉ P.measuredBefore k

/-- **(D2)** No command acts on a qubit not yet prepared, unless it is an input qubit. A
preparation `N_i` is the command that prepares `i`, so (D2) is about the other commands. -/
def D2 : Prop :=
  ∀ k (hk : k < P.cmds.length), P.cmds[k].prepOf = none →
    ∀ i ∈ P.cmds[k].qubits, i ∈ P.I ∨ i ∈ P.preparedBefore k

/-- **(D3)** A qubit `i` of `V` is measured if and only if `i` is not an output. -/
def D3 : Prop :=
  ∀ i ∈ P.V, i ∈ measuredIn P.cmds ↔ i ∉ P.O

/-- **Definiteness** (D): the conjunction of (D0)–(D3) (DKP07 Definition 1). -/
def Definite : Prop :=
  P.D0 ∧ P.D1 ∧ P.D2 ∧ P.D3

/-- **(DN)** Every preparation `N_i` acts on a qubit that is not an input and has not been prepared
by an earlier `N` command: DKP07's rule `N_i : q ↦ q ⊗ |+⟩_i` needs `i` not to be there yet.
Neither (D0)–(D3) nor DK06's (R0)–(R2) state it (issue PATTERN-1). -/
def PrepFresh : Prop :=
  ∀ k (hk : k < P.cmds.length), ∀ i ∈ P.cmds[k].prepOf, i ∉ P.I ∧ i ∉ preparedIn (P.cmds.take k)

/-- **A pattern whose run is defined**: commands on `V`, definite, and every preparation fresh.
DKP07's patterns are the `OnSpace` and `Definite` ones (Definition 1); block `patternsem` gives
meaning to the `Valid` ones. -/
def Valid : Prop :=
  P.OnSpace ∧ P.Definite ∧ P.PrepFresh

/-- **(R0)** (DK06 §II) No command depends on an outcome not yet measured: (D0). -/
def R0 : Prop :=
  P.D0

/-- **(R1)** (DK06 §II; BKMP07 §2) No command acts on a qubit already measured or not yet prepared
(except preparation commands). Inputs are there from the start ("qubits in `I` are given in an
arbitrary state", DK06 p. 2), and "prepared" means prepared by an earlier `N` command. -/
def R1 : Prop :=
  ∀ k (hk : k < P.cmds.length), ∀ i ∈ P.cmds[k].qubits,
    i ∉ P.measuredBefore k ∧ (P.cmds[k].prepOf ≠ none ∨ i ∈ P.I ∨ i ∈ preparedIn (P.cmds.take k))

/-- **(R2)** (DK06 §II; BKMP07 §2) A qubit `i` of `V` is measured (prepared) if and only if `i` is not
an output (input). -/
def R2 : Prop :=
  ∀ i ∈ P.V, (i ∈ measuredIn P.cmds ↔ i ∉ P.O) ∧ (i ∈ preparedIn P.cmds ↔ i ∉ P.I)

/-- **Runnable** (DK06 §II; BKMP07 §2): (R0)–(R2), every preparation written as an `N` command. -/
def Runnable : Prop :=
  P.R0 ∧ P.R1 ∧ P.R2

/-! Definiteness and runnability are decidable on the command sequence (DKP07 p. 7: "statically
verifiable on the pattern command sequence"). -/

instance : Decidable P.OnSpace := by unfold OnSpace; infer_instance
instance : Decidable P.D0 := by unfold D0; infer_instance
instance : Decidable P.D1 := by unfold D1; infer_instance
instance : Decidable P.D2 := by unfold D2; infer_instance
instance : Decidable P.D3 := by unfold D3; infer_instance
instance : Decidable P.Definite := by unfold Definite; infer_instance
instance : Decidable P.PrepFresh := by unfold PrepFresh; infer_instance
instance : Decidable P.Valid := by unfold Valid; infer_instance
instance : Decidable P.R1 := by unfold R1; infer_instance
instance : Decidable P.R2 := by unfold R2; infer_instance
instance : Decidable P.Runnable := by unfold Runnable R0; infer_instance

end Pattern

/-! ## The measurement `M^α` (DKP07 §2.1) -/

/-- **The basis of the measurement `M^α`** (DKP07 §2.1, p. 5): `|±_α⟩ = (|0⟩ ± e^{iα}|1⟩)/√2`, with
`ketPM α 0 = |+_α⟩` and `ketPM α 1 = |−_α⟩`; the bit `b` is the outcome (DKP07 p. 6: "`s_i = 0` if
under the corresponding measurement the state collapses to `|+_α⟩`, and `s_i = 1` if to
`|−_α⟩`"). `ketPM 0 0` is the state `|+⟩` that `N_i` prepares. -/
def ketPM (α : ℝ) (b : Fin 2) : State 1 :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (ket ![0] + ((-1 : ℂ) ^ (b : ℕ) * Complex.exp ((α : ℂ) * Complex.I)) • ket ![1])

/-- **The measurement `M^α`** (DKP07 §2.1: "defined by orthogonal projections on `|+_α⟩`, `|−_α⟩`"):
outcome `b` has the projection `|b_α⟩⟨b_α|`. The measurement is destructive: block `patternsem`
applies the bra `⟨b_α|` to the measured qubit (DKP07 §3.1). -/
def measPM (α : ℝ) (b : Fin 2) : State 1 →L[ℂ] State 1 :=
  act (ketbra (ketPM α b))

/-- **The angle of a dependent measurement** (DKP07 Eq. (1)): `ᵗ[M^α]ˢ := M^{(-1)^s α + tπ}`. -/
def depAngle (α : ℝ) (s t : Fin 2) : ℝ :=
  (-1) ^ (s : ℕ) * α + ((t : ℕ) : ℝ) * Real.pi

end

end QCertBench.PATTERN
