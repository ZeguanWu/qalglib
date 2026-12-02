import QCertBench.OPENGRAPH.Model
import QCertBench.VREG.Split
import QCertBench.CPTP.Basic

/-!
# PATTERNSEM: the meaning of a measurement pattern (definitions)

Item `PATTERNSEM` (`items/PATTERNSEM/ITEM.md`), library block `patternsem` (shared model of the
MBQC families MCALC, MBFLOW, MBUNIV; blocks `jgadget`, `patcompose`, `standard`, `flow` and `gflow`
build on it). This file only defines; it proves nothing. `QCertBench.PATTERNSEM.Statement` states
the item's claims about these definitions. Later MBQC items build on this file, so every
definition below is part of the frozen statement.

## Sources

* V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, arXiv:0704.1263v1 (library
  source `DKP07`): §3, p. 9 (computation states `q, Γ`; outcome maps; the operational semantics:
  `N_i : q ↦ q ⊗ |+⟩_i`, `E_ij : q ↦ ∧Z_ij q`, `X_i^s : q ↦ X_i^{s_Γ} q`, `Z_i^s : q ↦ Z_i^{s_Γ} q`,
  and `ᵗ[M_i^α]ˢ : V ∪ {i}, W, q, Γ ↦ V, W ∪ {i}, ⟨±_{α_Γ}|_i q, Γ[0/i]` resp. `Γ[1/i]` with
  `α_Γ = (-1)^{s_Γ} α + t_Γ π`; "we leave the states unnormalized"); §3.2, p. 10 (the run from
  `q ⊗ |+…+⟩`; `m` measurements, `2^m` branches, the branch map `A_𝐬 : 𝔥_I → 𝔥_O`); Definition 4,
  Proposition 5 and its proof, pp. 10–11 (the realized map `Σ_𝐬 A_𝐬 ρ A_𝐬†`); Definition 6 and
  Proposition 7, p. 11 (deterministic, strongly deterministic, `2^{n/2} A_𝐬`).
* V. Danos, E. Kashefi, *Determinism in the one-way model*, arXiv:quant-ph/0506062v2 (`DK06`),
  §II, p. 2: branch maps, `T(ρ) := Σ_𝐬 A_𝐬 ρ A_𝐬†`, deterministic, strongly deterministic,
  "uniformly deterministic if it is deterministic for all values of its measurement angles",
  Lemma 1 with its proof.
* D. E. Browne, E. Kashefi, M. Mhalla, S. Perdrix, *Generalized flow and determinism in
  measurement-based quantum computation*, arXiv:quant-ph/0702212v1 (`BKMP07`), §2, pp. 3–5: the
  plane bases (block `opengraph`'s `ketPlane`), the six X- and Z-action equations of p. 4 (the
  `(Y,Z)`–`Z` one corrected, issue FLOW-4), branch maps, "strongly deterministic when branch maps
  are equal (up to a global phase)", uniformly and stepwise deterministic (p. 5).

Formulas checked against rendered PDF pages on 2026-11-08 (DKP07 pp. 9–11; DK06 p. 2; BKMP07
pp. 3–5).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers of live sets.** Qubits are named by any type `Q` with decidable equality (block
  `pattern`). The quantum part of a computation state on the finite set `S : Finset Q` of qubits
  not yet measured is a vector of block `vreg`'s register `Reg S = 𝓗_{{a // a ∈ S}}`, unnormalized
  (DKP07 p. 9). The live set after a command is computed from the syntax (`nextLive`: `N_i` adds
  `i`, a measurement of `i` removes it, the other commands keep the set), so the register of each
  point of a run is a function of the command list (`liveAfter`).
* **One command** (`step`) is a linear map from `Reg S` to `Reg (nextLive c S)`, for the outcomes
  `σ : Q → Fin 2` (DKP07's outcome map `Γ`; only the outcomes of measured qubits are read):
  `N_i` tensors in `|+⟩` (block `graphstate`'s `plus`) as the new qubit `i` (block `vreg`'s
  `addQubitEquiv`); `E_ij` is block `graphstate`'s `cz` on `i, j` (`∧Z`); `X_i^s`, `Z_i^s` apply
  `X^{s_σ}`, `Z^{s_σ}` on `i` (block `vreg`'s `onSite`); `ᵗ[M_i^{λ,α}]ˢ` applies the partial bra
  `⟨b|_i` (block `vreg`'s `braR`) of block `opengraph`'s plane basis `|b_{λ,α'}⟩`, `b = σ i`, at the
  dependent angle `α' = planeAngle λ α s_σ t_σ`, and so removes qubit `i`. A command that does not
  fit the live set (a preparation of a qubit already there, a command on a qubit not there) gives
  the zero map; for valid patterns this never happens (the claim `Channel` shows that the branch
  maps are not degenerate).
* **Dependent angles** (`actX`, `actZ`, `planeAngle`): the X- and Z-actions on the angle of a
  measurement in each plane (BKMP07 p. 4: `M^{λ,α} X = M^{λ, actX λ α}`, `M^{λ,α} Z =
  M^{λ, actZ λ α}`, with `(Y,Z)`: `Z` acting as `α ↦ -α`, issue FLOW-4), applied `s_σ` times for `X`
  and then `t_σ` times for `Z`. In the `(X,Y)` plane this is DKP07's `(-1)^s α + tπ` (item
  `PATTERN`'s `depAngle`) exactly.
* **A run** (`run`) is the composite of the steps along a command list, from any live set.
* **A pattern's branch maps** (`branchMap`): outcome strings are maps `𝐬 : V ∖ O → Fin 2`
  (`Outcomes`, DKP07's `𝐬 ∈ ℤ₂^m`, `m = |V ∖ O|`), extended by `0` off `V ∖ O` (`outcomeMap`). The
  run starts on the inputs `I`, prepares the qubits that have no `N` command at the start (item
  `PATTERN`'s `implicitPrep`, as `N` commands written before the pattern's commands: `startCmds`),
  runs the commands, and ends on the outputs (`castReg`, the identity when the run ends on `O`).
  `branchMat` is its matrix in the computational bases.
* **The realized map** (`realize`) is `ρ ↦ Σ_𝐬 A_𝐬 ρ A_𝐬†` (DKP07 Proposition 5's proof, DK06,
  BKMP07; Definition 4 prints `A_𝐬† (ρ) A_𝐬`, issue MC-2), item `CPTP`'s Kraus map;
  `branchProb` is `tr(A_𝐬 ρ A_𝐬†)`.
* **Determinism** (DKP07 Definition 6; DK06; BKMP07 p. 5): deterministic = the realized map sends
  pure states to pure states; strongly deterministic = all branch maps equal (exactly, DKP07, DK06),
  or equal up to a global phase (BKMP07, issue MC-1); uniformly = for every assignment of angles to
  the measured qubits (`withAngles`); stepwise = at every point of the run where no later command
  depends on an outcome already measured (`ClosedAt`), for the branch maps of that prefix.
-/

namespace QCertBench.PATTERNSEM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY QCertBench.VREG
  QCertBench.GRAPHSTATE QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.CPTP

noncomputable section

universe u

/-! ## Dependent measurements in the three planes (DKP07 Eq. (1), p. 9; BKMP07 p. 4) -/

/-- **The X-action on the angle of a measurement** in the plane `λ` (BKMP07 p. 4):
`M^{(X,Y),α} X = M^{(X,Y),-α}`, `M^{(X,Z),α} X = M^{(X,Z),-α+π}`, `M^{(Y,Z),α} X = M^{(Y,Z),α+π}`. -/
def actX : Plane → ℝ → ℝ
  | .XY, α => -α
  | .XZ, α => -α + Real.pi
  | .YZ, α => α + Real.pi

/-- **The Z-action on the angle of a measurement** in the plane `λ` (BKMP07 p. 4):
`M^{(X,Y),α} Z = M^{(X,Y),α+π}`, `M^{(X,Z),α} Z = M^{(X,Z),-α}`, and `M^{(Y,Z),α} Z = M^{(Y,Z),-α}`,
the last one as corrected in issue FLOW-4 (BKMP07 prints `-α + π`, which swaps the outcomes). -/
def actZ : Plane → ℝ → ℝ
  | .XY, α => α + Real.pi
  | .XZ, α => -α
  | .YZ, α => -α

/-- **The angle of the dependent measurement** `ᵗ[M^{λ,α}]ˢ` for the signal values `s` (X) and `t`
(Z): the X-action applied `s` times, then the Z-action `t` times, so that `ᵗ[M^{λ,α}]ˢ` is
`M^{λ,α} X^s Z^t`. In the `(X, Y)` plane it is DKP07's `α_Γ = (-1)^s α + tπ` (DKP07 p. 9 and
Eq. (1); item `PATTERN`'s `depAngle`). -/
def planeAngle (p : Plane) (α : ℝ) (s t : Fin 2) : ℝ :=
  (actZ p)^[(t : ℕ)] ((actX p)^[(s : ℕ)] α)

/-! ## Registers of live sets and one step of a run (DKP07 §3.1, p. 9) -/

variable {Q : Type u} [DecidableEq Q]

/-- **The register of a set of live qubits** `S`: block `vreg`'s `𝓗_{{a // a ∈ S}}`. The quantum
part of DKP07's computation state `q ∈ 𝔥_V`, with `V` the qubits not yet measured. -/
abbrev Reg (S : Finset Q) : Type u :=
  VState {a // a ∈ S}

/-- `relabel e` (block `vreg`) as a linear map. -/
abbrev relabelLin {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) : VState V →ₗ[ℂ] VState W :=
  (relabel e).toLinearEquiv.toLinearMap

/-- **The live set after a command** (DKP07 p. 9: "the measurement moves an index from `V` to
`W`"): `N_i` adds `i`, a measurement of `i` removes it, `E`, `X`, `Z` keep the set. Reducible, so
that the registers of concrete runs are found by unification. -/
@[reducible] def nextLive : Cmd Q → Finset Q → Finset Q
  | .N i, S => insert i S
  | .E _ _ _, S => S
  | .M i _ _ _ _, S => S.erase i
  | .X _ _, S => S
  | .Z _ _, S => S

/-- The live set after a command list, run from the live set `S` (reducible, as `nextLive`). -/
@[reducible] def liveAfter : List (Cmd Q) → Finset Q → Finset Q
  | [], S => S
  | c :: l, S => liveAfter l (nextLive c S)

/-- **One command of a run** (DKP07 §3.1, p. 9), for the outcomes `σ` (DKP07's outcome map `Γ`,
read only at measured qubits), from the register of the live set `S` to that of `nextLive c S`:
* `N_i`: `q ↦ q ⊗ |+⟩_i`, the new qubit `i` the `Fin 1` summand of block `vreg`'s
  `addQubitEquiv`, `|+⟩` block `graphstate`'s `plus` (BKMP07's `|+_{π/2,0}⟩`);
* `E_ij`: `q ↦ ∧Z_ij q`, block `graphstate`'s `cz` on the live qubits `i, j`;
* `ᵗ[M_i^{λ,α}]ˢ` with outcome `b = σ i`: `q ↦ ⟨b_{λ,α'}|_i q`, block `vreg`'s partial bra `braR` of
  block `opengraph`'s plane basis `ketPlane λ α' b` at `α' = planeAngle λ α s_σ t_σ`, on the
  qubit `i` split off by `addQubitEquiv` read backwards; the result lives on `S ∖ {i}`;
* `X_i^s`, `Z_i^s`: `q ↦ X_i^{s_σ} q`, `Z_i^{s_σ} q` (block `vreg`'s `onSite`).
A command that does not fit `S` (`N_i` with `i ∈ S`; another command on a qubit not in `S`) gives
the zero map. -/
def step (σ : Q → Fin 2) : (c : Cmd Q) → (S : Finset Q) → Reg S →ₗ[ℂ] Reg (nextLive c S)
  | .N i, S =>
      if hi : i ∉ S then
        relabelLin (addQubitEquiv (T := insert i S) hi rfl) ∘ₗ
          (vtensorₗ (A := {a // a ∈ S}) (B := Fin 1)).flip plus
      else 0
  | .E i j _, S =>
      if h : i ∈ S ∧ j ∈ S then
        (vact (cz (V := {a // a ∈ S}) ⟨i, h.1⟩ ⟨j, h.2⟩)).toLinearMap
      else 0
  | .M i p α s t, S =>
      if hi : i ∈ S then
        braRₗ (A := {a // a ∈ S.erase i}) (B := Fin 1)
            (ketPlane p (planeAngle p α (s.eval σ) (t.eval σ)) (σ i)) ∘ₗ
          relabelLin (addQubitEquiv (S := S.erase i) (T := S) (Finset.notMem_erase i S)
            (Finset.insert_erase hi).symm).symm
      else 0
  | .X i s, S =>
      if hi : i ∈ S then
        (vact (onSite (V := {a // a ∈ S}) ⟨i, hi⟩ (pauliXMat ^ (s.eval σ : ℕ)))).toLinearMap
      else 0
  | .Z i s, S =>
      if hi : i ∈ S then
        (vact (onSite (V := {a // a ∈ S}) ⟨i, hi⟩ (pauliZMat ^ (s.eval σ : ℕ)))).toLinearMap
      else 0

/-- **A run** of a command list (first command first, block `pattern`'s convention) from the live
set `S`, for the outcomes `σ`: the composite of the steps (DKP07 §3.2: "E, M and C commands in `𝒫`
are applied in sequence"). -/
def run (σ : Q → Fin 2) : (l : List (Cmd Q)) → (S : Finset Q) → Reg S →ₗ[ℂ] Reg (liveAfter l S)
  | [], _ => LinearMap.id
  | c :: l, S => run σ l (nextLive c S) ∘ₗ step σ c S

/-- The identification of the registers of two equal sets of qubits (the zero map when `S ≠ T`). -/
def castReg (S T : Finset Q) : Reg S →ₗ[ℂ] Reg T :=
  if h : S = T then relabelLin (Equiv.subtypeEquivRight fun a => by rw [h]) else 0

/-- **The matrix of a linear map between registers** in the computational bases: entry `(y, x)` is
`⟨y| f |x⟩`. -/
def linMat {A : Type*} {B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (f : VState A →ₗ[ℂ] VState B) : Matrix (VQubits B) (VQubits A) ℂ :=
  Matrix.of fun y x => f (vket x) y

/-! ## Branch maps and the realized map (DKP07 §3.2, Definition 4) -/

/-- **The preparations at the start**: one `N_i` for each qubit that item `PATTERN` prepares at
the start (`implicitPrep`, the non-inputs of `V` with no `N` command; DKP07 §3.2: "The input state
`q` is then tensored with as many `|+⟩`s as there are non-inputs in `V`"), in the order of
`Finset.toList`. -/
def startCmds (P : Pattern Q) : List (Cmd Q) :=
  P.implicitPrep.toList.map Cmd.N

/-- The commands of a run of `P`: the preparations at the start, then the commands of `P`. -/
def runCmds (P : Pattern Q) : List (Cmd Q) :=
  startCmds P ++ P.cmds

/-- **Outcome strings** (DKP07 §3.2: "Each branch is associated with a unique binary string `𝐬` of
length `m`", `m` the number of non-outputs): maps from the non-outputs `V ∖ O` to `Fin 2`. -/
abbrev Outcomes (P : Pattern Q) : Type u :=
  {a // a ∈ P.V \ P.O} → Fin 2

/-- The outcome map of an outcome string: `𝐬` on `V ∖ O` and `0` elsewhere (only the outcomes of
measured qubits are read). -/
def outcomeMap (P : Pattern Q) (s : Outcomes P) : Q → Fin 2 :=
  fun a => if h : a ∈ P.V \ P.O then s ⟨a, h⟩ else 0

/-- **The branch map** `A_𝐬 : 𝔥_I → 𝔥_O` (DKP07 §3.2, p. 10; DK06 §II; BKMP07 p. 4): the run of
`P` along the branch `𝐬`, from the inputs, through the preparations at the start and the commands
of `P`, to the outputs. -/
def branchMap (P : Pattern Q) (s : Outcomes P) : Reg P.I →ₗ[ℂ] Reg P.O :=
  castReg (liveAfter (runCmds P) P.I) P.O ∘ₗ run (outcomeMap P s) (runCmds P) P.I

/-- The matrix of the branch map `A_𝐬`. -/
def branchMat (P : Pattern Q) (s : Outcomes P) :
    Matrix (VQubits {a // a ∈ P.O}) (VQubits {a // a ∈ P.I}) ℂ :=
  linMat (branchMap P s)

/-- **The map realized by `P`** (DKP07 Definition 4, read as in the proof of Proposition 5, DK06
§II and BKMP07 p. 4): `[[P]](ρ) = Σ_𝐬 A_𝐬 ρ A_𝐬†` on operators of the input register, item
`CPTP`'s Kraus map of the branch maps. -/
def realize (P : Pattern Q) :
    Matrix (VQubits {a // a ∈ P.I}) (VQubits {a // a ∈ P.I}) ℂ →ₗ[ℂ]
      Matrix (VQubits {a // a ∈ P.O}) (VQubits {a // a ∈ P.O}) ℂ :=
  krausMap (branchMat P) (branchMat P)

/-- **The probability of the branch `𝐬`** on the input `ρ` (the block: `tr(A_𝐬 ρ A_𝐬†)`; DKP07
p. 9: "the probability of reaching a given state can be read off its norm"). -/
def branchProb (P : Pattern Q) (s : Outcomes P)
    (ρ : Matrix (VQubits {a // a ∈ P.I}) (VQubits {a // a ∈ P.I}) ℂ) : ℝ :=
  (trace (branchMat P s * ρ * (branchMat P s)ᴴ)).re

/-! ## Determinism (DKP07 Definition 6; DK06 §II; BKMP07 p. 5) -/

/-- A map of operators **sends pure states to pure states**: the projection `|q⟩⟨q|` of every unit
vector goes to `|v⟩⟨v|` for some unit vector `v`. -/
def SendsPureToPure {X : Type*} {Y : Type*} [Fintype X] [Fintype Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : Prop :=
  ∀ q : EuclideanSpace ℂ X, ‖q‖ = 1 → ∃ v : EuclideanSpace ℂ Y, ‖v‖ = 1 ∧ Φ (ketbra q) = ketbra v

/-- **Deterministic** (DKP07 Definition 6; DK06 §II; BKMP07 p. 4): "it realizes a cptp-map that
sends pure states to pure states". -/
def Deterministic (P : Pattern Q) : Prop :=
  SendsPureToPure (realize P)

/-- **Strongly deterministic** (DKP07 Definition 6: "when branch maps are equal"; DK06 §II:
"for all `𝐬₁, 𝐬₂`, `A_{𝐬₁} = A_{𝐬₂}`"): exact equality. -/
def StronglyDeterministic (P : Pattern Q) : Prop :=
  ∀ s s' : Outcomes P, branchMap P s = branchMap P s'

/-- **Strongly deterministic up to a global phase** (BKMP07 p. 5: "when branch maps are equal (up
to a global phase), i.e., for all `𝐬₁, 𝐬₂`, `A_{𝐬₁} = e^{iφ_{𝐬₁,𝐬₂}} A_{𝐬₂}`"), the notion the MBQC
items use (issue MC-1). -/
def StronglyDeterministicUpToPhase (P : Pattern Q) : Prop :=
  ∀ s s' : Outcomes P, ∃ c : ℂ, ‖c‖ = 1 ∧ branchMap P s = c • branchMap P s'

/-- A command with the angle of its measurement replaced by `α i`, `i` the measured qubit (the
other commands, the plane and the signals are kept). -/
def setAngle (α : Q → ℝ) : Cmd Q → Cmd Q
  | .M i p _ s t => .M i p (α i) s t
  | c => c

/-- **`P` with the measurement angles `α`**: every measurement of a qubit `i` gets the angle
`α i`. In a valid pattern each qubit is measured at most once, so `α` assigns one angle to each
measurement (DK06's `α⃗`, `α_i` for the measurement of `i`). -/
def withAngles (P : Pattern Q) (α : Q → ℝ) : Pattern Q :=
  ⟨P.V, P.I, P.O, P.cmds.map (setAngle α)⟩

/-- **Uniformly** (DK06 §II: "uniformly deterministic if it is deterministic for all values of its
measurement angles"; BKMP07 p. 5): the property `D` holds for `P` with every assignment of angles.
`Uniformly Deterministic P` is uniform determinism; `Uniformly StronglyDeterministicUpToPhase P`
is the conclusion of the flow and gflow theorems. -/
def Uniformly (D : Pattern Q → Prop) (P : Pattern Q) : Prop :=
  ∀ α : Q → ℝ, D (withAngles P α)

/-! ## Stepwise determinism (BKMP07 p. 5) -/

/-- The outcome maps of the measurements of a command list: maps from the measured qubits to
`Fin 2`. -/
abbrev ListOutcomes (l : List (Cmd Q)) : Type u :=
  {a // a ∈ measuredIn l} → Fin 2

/-- The outcome map of an outcome string of a command list (`0` off its measured qubits). -/
def listOutcomeMap (l : List (Cmd Q)) (s : ListOutcomes l) : Q → Fin 2 :=
  fun a => if h : a ∈ measuredIn l then s ⟨a, h⟩ else 0

/-- **The branch maps of the first `k` commands** of `P`: the run from the inputs through the
preparations at the start and the commands at positions `< k`, along the outcomes `s` of the
measurements among them, to the register of the qubits live after them. -/
def prefixBranch (P : Pattern Q) (k : ℕ) (s : ListOutcomes (P.cmds.take k)) :
    Reg P.I →ₗ[ℂ] Reg (liveAfter (startCmds P ++ P.cmds.take k) P.I) :=
  run (listOutcomeMap (P.cmds.take k) s) (startCmds P ++ P.cmds.take k) P.I

/-- The map realized by the first `k` commands of `P`: `ρ ↦ Σ_𝐬 A^{(k)}_𝐬 ρ A^{(k)†}_𝐬`. -/
def prefixRealize (P : Pattern Q) (k : ℕ) :=
  krausMap (fun s => linMat (prefixBranch P k s)) (fun s => linMat (prefixBranch P k s))

/-- **A point of the run where every measurement made so far has all its corrections**: no command
at a position `≥ k` depends on the outcome of a qubit measured before position `k` (a dependent
measurement counts as a correction of the outcomes in its signals). -/
def ClosedAt (P : Pattern Q) (k : ℕ) : Prop :=
  k ≤ P.cmds.length ∧
    ∀ j (hj : j < P.cmds.length), k ≤ j → Disjoint P.cmds[j].dom (P.measuredBefore k)

/-- **Stepwise deterministic** (BKMP07 p. 5: "deterministic after performing each single
measurement together with all the corrections depending on the result of that measurement"): at
every point of the run where every measurement made so far has all its corrections, the map
realized so far sends pure states to pure states. -/
def StepwiseDeterministic (P : Pattern Q) : Prop :=
  ∀ k, ClosedAt P k → SendsPureToPure (prefixRealize P k)

/-- **Stepwise strongly deterministic up to a global phase**: at every such point, the branch maps
of the prefix are equal up to a global phase (BKMP07's strong determinism, p. 5, at each step). -/
def StepwiseStronglyDeterministicUpToPhase (P : Pattern Q) : Prop :=
  ∀ k, ClosedAt P k →
    ∀ s s' : ListOutcomes (P.cmds.take k),
      ∃ c : ℂ, ‖c‖ = 1 ∧ prefixBranch P k s = c • prefixBranch P k s'

end

end QCertBench.PATTERNSEM
