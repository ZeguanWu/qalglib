import QCertBench.QPE.Defs
import QCertBench.SZEGEDYDETECT.Statement
import QCertBench.AA.Statement

/-!
# APPROXREFL: approximate reflection via phase estimation (MNRS Theorem 6), statement

Item `APPROXREFL` (`items/APPROXREFL/ITEM.md`), library block `approxrefl` (family MNRS). This file
states; it proves nothing. `QCertBench.APPROXREFL.Main` states `statement : Statement`.

## Source

F. Magniez, A. Nayak, J. Roland, M. Santha, *Search via quantum walk*, arXiv:quant-ph/0608026v4
(library source `MNRS07`), §3.2 (pp. 8–10): the standing assumption "the classical Markov chain `P`
is ergodic and reversible"; the state `|π⟩ = ∑_x √π_x |x⟩|p_x⟩` (§3.1, p. 8); the paragraph before
Theorem 5 (p. 9: "`|π⟩` is the unique eigenvector of the unitary operator `W(P)` in `A + B` with
eigenvalue 1, and the remaining eigenvalues in `A + B` are bounded away from 1"); Theorem 5 (phase
estimation, quoted from CEMM); **Theorem 6** and its proof (pp. 9–10). Formulas checked on rendered
pages.

## Model (each point is a reading choice in `ITEM.md`)

* **The chain** (R2). `P` is a row-stochastic real matrix on a finite type `X` with `n ≥ 2` states,
  ergodic (item MARKOV's `IsErgodic`), with a stationary distribution `π`, and reversible with
  respect to it (§3.2's standing assumption). `|π⟩` is `statState P π`, built from item
  SZEGEDYSPEC's `walkA P x = |x⟩|p_x⟩`. `A + B` is `spanOf (walkA P) ⊔ spanOf (walkB P)`. `W(P)` is
  item SZEGEDYSPEC's walk `walkOp (walkA P) (walkB P)` (item SZEGEDYDETECT's `mu P`), and `Δ(P)` is
  item SZEGEDYSPEC's `phaseGap P`.
* **The walk is a box** (R3; AGENTS.md rule 3). The program may call one black box of AA's query
  model on `q` qubits, with inverse and controlled access (MNRS count "calls to the controlled
  quantum walk `c-W(P)` and its inverse `c-W(P)†`"). The statement assumes the box `U` is `W(P)` on
  the walk register `ℂ^{X×X}` encoded in `q` qubits by any injection `enc`, with any unitary action
  on unused codes: BACKTRACK's `IsReflBox`, the model of item SZEGEDYDETECT's walk box.
* **The program** `approxRefl k s q` (R4) is fixed by `k`, `s` and `q` before the chain and the box,
  on `k s + q` qubits: the `k` estimate registers of `s` qubits first (copy `i` on wires
  `s i, …, s i + s − 1`), then the walk register. In time order:
  1. `estimates`: copy `i = 0, …, k − 1` of phase estimation `phaseEst s q` on its estimate register
     and the walk register. `phaseEst` is item QPE's program `qpeProgram s q` (Hadamards, the
     controlled powers, the inverse QFT of item QFT), with its device `j` (controlled `W^{2^j}`, on
     QPE's `devWires`) made of `2^j` calls of controlled `W`;
  2. `flip`: `2|0⟩⟨0| − I` on the `k s` estimate wires (item AA's `zeroRefl`), which multiplies by
     `−1` every basis state with a non-zero estimate in some copy;
  3. `dagger estimates`: the inverse of step 1, the reversed list of adjoint gates, with controlled
     `W†` for controlled `W`.
* **`s`** (R5): the proof sets `s = ⌈log₂(2π/Δ(P))⌉` (`sBits`) and uses only `2^s Δ(P) ≥ 2π`
  ("By definition of `s`"). `Theorem6` is stated for every `s` with `2^s Δ(P) ≥ 2π`;
  `EstimateBits` shows that `sBits` satisfies it and lies in `log₂(1/Δ(P)) + [0, 4]`.
* **Property 3** (R6) is stated for every `ψ ∈ A + B` orthogonal to `|π⟩` as
  `‖(R(P) + I)|0⟩|ψ⟩‖ ≤ 2^{1−k} ‖ψ‖`, the printed bound for unit vectors.
* **Costs** (R7). The calls are counted from the program (`Calls`). The gate counts of property 1
  ("`2ks` Hadamard gates, `O(ks²)` controlled phase rotations") are not stated: the source gives them
  without proof (they come from Theorem 5, quoted), and the program has `4ks` Hadamards (issue
  APR-2).
-/

namespace QCertBench.APPROXREFL

open QCertBench.CIRCUIT QCertBench.Query Matrix
open QCertBench.SZEGEDYSPEC (walkA walkB spanOf phaseGap)
open QCertBench.BACKTRACK (encode IsReflBox)
open scoped InnerProductSpace

noncomputable section

/-! ## The program -/

/-- Programs on `n` qubits that may call one black box on `q` qubits, the walk `W(P)`, with inverse
and controlled access (R3). -/
abbrev WProgram (q n : ℕ) : Type :=
  Program Unit (fun _ => q) (fun _ => ⟨true, true⟩) n

/-- The alphabet of these programs: elementary gates and the calls of the box. -/
abbrev WSym (q : ℕ) : ℕ → Type :=
  QSym Unit (fun _ => q) (fun _ => ⟨true, true⟩)

/-- One call of controlled `W` on the wires `w`, the control on `w 0`. -/
def ctrlW {q n : ℕ} (w : Fin (1 + q) ↪ Fin n) : Instr (WSym q) n :=
  ⟨Sum.inr ⟨(), BoxSym.ctrl rfl⟩, w⟩

/-- Controlled `W^{2^j}` as `2^j` calls of controlled `W`, on the wires of item QPE's device `j`
(control on estimate wire `s − 1 − j`, then the `q` wires of the walk register). -/
def ctrlPow (s q : ℕ) (j : Fin s) : WProgram q (s + q) :=
  List.replicate (2 ^ (j : ℕ)) (ctrlW (QPE.devWires s q j))

/-- **Phase estimation of `W`** with `s` estimate qubits (MNRS Theorem 5's `C(U)`, CEMM §5): item
QPE's `qpeProgram s q` (Hadamards on the estimate wires, the devices `j = 0, …, s − 1`, the inverse
QFT), with device `j`, controlled `W^{2^j}`, made of `2^j` calls of controlled `W` (`ctrlPow`). -/
def phaseEst (s q : ℕ) : WProgram q (s + q) :=
  Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb q) (QPE.hadamards s)) ++
    (List.finRange s).flatMap (ctrlPow s q) ++
    Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb q)
      ((QFT.qftCircuit s).inverse fun _ g => g.adjoint))

/-- The wires of copy `i` of phase estimation in the register of `k s + q` qubits: its estimate
wire `a` is wire `s i + a` (Mathlib's `finProdFinEquiv`), and its target is the walk register, the
last `q` wires, which all copies share. -/
def copyWires (k s q : ℕ) (i : Fin k) : Fin (s + q) ↪ Fin (k * s + q) :=
  ⟨Fin.append (fun a : Fin s => Fin.castAdd q (finProdFinEquiv (i, a))) (Fin.natAdd (k * s)), by
    intro a b h
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        rw [Fin.append_left, Fin.append_left] at h
        have h' := congrArg Fin.val h
        simp only [Fin.val_castAdd, finProdFinEquiv_apply_val] at h'
        exact congrArg _ (Fin.ext (by omega))
      | right b =>
        rw [Fin.append_left, Fin.append_right] at h
        have h' := congrArg Fin.val h
        have hl := (finProdFinEquiv (i, a)).isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
        omega
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        rw [Fin.append_right, Fin.append_left] at h
        have h' := congrArg Fin.val h
        have hl := (finProdFinEquiv (i, b)).isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
        omega
      | right b =>
        rw [Fin.append_right, Fin.append_right] at h
        rw [(Fin.natAdd_inj (k * s)).1 h]⟩

/-- Step 1: `k` copies of phase estimation, copy `0` first, each on its own estimate register and
the walk register (MNRS: "we repeat the circuit `k` times, creating `k` identical copies of the
`s`-qubit state `|ω⟩`"). -/
def estimates (k s q : ℕ) : WProgram q (k * s + q) :=
  (List.finRange k).flatMap fun i => Circuit.mapWires (copyWires k s q i) (phaseEst s q)

/-- Step 2: `2|0⟩⟨0| − I` on the `k s` estimate wires, from elementary gates (item AA's `zeroRefl`),
and the identity on the walk register (MNRS: "We now flip the phase … of all computational basis
states with a non-zero estimate of the phase in any of the `k` copies"). -/
def flip (k s q : ℕ) : WProgram q (k * s + q) :=
  Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb q) (AA.zeroRefl (k * s)))

/-- The inverse of a call of the box: `W ↔ W†` and controlled `W ↔` controlled `W†`. -/
def boxAdj {q : ℕ} : {j : ℕ} → BoxSym q ⟨true, true⟩ j → BoxSym q ⟨true, true⟩ j
  | _, .fwd => .inv rfl
  | _, .inv _ => .fwd
  | _, .ctrl _ => .ctrlInv rfl rfl
  | _, .ctrlInv _ _ => .ctrl rfl

/-- The adjoint symbol, for gates (CIRCUIT's `Gate.adjoint`) and for calls (`boxAdj`). -/
def symAdj (q : ℕ) : ∀ j, WSym q j → WSym q j
  | _, .inl g => .inl g.adjoint
  | _, .inr ⟨u, b⟩ => .inr ⟨u, boxAdj b⟩

/-- The inverse program: the reversed list of adjoint symbols (CIRCUIT's `Circuit.inverse`). -/
def dagger {q n : ℕ} (C : WProgram q n) : WProgram q n :=
  Circuit.inverse (symAdj q) C

/-- **MNRS's `R(P)`** (proof of Theorem 6): the `k` copies of phase estimation, the phase flip,
and the inverse of the `k` copies ("Finally, we reverse the phase estimation. All these operations
together constitute `R(P)`"). -/
def approxRefl (k s q : ℕ) : WProgram q (k * s + q) :=
  estimates k s q ++ flip k s q ++ dagger (estimates k s q)

/-- MNRS's choice `s = ⌈log₂(2π/Δ(P))⌉` (proof of Theorem 6). -/
def sBits (Δ : ℝ) : ℕ :=
  ⌈Real.logb 2 (2 * Real.pi / Δ)⌉₊

/-! ## The chain -/

section Chain

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- MNRS's `|π⟩ = ∑_x √π_x |x⟩|p_x⟩` (§3.1, p. 8), with item SZEGEDYSPEC's `walkA P x`, MNRS's
`|x⟩|p_x⟩`. -/
def statState (P : Matrix X X ℝ) (π : X → ℝ) : EuclideanSpace ℂ (X × X) :=
  ∑ x, ((Real.sqrt (π x) : ℝ) : ℂ) • walkA P x

/-- The hypotheses of Theorem 6 with the standing assumption of §3.2: `P` is a Markov chain on a
state space of size `n ≥ 2`, ergodic, with stationary distribution `π`, and reversible (R2). -/
structure ChainHyps (P : Matrix X X ℝ) (π : X → ℝ) : Prop where
  stochastic : P ∈ rowStochastic ℝ X
  ergodic : MARKOV.IsErgodic P
  stationary : MARKOV.IsStationary π P
  reversible : MARKOV.IsReversible π P
  two_le : 2 ≤ Fintype.card X

end Chain

/-! ## The claims -/

/-- **MNRS p. 9** (before Theorem 5): `|π⟩` is a unit vector fixed by `W(P)`; the eigenvectors of
`W(P)` in `A + B` for the eigenvalue `1` are exactly its multiples ("`|π⟩` is the unique eigenvector
of the unitary operator `W(P)` in `A + B` with eigenvalue 1"); and the phase gap is in `(0, π]`
("the remaining eigenvalues in `A + B` are bounded away from 1"; item SZEGEDYSPEC's `MarkovWalk`
places them at angular distance at least `Δ(P)` from `1`). -/
def UniqueFixed : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ), ChainHyps P π →
    ‖statState P π‖ = 1 ∧ SZEGEDYDETECT.mu P (statState P π) = statState P π ∧
    SZEGEDYSPEC.eigOn (walkA P) (walkB P) 1 = Submodule.span ℂ {statState P π} ∧
    0 < phaseGap P ∧ phaseGap P ≤ Real.pi

/-- **The number of estimate qubits** (Theorem 6: "`s ∈ log₂(1/Δ(P)) + O(1)`"; proof:
`s = ⌈log₂(2π/Δ(P))⌉`): for every `Δ ∈ (0, π]`, `sBits Δ` satisfies `2^s Δ ≥ 2π`, and
`log₂(1/Δ) ≤ s ≤ log₂(1/Δ) + 4`. -/
def EstimateBits : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ Real.pi →
    2 * Real.pi ≤ 2 ^ sBits Δ * Δ ∧ Real.logb 2 (1 / Δ) ≤ sBits Δ ∧
      (sBits Δ : ℝ) ≤ Real.logb 2 (1 / Δ) + 4

/-- **MNRS Theorem 6, properties 2 and 3.** For every `k`, every `s` with `2^s Δ(P) ≥ 2π`, every
encoding of the walk register in `q` qubits and every box `U` that is `W(P)` on it, the program
`approxRefl k s q` (fixed before the chain and the box) satisfies
2. `R(P)|0^{ks}⟩|π⟩ = |0^{ks}⟩|π⟩`;
3. `‖(R(P) + I)|0^{ks}⟩|ψ⟩‖ ≤ 2^{1−k} ‖ψ‖` for every `ψ ∈ A + B` orthogonal to `|π⟩`.
The estimate registers come first (MNRS write `|π⟩|0^{ks}⟩`). -/
def Theorem6 : Prop :=
  ∀ (k s q : ℕ) (X : Type) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ),
    ChainHyps P π → 2 * Real.pi ≤ 2 ^ s * phaseGap P →
    ∀ (enc : X × X ↪ Qubits q) (U : Op q), IsReflBox (SZEGEDYDETECT.mu P) enc U →
      act (Program.eval (fun _ => U) (approxRefl k s q))
          (tensor (ket 0) (encode enc (statState P π))) =
        tensor (ket 0) (encode enc (statState P π)) ∧
      ∀ v ∈ spanOf (walkA P) ⊔ spanOf (walkB P), ⟪statState P π, v⟫_ℂ = 0 →
        ‖act (Program.eval (fun _ => U) (approxRefl k s q) + 1) (tensor (ket 0) (encode enc v))‖ ≤
          2 / 2 ^ k * ‖v‖

/-- **MNRS Theorem 6, property 1, the calls**, counted from the program: `k(2^s − 1)` calls of
controlled `W(P)`, `k(2^s − 1)` of controlled `W(P)†` and no other call, so at most `k 2^{s+1}`
("makes at most `k 2^{s+1}` calls to the controlled quantum walk `c-W(P)` and its inverse
`c-W(P)†`"). -/
def Calls : Prop :=
  ∀ k s q : ℕ,
    Program.calls () Call.ctrl (approxRefl k s q) = k * (2 ^ s - 1) ∧
    Program.calls () Call.ctrlInv (approxRefl k s q) = k * (2 ^ s - 1) ∧
    Program.calls () Call.fwd (approxRefl k s q) = 0 ∧
    Program.calls () Call.inv (approxRefl k s q) = 0 ∧
    Program.queries (approxRefl k s q) = 2 * k * (2 ^ s - 1) ∧
    Program.queries (approxRefl k s q) ≤ k * 2 ^ (s + 1)

/-- **MNRS Theorem 6, the register**: "`R(P)` acts on `2⌈log₂ n⌉ + ks` qubits". The walk register
`ℂ^{X×X}` of a chain on `n` states has an encoding in `2⌈log₂ n⌉` qubits; `approxRefl k s q` acts on
`k s + q` qubits by its type. -/
def Register : Prop :=
  ∀ (X : Type) [Fintype X], Nonempty (X × X ↪ Qubits (2 * Nat.clog 2 (Fintype.card X)))

/-- **The statement of item APPROXREFL**: MNRS's uniqueness of `|π⟩` (p. 9), the choice of `s`,
Theorem 6's properties 2 and 3, its calls, and its register. -/
def Statement : Prop :=
  UniqueFixed ∧ EstimateBits ∧ Theorem6 ∧ Calls ∧ Register

end

end QCertBench.APPROXREFL
