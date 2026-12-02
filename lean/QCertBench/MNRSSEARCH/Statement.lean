import QCertBench.APPROXREFL.Statement
import QCertBench.AE.Defs
import QCertBench.MARKOV.Statement

/-!
# MNRSSEARCH: search via quantum walk (MNRS Theorem 7, with Proposition 2), statement

Item `MNRSSEARCH` (`items/MNRSSEARCH/ITEM.md`), library block `mnrssearch` (the target of family
MNRS). This file states; it proves nothing. `QCertBench.MNRSSEARCH.Main` states
`statement : Statement`.

## Source

F. Magniez, A. Nayak, J. Roland, M. Santha, *Search via quantum walk*, arXiv:quant-ph/0608026v4
(library source `MNRS07`): the cost model of §1.2–1.3 (pp. 3–4: set-up, update and checking costs
`S`, `U`, `C`); **Proposition 2** and its proof (p. 7: `W(P)_d` at cost `4U`); §3.1 (p. 8: `|π⟩`,
preparing `|π⟩_d` costs `S + U`); **Quantum Search(P, ε)** and **Theorem 7** with its proof
(pp. 10–11, including "the controlled quantum walk … can be implemented with four update
operations" and `Δ(P) ≥ 2√δ`). Formulas checked on rendered pages.

The block names **Theorem 3** (p. 5, cost `S + (1/√ε)((1/√δ)U + C)`). Its proof (§4, p. 17) applies
Lemma 2, whose hypothesis 3 asks `‖(R(β) + Id)|ψ⟩|0⟩‖ ≤ β` for every `|ψ⟩ ⊥ |π⟩` in `ℂ^{X×X}`;
Theorem 6 gives it on `A + B` only, `R(P)` fixes `(A + B)^⊥`, and `−ref(M)` leaves `A + B`. So the
printed proof is incomplete (issue MNRSSEARCH-1) and Theorem 3 is not claimed here (R1). Theorem 7,
the same search with a factor `log(1/√ε)` on `U`, has a complete proof: its hybrid argument applies
`R(P)` only to states of `A + B`.

## Model (each point is a reading choice in `ITEM.md`)

* **The chain** (R2): item MARKOV's `ChainHyps P π δ ε M`: a row-stochastic, ergodic chain with
  stationary distribution `π`, reversible, eigenvalue gap at least `δ > 0`, and `0 < ε ≤ 1` a lower
  bound on `p_M = ∑_{x ∈ M} π_x` whenever `M` is non-empty.
* **The registers** (R3). A state `x` is stored in `r` qubits by an injection `e : X ↪ Qubits r`
  (MNRS's `|x⟩_d`); the walk register `ℂ^{X×X}` uses `r + r` qubits, `|x⟩_d|y⟩_d` with code
  `e x ++ e y` (`pairEnc e`). MNRS's `0̄ ∈ X` is a state `x₀` whose code is `0` ("`|0̄⟩_d = |0̄, 0̄⟩`
  by definition").
* **The boxes** (R3; AGENTS.md rule 3). The program may call four black boxes of item AA's query
  model on the walk register: the set-up (MNRS's `S`), the two updates (`U`, with inverse access:
  "any of the unitary transformations … and their inverses"), and the check (`C`, the phase flip of
  the marked states). No box is granted controlled access. `IsBoxes` states what each box does:
  * set-up: `|0̄⟩_d|0̄⟩_d ↦ ∑_x √π_x |x⟩_d|0̄⟩_d`;
  * update A: `|x⟩_d|0̄⟩_d ↦ |x⟩_d|p_x⟩_d` (item SZEGEDYSPEC's `walkA`), update B:
    `|0̄⟩_d|y⟩_d ↦ |p*_y⟩_d|y⟩_d` (`walkB`; `p* = p` for a reversible chain); both are unitaries that
    map the encoded walk space into itself (MNRS define them on `H_d`), with any action on unused
    codes;
  * check: `|x⟩_d|y⟩_d ↦ −|x⟩_d|y⟩_d` if `x ∈ M`, else unchanged (`markFlip`, BACKTRACK's
    `IsReflBox`).
  Elementary gates are free: MNRS do not count them ("Some operations of the algorithms not entering
  into these costs are not taken into account", p. 4).
* **Proposition 2** (R4). `W(P) = ref(B)·ref(A)` is built from four update calls and `ref(|0̄⟩)`
  on one half of the register (`walkProg`, item AA's `zeroRefl`); controlled `W` is the same with
  `ref(|0̄⟩)` controlled (`ctrlWalkProg`, item AE's `ctrlZeroRefl`; MNRS p. 11). `inline` replaces
  every call of the walk box in item APPROXREFL's `R(P)` by these programs.
* **The algorithm** (R5): Quantum Search(P, ε) as printed. Step 1: five rounds, each a set-up call on
  `|0⟩`, the first register observed, a classical test of `x ∈ M`. Step 2: `T` uniform on
  `{0, …, ⌊1/√ε⌋}` (`tCount`), `k = ⌈log₂ T⌉ + 5` (`kBits`, the constant `c = 5` of the proof), `s`
  item APPROXREFL's `sBits Δ(P)`. Steps 3–4: `searchProg T k s r` on `T·k·s + 2r` qubits (the `T`
  fresh ancilla blocks of `k s` qubits first, then the walk register): set-up and update A on the
  walk register, then for `i = 0, …, T − 1` the check and `R(P)` (`approxRefl k s (2r)`, inlined)
  on block `i` and the walk register. Step 5: the first register observed. Step 6: a classical test.
* **The output** (R6, R7). An output is always a marked state (one-sided error); `outputProb x` is
  the probability of output `x`, from the Born rule on the programs' states, averaged over `T`. The
  rest is "no marked element exists". "With high probability" is MNRS's "at least some universal
  constant" (p. 3); the constant is `1/8`.
* **The cost** (R6, R8). A run that stops in round `j` of step 1 makes `j + 1` set-up calls and
  `j + 1` classical tests; any other run makes five of each, the calls of `searchProg T k s r`, and
  one more test. Its cost is `S`·(set-up calls) `+ U`·(update calls, forward or inverse) `+ C`·(check
  calls and classical tests), counted from the programs. Every run, for every `T`, costs at most
  `K(S + (1/√ε)((1/√δ) log₂(2/√ε) U + C))`; `log₂(2/√ε) = 1 + log₂(1/√ε)` reads the printed
  `log(1/√ε)`, which vanishes at `ε = 1` while every iteration still calls the walk.
* **Order of choice** (R9): the constants `K`, `1/8`, `5` first; then `T`, `k`, `s`, `r` and the
  program; then the chain, `M`, the encoding and the boxes.
-/

namespace QCertBench.MNRSSEARCH

open QCertBench.CIRCUIT QCertBench.Query Matrix
open QCertBench.SZEGEDYSPEC (walkA walkB phaseGap)
open QCertBench.BACKTRACK (encode IsReflBox)
open scoped InnerProductSpace

noncomputable section

/-! ## The boxes -/

/-- MNRS's three operations (§1.3, p. 4) as black boxes: the set-up, the two updates, the check. -/
inductive Box
  | setup
  | updA
  | updB
  | check
  deriving DecidableEq

/-- Every box acts on the walk register of `r + r` qubits. -/
def size (r : ℕ) : Box → ℕ := fun _ => r + r

/-- The access granted (R3): the inverse of the updates ("and their inverses"), nothing else. -/
def access : Box → Access
  | .setup => ⟨false, false⟩
  | .updA => ⟨true, false⟩
  | .updB => ⟨true, false⟩
  | .check => ⟨false, false⟩

/-- Programs that call the four boxes. -/
abbrev MProgram (r n : ℕ) : Type := Program Box (size r) access n

/-- Their alphabet. -/
abbrev MSym (r : ℕ) : ℕ → Type := QSym Box (size r) access

/-- A call of box `b` on the wires `w`. -/
def call {r n : ℕ} (b : Box) (w : Fin (r + r) ↪ Fin n) : Instr (MSym r) n :=
  ⟨Sum.inr ⟨b, BoxSym.fwd⟩, w⟩

/-- A call of the inverse of update `A` on the wires `w`. -/
def callInvA {r n : ℕ} (w : Fin (r + r) ↪ Fin n) : Instr (MSym r) n :=
  ⟨Sum.inr ⟨.updA, BoxSym.inv rfl⟩, w⟩

/-- A call of the inverse of update `B` on the wires `w`. -/
def callInvB {r n : ℕ} (w : Fin (r + r) ↪ Fin n) : Instr (MSym r) n :=
  ⟨Sum.inr ⟨.updB, BoxSym.inv rfl⟩, w⟩

/-! ## The encoding and the boxes' hypotheses -/

section Chain

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The walk register: `|x⟩_d|y⟩_d` has the code `e x ++ e y`. -/
def pairEnc {r : ℕ} (e : X ↪ Qubits r) : X × X ↪ Qubits (r + r) :=
  ⟨fun p => Fin.append (e p.1) (e p.2), by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h1 : e a = e c := funext fun i => by
      simpa using congrFun h (Fin.castAdd r i)
    have h2 : e b = e d := funext fun i => by
      have h' := congrFun h (Fin.natAdd r i)
      simp only [Fin.append_right] at h'
      exact h'
    rw [e.injective h1, e.injective h2]⟩

/-- The set-up's output `∑_x √π_x |x⟩|0̄⟩` (§1.3, p. 4). -/
def setupState (π : X → ℝ) (x₀ : X) : EuclideanSpace ℂ (X × X) :=
  ∑ x, ((Real.sqrt (π x) : ℝ) : ℂ) • EuclideanSpace.single (x, x₀) (1 : ℂ)

/-- The check's action: the sign of `|x⟩|y⟩` changes when `x ∈ M` (§1.3, p. 4), MNRS's `−ref(M)`. -/
def markFlip (M : Finset X) (v : EuclideanSpace ℂ (X × X)) : EuclideanSpace ℂ (X × X) :=
  WithLp.toLp 2 fun p => if p.1 ∈ M then -v p else v p

/-- The two updates (§1.3, p. 4): unitaries that map the encoded walk space into itself, with
`|x⟩_d|0̄⟩_d ↦ |x⟩_d|p_x⟩_d` and `|0̄⟩_d|y⟩_d ↦ |p*_y⟩_d|y⟩_d` (R3). -/
structure IsUpdates (P : Matrix X X ℝ) {r : ℕ} (e : X ↪ Qubits r) (x₀ : X) (VA VB : Op (r + r)) :
    Prop where
  unitaryA : VA ∈ unitaryGroup (Qubits (r + r)) ℂ
  walkSpaceA : ∀ v, ∃ w, act VA (encode (pairEnc e) v) = encode (pairEnc e) w
  mapsA : ∀ x, act VA (ket (pairEnc e (x, x₀))) = encode (pairEnc e) (walkA P x)
  unitaryB : VB ∈ unitaryGroup (Qubits (r + r)) ℂ
  walkSpaceB : ∀ v, ∃ w, act VB (encode (pairEnc e) v) = encode (pairEnc e) w
  mapsB : ∀ y, act VB (ket (pairEnc e (x₀, y))) = encode (pairEnc e) (walkB P y)

/-- The four boxes (R3): the set-up is a unitary with `|0̄⟩_d|0̄⟩_d ↦ ∑_x √π_x|x⟩_d|0̄⟩_d`, the
updates are `IsUpdates`, and the check is the phase flip of the marked states on the encoded walk
space (any action on unused codes). -/
structure IsBoxes (P : Matrix X X ℝ) (π : X → ℝ) (M : Finset X) {r : ℕ} (e : X ↪ Qubits r)
    (x₀ : X) (U : ∀ b : Box, Op (size r b)) : Prop where
  setupUnitary : U .setup ∈ unitaryGroup (Qubits (r + r)) ℂ
  setupMaps : act (U .setup) (ket (pairEnc e (x₀, x₀))) = encode (pairEnc e) (setupState π x₀)
  updates : IsUpdates P e x₀ (U .updA) (U .updB)
  check : IsReflBox (markFlip M) (pairEnc e) (U .check)

end Chain

/-! ## Proposition 2: the walk from four updates -/

/-- The wires of a gate on `j` qubits, with a control added in front on wire `0`. -/
def ctrlWires {j n : ℕ} (w : Fin j ↪ Fin n) : Fin (1 + j) ↪ Fin (1 + n) where
  toFun := Fin.append (fun _ : Fin 1 => Fin.castAdd n 0) (fun i => Fin.natAdd 1 (w i))
  inj' := by
    intro a b
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) b <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro h
    · rw [Subsingleton.elim i i']
    · exact absurd (congrArg Fin.val h) (by simp; omega)
    · exact absurd (congrArg Fin.val h) (by simp)
    · have h2 : (w i : ℕ) = w i' := by simpa [Nat.add_left_cancel_iff] using congrArg Fin.val h
      rw [w.injective (Fin.ext h2)]

/-- **`W(P)` from four updates** (MNRS Proposition 2, p. 7), on the walk register, in time order:
`ref(A) = V_A (I ⊗ ref(|0̄⟩)) V_A†` ("mapping states `|x⟩|p_x⟩` to `|x⟩|0̄⟩`, applying `ref(|0̄⟩)` on
the second register, and inverting the first transformation"), then `ref(B)` the same way with
update `B` and the first register. `ref(|0̄⟩) = 2|0⟩⟨0| − I` is item AA's `zeroRefl`. -/
def walkProg (r : ℕ) : MProgram r (r + r) :=
  [callInvA (Function.Embedding.refl _)] ++
    Program.ofCircuit (Circuit.mapWires (Fin.natAddEmb r) (AA.zeroRefl r)) ++
    [call .updA (Function.Embedding.refl _), callInvB (Function.Embedding.refl _)] ++
    Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb r) (AA.zeroRefl r)) ++
    [call .updB (Function.Embedding.refl _)]

/-- `W(P)† = ref(A)·ref(B)`: the same steps with `ref(B)` first. -/
def walkInvProg (r : ℕ) : MProgram r (r + r) :=
  [callInvB (Function.Embedding.refl _)] ++
    Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb r) (AA.zeroRefl r)) ++
    [call .updB (Function.Embedding.refl _), callInvA (Function.Embedding.refl _)] ++
    Program.ofCircuit (Circuit.mapWires (Fin.natAddEmb r) (AA.zeroRefl r)) ++
    [call .updA (Function.Embedding.refl _)]

/-- **Controlled `W(P)`** (MNRS p. 11: "the implementation of `W(P)`, described in the proof of
Proposition 2 works also for the controlled quantum walk if we replace `ref(|0̄⟩_d)` by the
controlled operator `c-ref(|0̄⟩_d)`"), control on wire `0`, the walk register on wires
`1, …, 2r`. Controlled `ref(|0̄⟩)` is item AE's `ctrlZeroRefl`. -/
def ctrlWalkProg (r : ℕ) : MProgram r (1 + (r + r)) :=
  [callInvA (Fin.natAddEmb 1)] ++
    Program.ofCircuit (Circuit.mapWires (ctrlWires (Fin.natAddEmb r)) (AE.ctrlZeroRefl r)) ++
    [call .updA (Fin.natAddEmb 1), callInvB (Fin.natAddEmb 1)] ++
    Program.ofCircuit (Circuit.mapWires (ctrlWires (Fin.castAddEmb r)) (AE.ctrlZeroRefl r)) ++
    [call .updB (Fin.natAddEmb 1)]

/-- Controlled `W(P)†`. -/
def ctrlWalkInvProg (r : ℕ) : MProgram r (1 + (r + r)) :=
  [callInvB (Fin.natAddEmb 1)] ++
    Program.ofCircuit (Circuit.mapWires (ctrlWires (Fin.castAddEmb r)) (AE.ctrlZeroRefl r)) ++
    [call .updB (Fin.natAddEmb 1), callInvA (Fin.natAddEmb 1)] ++
    Program.ofCircuit (Circuit.mapWires (ctrlWires (Fin.natAddEmb r)) (AE.ctrlZeroRefl r)) ++
    [call .updA (Fin.natAddEmb 1)]

/-- One call of the walk box, replaced by its implementation (R4). -/
def inlineBox {r n : ℕ} :
    {k : ℕ} → BoxSym (r + r) ⟨true, true⟩ k → (Fin k ↪ Fin n) → MProgram r n
  | _, .fwd, w => Circuit.mapWires w (walkProg r)
  | _, .inv _, w => Circuit.mapWires w (walkInvProg r)
  | _, .ctrl _, w => Circuit.mapWires w (ctrlWalkProg r)
  | _, .ctrlInv _ _, w => Circuit.mapWires w (ctrlWalkInvProg r)

/-- One symbol of a program over the walk box: a gate stays, a call is replaced. -/
def inlineSym {r n : ℕ} : {k : ℕ} → APPROXREFL.WSym (r + r) k → (Fin k ↪ Fin n) → MProgram r n
  | _, .inl g, w => [⟨Sum.inl g, w⟩]
  | _, .inr ⟨_, b⟩, w => inlineBox b w

/-- A program over item APPROXREFL's walk box, with every call replaced by its implementation
from the updates (R4). -/
def inline {r n : ℕ} (C : APPROXREFL.WProgram (r + r) n) : MProgram r n :=
  C.flatMap fun i => inlineSym i.gate i.wires

/-! ## Quantum Search(P, ε) -/

/-- `k ∈ log₂(T) + O(1)` (step 2): `k = ⌈log₂ T⌉ + 5`, the constant of the proof being `5`. -/
def kBits (T : ℕ) : ℕ := Nat.clog 2 T + 5

/-- The number of values of `T`, uniform on the integers of `[0, 1/√ε]` (step 2). -/
def tCount (ε : ℝ) : ℕ := ⌊1 / Real.sqrt ε⌋₊ + 1

/-- Step 3, "Prepare the initial state `|π⟩_d|0^{Tks}⟩`": one set-up call and one call of update `A`
on the walk register, the last `2r` of `a + 2r` wires (§3.1: "one set-up operation to prepare
`∑_x √π_x|x⟩_d|0̄⟩_d`, followed by one update operation"). -/
def prepare (r a : ℕ) : MProgram r (a + (r + r)) :=
  [call .setup (Fin.natAddEmb a), call .updA (Fin.natAddEmb a)]

/-- Iteration `i` of step 4: (a) the phase flip of the marked states, one call of the check;
(b) `R(P)_d` of Theorem 6 (`approxRefl k s (2r)` with the walk calls inlined) on the fresh ancilla
block `i` (item APPROXREFL's `copyWires`) and the walk register. -/
def iteration (T k s r : ℕ) (i : Fin T) : MProgram r (T * (k * s) + (r + r)) :=
  call .check (Fin.natAddEmb (T * (k * s))) ::
    Circuit.mapWires (APPROXREFL.copyWires T (k * s) (r + r) i)
      (inline (APPROXREFL.approxRefl k s (r + r)))

/-- **Steps 3–4 of Quantum Search(P, ε)** for given `T`, `k`, `s`: the preparation, then `T`
iterations. -/
def searchProg (T k s r : ℕ) : MProgram r (T * (k * s) + (r + r)) :=
  prepare r (T * (k * s)) ++ (List.finRange T).flatMap (iteration T k s r)

/-- The first register of the walk register, the wires observed in step 5. -/
def xWires (a r : ℕ) : Fin r ↪ Fin (a + (r + r)) :=
  (Fin.castAddEmb r).trans (Fin.natAddEmb a)

/-! ## Probabilities -/

section Prob

variable {r : ℕ} (U : ∀ b : Box, Op (size r b))

/-- Step 1, one round: the probability that observing the first register after the set-up call on
`|0⟩` gives the code `a`. -/
def sampleProb (a : Qubits r) : ℝ :=
  ‖measProj (Fin.castAddEmb r) a (act (U .setup) (ket 0))‖ ^ 2

/-- The state after steps 3–4 for `T`, from `|0⟩` on all wires. -/
def finalState (s T : ℕ) : State (T * (kBits T * s) + (r + r)) :=
  act (Program.eval U (searchProg T (kBits T) s r)) (ket 0)

/-- Step 5: the probability that observing the first register gives the code `a`. -/
def observeProb (s T : ℕ) (a : Qubits r) : ℝ :=
  ‖measProj (xWires (T * (kBits T * s)) r) a (finalState U s T)‖ ^ 2

/-- Step 5, averaged over `T` uniform on `{0, …, tCount ε − 1}`. -/
def avgObserveProb (s : ℕ) (ε : ℝ) (a : Qubits r) : ℝ :=
  ∑ T ∈ Finset.range (tCount ε), (1 / (tCount ε : ℝ)) * observeProb U s T a

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The probability that a round of step 1 does not stop: the observed code is not that of a
marked state. -/
def roundFail (e : X ↪ Qubits r) (M : Finset X) : ℝ :=
  1 - ∑ y ∈ M, sampleProb U (e y)

/-- **The probability that Quantum Search(P, ε) outputs `x`** (R7): a marked `x` is output in
round `j` of step 1 after `j` failed rounds, or in step 6 after five failed rounds; an unmarked `x`
is never output. -/
def outputProb (e : X ↪ Qubits r) (M : Finset X) (s : ℕ) (ε : ℝ) (x : X) : ℝ :=
  if x ∈ M then
    (∑ j ∈ Finset.range 5, roundFail U e M ^ j) * sampleProb U (e x) +
      roundFail U e M ^ 5 * avgObserveProb U s ε (e x)
  else 0

end Prob

/-! ## Costs -/

section Cost

variable {r n : ℕ}

/-- The set-up calls of a program. -/
def setups (C : MProgram r n) : ℕ := Program.calls Box.setup Call.fwd C

/-- The update calls of a program, either update, forward or inverse. -/
def updates (C : MProgram r n) : ℕ :=
  Program.calls Box.updA Call.fwd C + Program.calls Box.updA Call.inv C +
    Program.calls Box.updB Call.fwd C + Program.calls Box.updB Call.inv C

/-- The check calls of a program. -/
def checks (C : MProgram r n) : ℕ := Program.calls Box.check Call.fwd C

/-- **The cost of a run** (R8): a run that stops in round `j` of step 1 (`some j`) made `j + 1`
set-up calls and `j + 1` classical tests; any other run (`none`) made five of each, then the calls of
`searchProg T k s r`, then one more test. A classical test costs `C`. -/
def runCost (S U C : ℝ) (s r : ℕ) : Option (Fin 5) → ℕ → ℝ
  | some j, _ => ((j : ℕ) + 1 : ℝ) * (S + C)
  | none, T =>
    5 * (S + C) + S * setups (searchProg T (kBits T) s r) +
      U * updates (searchProg T (kBits T) s r) + C * (checks (searchProg T (kBits T) s r) + 1)

end Cost

/-! ## The ideal states -/

section Ideal

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `ref(u) = 2|u⟩⟨u| − I`. -/
def reflAbout (u v : EuclideanSpace ℂ (X × X)) : EuclideanSpace ℂ (X × X) :=
  (2 * ⟪u, v⟫_ℂ) • u - v

/-- One ideal iteration: `−ref(M)` then the exact `ref(π)` (MNRS's Grover iteration
`ref(π)·ref(μ^⊥)`, p. 10; on `S` the two first reflections agree). -/
def groverStep (P : Matrix X X ℝ) (π : X → ℝ) (M : Finset X) (v : EuclideanSpace ℂ (X × X)) :
    EuclideanSpace ℂ (X × X) :=
  reflAbout (APPROXREFL.statState P π) (markFlip M v)

/-- MNRS's `|φ_T⟩` (p. 11): `T` ideal iterations applied to `|π⟩`. -/
def idealState (P : Matrix X X ℝ) (π : X → ℝ) (M : Finset X) (T : ℕ) :
    EuclideanSpace ℂ (X × X) :=
  (groverStep P π M)^[T] (APPROXREFL.statState P π)

/-- The weight of the marked states `x ∈ M` in a state of the walk register. -/
def markedWeight (M : Finset X) (v : EuclideanSpace ℂ (X × X)) : ℝ :=
  ∑ p : X × X, if p.1 ∈ M then ‖v p‖ ^ 2 else 0

end Ideal

/-! ## The claims -/

/-- **MNRS Proposition 2** (p. 7) **with the controlled walk** (p. 11): for a stochastic `P` and
updates as in `IsUpdates`, `walkProg` is `W(P)` on the encoded walk register (a unitary that is a
walk box of item APPROXREFL), `walkInvProg` is its inverse, `ctrlWalkProg` and `ctrlWalkInvProg`
are controlled `W(P)` and controlled `W(P)†`; each makes four update calls ("cost `4U`") and no
other call. -/
def Prop2 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ), P ∈ rowStochastic ℝ X →
    ∀ (r : ℕ) (e : X ↪ Qubits r) (x₀ : X), e x₀ = 0 →
    ∀ U : ∀ b : Box, Op (size r b), IsUpdates P e x₀ (U .updA) (U .updB) →
      IsReflBox (SZEGEDYDETECT.mu P) (pairEnc e) (Program.eval U (walkProg r)) ∧
      Program.eval U (walkInvProg r) = (Program.eval U (walkProg r))ᴴ ∧
      Program.eval U (ctrlWalkProg r) = controlled (Program.eval U (walkProg r)) ∧
      Program.eval U (ctrlWalkInvProg r) = controlled (Program.eval U (walkProg r))ᴴ ∧
      updates (walkProg r) = 4 ∧ updates (walkInvProg r) = 4 ∧
      updates (ctrlWalkProg r) = 4 ∧ updates (ctrlWalkInvProg r) = 4 ∧
      Program.queries (walkProg r) = 4 ∧ Program.queries (walkInvProg r) = 4 ∧
      Program.queries (ctrlWalkProg r) = 4 ∧ Program.queries (ctrlWalkInvProg r) = 4

/-- **The calls of steps 3–4**, counted from `searchProg`: one set-up call, `1 + 8Tk(2^s − 1)`
update calls (the preparation, and `k(2^s − 1)` controlled `W` and as many controlled `W†` in each
`R(P)`, each four updates), `T` check calls, and no other call. -/
def Calls : Prop :=
  ∀ T k s r : ℕ,
    setups (searchProg T k s r) = 1 ∧
    updates (searchProg T k s r) = 1 + 8 * T * (k * (2 ^ s - 1)) ∧
    checks (searchProg T k s r) = T ∧
    Program.queries (searchProg T k s r) = setups (searchProg T k s r) +
      updates (searchProg T k s r) + checks (searchProg T k s r)

/-- **The hybrid argument** (MNRS p. 11: "We show by induction on `i`, that
`‖|ψ_i⟩ − |φ_i⟩‖ ≤ i2^{1−k}`"): for a chain as in Theorem 6 (item APPROXREFL's `ChainHyps`),
boxes as in `IsBoxes`, and `2^s Δ(P) ≥ 2π`, the state after steps 3–4 is within `T·2^{1−k}` of the
ideal state `|0^{Tks}⟩|φ_T⟩`. -/
def Hybrid : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ) (M : Finset X),
    APPROXREFL.ChainHyps P π →
    ∀ (r : ℕ) (e : X ↪ Qubits r) (x₀ : X), e x₀ = 0 →
    ∀ U : ∀ b : Box, Op (size r b), IsBoxes P π M e x₀ U →
    ∀ T k s : ℕ, 2 * Real.pi ≤ 2 ^ s * phaseGap P →
      ‖act (Program.eval U (searchProg T k s r)) (ket 0) -
          tensor (ket 0) (encode (pairEnc e) (idealState P π M T))‖ ≤ T * (2 / 2 ^ k)

/-- **The ideal iterations rotate `|π⟩`** (MNRS p. 10, "a rotation by an angle of `2φ` within the
space `S`"): with `sin φ = √p_M`, the marked weight of `|φ_T⟩` is `sin²((2T + 1)φ)`. -/
def IdealRotation : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ) (M : Finset X),
    P ∈ rowStochastic ℝ X → MARKOV.IsStationary π P →
    ∀ T : ℕ, markedWeight M (idealState P π M T) =
      Real.sin ((2 * T + 1) * Real.arcsin (Real.sqrt (∑ x ∈ M, π x))) ^ 2

/-- **MNRS Theorem 7, correctness** (pp. 10–11): for every chain as in `ChainHyps`, every encoding
with `0̄` at code `0`, and every choice of the boxes, Quantum Search(P, ε) never outputs an unmarked
state, its output probabilities sum to at most `1` (the rest is "no marked element exists"), it
outputs nothing when `M` is empty, and it outputs a marked state with probability at least `1/8`
when `M` is non-empty. -/
def Theorem7 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ) (δ ε : ℝ)
    (M : Finset X), MARKOV.ChainHyps P π δ ε M →
    ∀ (r : ℕ) (e : X ↪ Qubits r) (x₀ : X), e x₀ = 0 →
    ∀ U : ∀ b : Box, Op (size r b), IsBoxes P π M e x₀ U →
      (∀ x, 0 ≤ outputProb U e M (APPROXREFL.sBits (phaseGap P)) ε x) ∧
      (∀ x, x ∉ M → outputProb U e M (APPROXREFL.sBits (phaseGap P)) ε x = 0) ∧
      ∑ x, outputProb U e M (APPROXREFL.sBits (phaseGap P)) ε x ≤ 1 ∧
      (M.Nonempty → 1 / 8 ≤ ∑ x ∈ M, outputProb U e M (APPROXREFL.sBits (phaseGap P)) ε x)

/-- **MNRS Theorem 7, cost** (p. 11): a constant `K`, fixed first, such that every run of Quantum
Search(P, ε), for every `T` in its range and every stopping point, costs at most
`K(S + (1/√ε)((1/√δ) log₂(2/√ε) U + C))`, counted from the programs (R8). -/
def Cost7 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ) (δ ε : ℝ)
      (M : Finset X), MARKOV.ChainHyps P π δ ε M →
      ∀ (r : ℕ) (S U C : ℝ), 0 ≤ S → 0 ≤ U → 0 ≤ C →
      ∀ (j : Option (Fin 5)) (T : ℕ), T < tCount ε →
        runCost S U C (APPROXREFL.sBits (phaseGap P)) r j T ≤
          K * (S + (1 / Real.sqrt ε) *
            ((1 / Real.sqrt δ) * Real.logb 2 (2 / Real.sqrt ε) * U + C))

/-- **The statement of item MNRSSEARCH**: MNRS Proposition 2 with the controlled walk, the calls of
Quantum Search(P, ε), the hybrid argument, the ideal rotation, and Theorem 7 (correctness and cost).
Theorem 3 is not claimed (MNRSSEARCH-1). -/
def Statement : Prop :=
  Prop2 ∧ Calls ∧ Hybrid ∧ IdealRotation ∧ Theorem7 ∧ Cost7

end

end QCertBench.MNRSSEARCH
