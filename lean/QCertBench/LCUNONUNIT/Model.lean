import QCertBench.LCUEXACT.Model
import QCertBench.AAUNK.Statement

/-!
# LCUNONUNIT: the non-unitary LCU lemma with amplification (definitions)

Item `LCUNONUNIT` (`items/LCUNONUNIT/ITEM.md`), library block `lcunonunit` (family CKS), using the
blocks `lcuexact` (item `LCUEXACT`) and `aa` (items `AA` and `AAUNK`). This file only defines; it
states and proves nothing. `QCertBench.LCUNONUNIT.Statement` states the item's claims.

## Source

A. M. Childs, R. Kothari, R. D. Somma, *Quantum algorithm for systems of linear equations with
exponentially improved dependence on precision*, SIAM J. Comput. 46 (2017), arXiv:1511.02306v2
(library source `CKS`, registry key `arxiv:1511.02306`), §2.1, pp. 6–8. The statements are quoted
in `QCertBench.LCUNONUNIT.Statement`. Formulas checked on rendered pages on 2026-11-14.

## Model (each point is a reading choice listed in `items/LCUNONUNIT/ITEM.md`)

* **Registers.** The index register (`m` qubits) comes first, then the `t` ancilla qubits of the
  blocks, then the `s` system qubits: `m + (t + s)` wires. The `K` terms carry the labels `x` with
  `toNat x < K` (`K ≤ 2^m`), as in item `LCUEXACT` (`prepState`, `select`).
* **`U`** is any operator that acts as `∑_i |i⟩⟨i| ⊗ U_i` on the used labels (`IsSelectOn`); CKS
  leave the other labels open. **`V`** is any operator with `V|0^m⟩ = prepState m α`, and
  `W = V†UV` is item `LCUEXACT`'s `lcuOp V U` (`V` on the index register).
* **Blocks** (CKS Eq. (5)): `IsBlockOf U_i T_i`, for every vector `φ`.
* **The algorithm** of Lemma 7 is BHMT's QSearch (item `AAUNK`, BHMT Theorem 3, which the proof
  cites) with `𝒜 = W(I ⊗ P_B)` and the good labels those whose `m + t` flag wires are `0`
  (`flagsZero`). Its black boxes are `P_B` (on the system wires), `U` (on all wires) and `V` (on
  the index wires), each with inverse access and no controlled access (`access`). `S_χ` and `S₀`
  are elementary gates (item `AA`'s `zeroRefl` and `negOne`). The programs it runs are
  `attemptProg m t s j = Q^j 𝒜` (`j = 0` for QSearch's step 3), written out call by call.
* **A run** is item `AAUNK`'s `IsRun` for this `𝒜` and `flagsZero`. Its outcomes are labels of all
  wires; QSearch here uses only their flag part, whose law is that of measuring the flag wires
  alone (the statement's `FlagLaw`). `outputState` is the state left by measuring the flag wires of
  the stopping attempt with outcome `0` (item `CIRCUIT`'s `post`).
* **Cost.** `uses b P` counts the calls of box `b` and of its inverse in the program `P`;
  `totalUses b` sums them over the programs a run executes, as item `AAUNK`'s `cost` does for `𝒜`
  and `𝒜⁻¹`. Gates are not counted.
-/

namespace QCertBench.LCUNONUNIT

open QCertBench.CIRCUIT QCertBench.Query QCertBench.LCUEXACT Matrix
open scoped ENNReal

universe u

noncomputable section

/-! ## Lemmas 6 and 7: `U`, the blocks, the wires -/

/-- `U` acts as `∑_i |i⟩⟨i| ⊗ U_i` on the used labels (CKS (4), (6)): `U(|x⟩ ⊗ φ) = |x⟩ ⊗ U_i φ`
for every label `x` with `toNat x = i < K`. What `U` does on the other labels is not fixed. -/
def IsSelectOn {K m s : ℕ} (U : Op (m + s)) (Us : Fin K → Op s) : Prop :=
  ∀ (x : Qubits m) (h : toNat x < K) (φ : State s),
    act U (tensor (ket x) φ) = tensor (ket x) (act (Us ⟨toNat x, h⟩) φ)

/-- **CKS Eq. (5)**: `T` is a block of `U_i`: `U_i|0^t⟩|φ⟩ = |0^t⟩T|φ⟩ + |Φ_i^⊥⟩` with
`(|0^t⟩⟨0^t| ⊗ 1)|Φ_i^⊥⟩ = 0`, for every `φ`. -/
def IsBlockOf {t s : ℕ} (Ui : Op (t + s)) (T : Op s) : Prop :=
  ∀ φ : State s, ∃ Φ : State (t + s),
    act Ui (tensor (ket 0) φ) = tensor (ket 0) (act T φ) + Φ ∧
      measProj (Fin.castAddEmb s) (0 : Qubits t) Φ = 0

/-- The flag wires: the first `m + t` wires (index and ancilla) of `m + (t + s)`. -/
def flagWires (m t s : ℕ) : Fin (m + t) ↪ Fin (m + (t + s)) :=
  Fin.castLEEmb (by omega)

/-- The index wires: the first `m` wires. -/
def idxWires (m t s : ℕ) : Fin m ↪ Fin (m + (t + s)) :=
  Fin.castAddEmb (t + s)

/-- The system wires: the last `s` wires. -/
def sysWires (m t s : ℕ) : Fin s ↪ Fin (m + (t + s)) :=
  (Fin.natAddEmb t).trans (Fin.natAddEmb m)

/-- QSearch's `χ`: a label of all wires is good when its flag wires are all `0`. -/
def flagsZero (m t s : ℕ) (z : Qubits (m + (t + s))) : Fin 2 :=
  if z ∘ flagWires m t s = 0 then 1 else 0

/-! ## The black boxes and the programs -/

/-- The black boxes of Lemma 7: the preparation `P_B` of `|b⟩`, `U` and `V`. -/
inductive Box
  /-- `P_B`, on the system wires. -/
  | PB
  /-- `U`, on all wires. -/
  | U
  /-- `V`, on the index wires. -/
  | V
  deriving DecidableEq

/-- The sizes of the boxes. -/
def size (m t s : ℕ) : Box → ℕ
  | .PB => s
  | .U => m + (t + s)
  | .V => m

/-- Every box may be called and inverted; none may be controlled. -/
def access : Box → Access :=
  fun _ => ⟨true, false⟩

/-- The boxes' operators. -/
def oracles {m t s : ℕ} (PB : Op s) (U : Op (m + (t + s))) (V : Op m) :
    ∀ i, Op (size m t s i)
  | .PB => PB
  | .U => U
  | .V => V

/-- Programs on the `m + (t + s)` wires that call `P_B`, `U` and `V`. -/
abbrev LCUProgram (m t s : ℕ) : Type :=
  Program Box (size m t s) access (m + (t + s))

/-- Call `P_B` on the system wires. -/
def callPB (m t s : ℕ) : Instr (QSym Box (size m t s) access) (m + (t + s)) :=
  ⟨Sum.inr ⟨.PB, .fwd⟩, sysWires m t s⟩

/-- Call `P_B†` on the system wires. -/
def callPBinv (m t s : ℕ) : Instr (QSym Box (size m t s) access) (m + (t + s)) :=
  ⟨Sum.inr ⟨.PB, .inv rfl⟩, sysWires m t s⟩

/-- Call `U` on all wires. -/
def callU (m t s : ℕ) : Instr (QSym Box (size m t s) access) (m + (t + s)) :=
  ⟨Sum.inr ⟨.U, .fwd⟩, Function.Embedding.refl _⟩

/-- Call `U†` on all wires. -/
def callUinv (m t s : ℕ) : Instr (QSym Box (size m t s) access) (m + (t + s)) :=
  ⟨Sum.inr ⟨.U, .inv rfl⟩, Function.Embedding.refl _⟩

/-- Call `V` on the index wires. -/
def callV (m t s : ℕ) : Instr (QSym Box (size m t s) access) (m + (t + s)) :=
  ⟨Sum.inr ⟨.V, .fwd⟩, idxWires m t s⟩

/-- Call `V†` on the index wires. -/
def callVinv (m t s : ℕ) : Instr (QSym Box (size m t s) access) (m + (t + s)) :=
  ⟨Sum.inr ⟨.V, .inv rfl⟩, idxWires m t s⟩

/-- `𝒜 = W(I ⊗ P_B) = V†UV(I ⊗ P_B)`, in time order: `P_B`, `V`, `U`, `V†`. -/
def progA (m t s : ℕ) : LCUProgram m t s :=
  [callPB m t s, callV m t s, callU m t s, callVinv m t s]

/-- `𝒜⁻¹ = (I ⊗ P_B†)V†U†V`, in time order: `V`, `U†`, `V†`, `P_B†`. -/
def progAinv (m t s : ℕ) : LCUProgram m t s :=
  [callV m t s, callUinv m t s, callVinv m t s, callPBinv m t s]

/-- `S_χ = I − 2|0^{m+t}⟩⟨0^{m+t}| ⊗ I` from elementary gates: item `AA`'s `zeroRefl` on the flag
wires (`2|0⟩⟨0| − I` there), then item `AA`'s `negOne` (`−I`) on wire `0`; the second part is
empty when the register has no wire. -/
def chiCircuit (m t s : ℕ) : Circuit Gate (m + (t + s)) :=
  Circuit.mapWires (flagWires m t s) (AA.zeroRefl (m + t)) ++
    if h : 0 < m + (t + s) then Circuit.mapWires (AA.wire ⟨0, h⟩) (AA.negOne 0) else []

/-- One round of BHMT's `Q = −𝒜 S₀ 𝒜⁻¹ S_χ`, in time order (item `AA`'s `iterProg`): `S_χ`,
`𝒜⁻¹`, `−S₀ = 2|0⟩⟨0| − I` on all wires, `𝒜`. -/
def iterProg (m t s : ℕ) : LCUProgram m t s :=
  Program.ofCircuit (chiCircuit m t s) ++ progAinv m t s ++
    Program.ofCircuit (AA.zeroRefl (m + (t + s))) ++ progA m t s

/-- `Q^j 𝒜`: `𝒜`, then `j` rounds of `Q` (item `AA`'s `aaProgram`). QSearch's step 3 runs it with
`j = 0`, and steps 4–6 with step 5's `j`. -/
def attemptProg (m t s j : ℕ) : LCUProgram m t s :=
  progA m t s ++ (List.replicate j (iterProg m t s)).flatten

/-- The calls of box `b` and of its inverse in a program. -/
def uses {m t s : ℕ} (b : Box) (P : LCUProgram m t s) : ℕ :=
  P.calls b Call.fwd + P.calls b Call.inv

/-! ## What a run of QSearch does -/

section Run

variable {m t s : ℕ} {Ω : Type u} (rounds : ℕ → Ω → AAUNK.Round (m + (t + s)))

open Classical in
/-- The attempt `j` that stops the run: in the first round that stops it (item `AAUNK`'s
`stopEvent`), `0` if step 3's outcome is good and step 5's `j` otherwise; `none` if no round
stops the run. -/
def stopAttempt (ω : Ω) : Option ℕ :=
  if h : ∃ l, ω ∈ AAUNK.stopEvent (flagsZero m t s) rounds l then
    let r := rounds (Nat.find h) ω
    if flagsZero m t s r.1 = 1 then some 0 else some r.2.1
  else none

/-- The state the run leaves: measuring the flag wires of the stopping attempt `Q^j 𝒜|0⟩` with
outcome `0` leaves item `CIRCUIT`'s `post`; `none` if no round stops the run. -/
def outputState (PB : Op s) (U : Op (m + (t + s))) (V : Op m) (ω : Ω) :
    Option (State (m + (t + s))) :=
  (stopAttempt rounds ω).map fun j =>
    post (measProj (flagWires m t s))
      ((attemptProg m t s j).run (oracles PB U V) (ket 0)) (0 : Qubits (m + t))

/-- The calls of box `b` (and of its inverse) in a round with outcome `r`: step 3's program, and,
if its outcome is bad, the program of steps 4–6 (item `AAUNK`'s `roundCost`). -/
def roundUses (b : Box) (r : AAUNK.Round (m + (t + s))) : ℕ :=
  uses b (attemptProg m t s 0) +
    if flagsZero m t s r.1 = 1 then 0 else uses b (attemptProg m t s r.2.1)

/-- The calls of box `b` (and of its inverse) in a run: the rounds it executes, those before
`haltRound` (item `AAUNK`'s `cost`); `∞` if the run never stops and `b` is called. -/
def totalUses (b : Box) (ω : Ω) : ℝ≥0∞ :=
  ∑' l : ℕ, if (l : ℕ∞) < AAUNK.haltRound (flagsZero m t s) rounds ω then
    (roundUses b (rounds l ω) : ℝ≥0∞) else 0

end Run

end

end QCertBench.LCUNONUNIT
