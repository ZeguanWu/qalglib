import QCertBench.MBU.Statement
import QCertBench.AA.Query

/-!
# QROM: unary iteration and quantum read-only memory (statement)

Item `QROM` (`items/QROM/ITEM.md`), library block `qrom`, source library key `Bab18`: R. Babbush,
C. Gidney, D. W. Berry, N. Wiebe, J. McClean, A. Paler, A. Fowler, H. Neven, *Encoding electronic
spectra in quantum circuits with linear T complexity*, arXiv:1805.03662**v2** (Phys. Rev. X 8,
041015 (2018)). Everything below was read on rendered pages of §III A (pp. 9–11, Figs. 3–7), §III B
(pp. 11–12, the sentences on other indexed operations), §III C (pp. 13–14, Eq. (31), Fig. 10) and
§III D (pp. 14–17), on 2026-11-01.

## What the source says

* **§III A.** The construction: start from total control on the index bits (Fig. 3); remove a
  control when the index cannot be out of range without it (rule (i)–(ii), p. 11); nest the
  remaining controls as AND gates, "lower controls inside higher controls" (Fig. 5); merge each
  uncompute and recompute into `CNOT` and `NOT` (Fig. 6). The result (Fig. 7) "always ends up with
  `L - 1` AND computations (even when `L` is not a power of 2), each AND takes 4 T gates to compute,
  and we have no other T-consuming operations in the circuit. Thus, the T-count of this construction
  is `4L - 4`" (p. 11). It requires "only `log L` ancillae" (p. 9) and that "the index register never
  store an out-of-range value `ℓ ≥ L`" (p. 11). Eq. (29): `|c⟩|ℓ⟩|ψ⟩ ↦ |c⟩|ℓ⟩(X_ℓ)^c|ψ⟩`.
* **§III B, §III intro.** "Nothing intrinsic to the unary iteration construction requires that the
  indexed operation be so simple" (p. 11); the technique "can be used to coherently apply operations
  controlled on a register" (p. 9).
* **§III C.** Eq. (31): `QROM_d Σ α_ℓ |ℓ⟩|0⟩ = Σ α_ℓ |ℓ⟩|d_ℓ⟩`. Fig. 10 is the circuit, with a
  control wire: unary iteration with `CNOT`s on the data lines. "T-count of `4L - 4`, which is due
  entirely to the unary iteration", "independent of the number of bits used to store each element".

§III D (coherent alias sampling, `4L + O(log(1/ε))`) is not in this statement; see `ITEM.md`, R9 and
issue QROM-1.

## Model (each point is a reading choice in `ITEM.md`)

* **Programs.** MBU's `MeasFix` is one measurement with a correction. A run of unary iteration has
  `L - 1` of them, so a program is a list of steps, each a gate circuit or a `MeasFix` (`Step`,
  `Prog`). No correction depends on an earlier outcome, as in the figures. An outcome pattern is a
  list `bs` with one bit per measurement. For a pattern, `Prog.prob` is the product of the conditional
  outcome probabilities (the Born chain rule, with CIRCUIT's `prob` and `post`), `Prog.output` is the
  final state and `Prog.tCount` is the T-count of that run. All are read from the same list.
* **The AND gate** is MBU's: `andCompute` (T-count 4, with `|T⟩` made from `|0⟩` inside it, the
  source citing Gidney for it) and `andUncompute`. MBU's uncomputation leaves the measured wire at the
  outcome; Figs. 5–7 reuse that wire as an ancilla, and Fig. 4 says "the target qubit will be (or was)
  off", so `andUncomputeReset` adds the source's implicit `X` on outcome `1`. It is a Clifford gate.
* **The circuit.** `tree` is Fig. 7 as a recursion on the levels (index wire, ancilla) from the most
  significant bit. For `m` leaves and `rest` remaining levels below this one: if `m ≤ 2 ^ rest`, the
  index bit of this level is `0` on every in-range value, so its control is removed and no gate is
  used. Otherwise `branch`: AND of the parent with the *off* value of the index bit (an off control
  is `X` on both sides); the first `2 ^ rest` leaves; `CNOT` from the parent to the ancilla, which is
  Fig. 6's merge and turns the ancilla into the AND with the *on* value; the other leaves; uncompute.
* **Index.** `Nat.clog 2 L` wires, with `idx 0` the most significant bit, as CIRCUIT's `toNat` and as
  Figs. 3, 5, 7. Input states are in range: `InRange`.
* **Leaves.** `leaf ℓ q` is the circuit applied for the value `ℓ`, with the flag wire `q` as its
  control. In the general claim (`SelectCorrect`) a leaf is any gate circuit whose operator is
  `|1⟩⟨1|_q ⊗ V_ℓ + |0⟩⟨0|_q ⊗ I` (`ctrlOn`), and its T gates are counted separately. For X-products
  (`xorLeaf`), each leaf is `CNOT`s from `q`, one per set bit of the word.
* **Data are classical parameters**, not an oracle: `d` is part of the circuit, and this item
  *constructs* a lookup. `QueryInterface` says what a later item may use.
-/

namespace QCertBench.QROM

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU

noncomputable section

variable {n : ℕ}

/-! ## Programs with measurements -/

/-- One step of a program: a gate circuit, or one measurement with its correction. -/
inductive Step (n : ℕ) : Type
  /-- A gate circuit. -/
  | gates (C : Circuit Gate n) : Step n
  /-- A measurement with its correction (MBU's `MeasFix`). -/
  | meas (P : MeasFix n) : Step n

/-- A program with intermediate measurements: its steps in time order. -/
abbrev Prog (n : ℕ) : Type := List (Step n)

namespace Prog

/-- The number of measurements of a run; a program is not adaptive in its shape, so this is the same
for every run. -/
def measCount : Prog n → ℕ
  | [] => 0
  | .gates _ :: P => measCount P
  | .meas _ :: P => measCount P + 1

/-- The probability of the outcome pattern `bs`, one bit per measurement, on the input `φ`: the
product of the conditional outcome probabilities (`0` if `bs` is too short). -/
def prob : Prog n → List (Fin 2) → State n → ℝ
  | [], _, _ => 1
  | .gates C :: P, bs, φ => prob P bs (act (gateOp C) φ)
  | .meas M :: P, b :: bs, φ => M.outcomeProb φ b * prob P bs (M.output φ b)
  | .meas _ :: _, [], _ => 0

/-- The final state of the run with the outcome pattern `bs` on the input `φ`. -/
def output : Prog n → List (Fin 2) → State n → State n
  | [], _, φ => φ
  | .gates C :: P, bs, φ => output P bs (act (gateOp C) φ)
  | .meas M :: P, b :: bs, φ => output P bs (M.output φ b)
  | .meas _ :: _, [], φ => φ

/-- The T-count of the run with the outcome pattern `bs`. -/
def tCount : Prog n → List (Fin 2) → ℕ
  | [], _ => 0
  | .gates C :: P, bs => MBU.tCount C + tCount P bs
  | .meas M :: P, b :: bs => M.tCount b + tCount P bs
  | .meas _ :: _, [] => 0

/-- Every instruction of the program, on any branch. -/
def instrs : Prog n → List (Instr Gate n)
  | [] => []
  | .gates C :: P => C ++ instrs P
  | .meas M :: P => M.pre ++ M.fix 0 ++ M.fix 1 ++ instrs P

end Prog

/-! ## The circuit of Fig. 7 -/

/-- MBU's uncomputation, followed on outcome `1` by `X` on the measured wire, so that the wire can be
reused as an ancilla. -/
def andUncomputeReset (A : AndWires n) : MeasFix n where
  pre := (andUncompute A).pre
  meas := (andUncompute A).meas
  fix := fun b => (andUncompute A).fix b ++ if b = 1 then oneC Gate.X A.a else []

/-- One branching level, on the parent flag `p`, the index wire `b` and the ancilla `a`. Fig. 7, with
Fig. 6's merge: the ancilla holds `p ∧ ¬b` during `left` and `p ∧ b` during `right`. No gate if the
wires are not distinct, which `IterWires` excludes. -/
def branch (p b a : Fin n) (left right : Prog n) : Prog n :=
  if h : p ≠ b ∧ p ≠ a ∧ b ≠ a then
    let A : AndWires n := ⟨p, b, a, h.1, h.2.1, h.2.2⟩
    .gates (oneC Gate.X b ++ andCompute A ++ oneC Gate.X b) ::
      (left ++ .gates (cnotC p a) :: right ++ [.meas (andUncomputeReset A)])
  else []

/-- The circuit for the `m` leaves `lo, …, lo + m - 1` under the parent flag `p`, on the given levels
(index wire, ancilla), most significant first. If `m ≤ 2 ^ rest`, the control on this level's index
bit is removed. -/
def tree (leaf : ℕ → Fin n → Circuit Gate n) :
    List (Fin n × Fin n) → ℕ → ℕ → Fin n → Prog n
  | [], lo, m, p => if m = 0 then [] else [.gates (leaf lo p)]
  | (b, a) :: rest, lo, m, p =>
    if m ≤ 2 ^ rest.length then tree leaf rest lo m p
    else branch p b a (tree leaf rest lo (2 ^ rest.length) a)
      (tree leaf rest (lo + 2 ^ rest.length) (m - 2 ^ rest.length) a)

/-- The leaves of `tree` in time order, each with the flag wire that controls it. -/
def treeLeaves : List (Fin n × Fin n) → ℕ → ℕ → Fin n → List (ℕ × Fin n)
  | [], lo, m, p => if m = 0 then [] else [(lo, p)]
  | (_, a) :: rest, lo, m, p =>
    if m ≤ 2 ^ rest.length then treeLeaves rest lo m p
    else treeLeaves rest lo (2 ^ rest.length) a ++
      treeLeaves rest (lo + 2 ^ rest.length) (m - 2 ^ rest.length) a

/-! ## Registers -/

/-- The wires of unary iteration: a control, `k` index wires (`idx 0` the most significant), `k`
ancillas (`anc j` is the ancilla "just below" `idx j`, p. 11), and `w` system wires. All distinct;
every other wire is an environment. -/
structure IterWires (n k w : ℕ) where
  /-- The control wire of Eq. (29) and Fig. 10. -/
  ctrl : Fin n
  /-- The index register. -/
  idx : Fin k → Fin n
  /-- The ancillas of the AND gates. -/
  anc : Fin k → Fin n
  /-- The system (or data) register. -/
  sys : Fin w → Fin n
  idx_inj : Function.Injective idx
  anc_inj : Function.Injective anc
  sys_inj : Function.Injective sys
  ctrl_idx : ∀ j, ctrl ≠ idx j
  ctrl_anc : ∀ j, ctrl ≠ anc j
  ctrl_sys : ∀ j, ctrl ≠ sys j
  idx_anc : ∀ i j, idx i ≠ anc j
  idx_sys : ∀ i j, idx i ≠ sys j
  anc_sys : ∀ i j, anc i ≠ sys j

namespace IterWires

variable {k w : ℕ} (W : IterWires n k w)

/-- The system register as an embedding of wires. -/
def sysEmb : Fin w ↪ Fin n := ⟨W.sys, W.sys_inj⟩

/-- The index register followed by the system register, as an embedding of wires. -/
def idxSysEmb : Fin (k + w) ↪ Fin n :=
  ⟨Fin.append W.idx W.sys, by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro h
    · rw [W.idx_inj h]
    · exact absurd h (W.idx_sys _ _)
    · exact absurd h.symm (W.idx_sys _ _)
    · rw [W.sys_inj h]⟩

/-- The levels of `tree`: (index wire, ancilla), most significant first. -/
def levels : List (Fin n × Fin n) :=
  List.ofFn fun j => (W.idx j, W.anc j)

/-- The value of the index register in a basis label (first wire most significant, CIRCUIT's
`toNat`). -/
def val (z : Qubits n) : ℕ :=
  toNat fun j => z (W.idx j)

/-- The wires that can control a leaf: the control, or an ancilla. -/
def IsFlag (q : Fin n) : Prop :=
  q = W.ctrl ∨ ∃ j, q = W.anc j

/-- All ancillas are in `|0⟩`, jointly with everything else. -/
def AncillasZero (φ : State n) : Prop :=
  ∀ j, AncillaZero (W.anc j) φ

/-- The source's requirement that "the index register never store an out-of-range value": no basis
label of nonzero amplitude has index `≥ L`. -/
def InRange (L : ℕ) (φ : State n) : Prop :=
  ∀ z, L ≤ W.val z → φ z = 0

/-- The label `z` with the word `u` added (XOR) to the system register. -/
def xorOn (u : Qubits w) (z : Qubits n) : Qubits n :=
  fun t => z t + ∑ j, if W.sys j = t then u j else 0

/-- `CNOT`s from the flag `q` to the system wires of the set bits of the word `d ℓ`. Fig. 10: "the
presence or absence of CNOTs on the data lines". -/
def xorLeaf (d : ℕ → Qubits w) (ℓ : ℕ) (q : Fin n) : Circuit Gate n :=
  ((List.finRange w).filter fun j => d ℓ j = 1).flatMap fun j => cnotC q (W.sys j)

end IterWires

/-- The circuit of Fig. 7 for `L` index values, on `W`, with the leaves `leaf`. -/
def unary {k w : ℕ} (W : IterWires n k w) (L : ℕ) (leaf : ℕ → Fin n → Circuit Gate n) : Prog n :=
  tree leaf W.levels 0 L W.ctrl

/-- The leaves of `unary`, in time order, with their flag wires. -/
def unaryLeaves {k w : ℕ} (W : IterWires n k w) (L : ℕ) : List (ℕ × Fin n) :=
  treeLeaves W.levels 0 L W.ctrl

/-! ## The ideal operations -/

/-- `|1⟩⟨1|_q ⊗ U + |0⟩⟨0|_q ⊗ I`, for an operator `U` that does not touch the wire `q`: on a label
with `q` at `1` it acts as `U`, and otherwise as the identity. -/
def ctrlOn (q : Fin n) (U : Op n) : Op n :=
  Matrix.of fun x y => if x q = 1 then U x y else (1 : Op n) x y

/-- The indexed operation: on a label with the control on and index `ℓ`, `V ℓ` on the system register;
otherwise the identity. Generalizes Eq. (29), `|c⟩|ℓ⟩|ψ⟩ ↦ |c⟩|ℓ⟩(X_ℓ)^c|ψ⟩`. -/
def selectOp {k w : ℕ} (W : IterWires n k w) (V : ℕ → Op w) : Op n :=
  Matrix.of fun x y =>
    if x W.ctrl = 1 then embed W.sysEmb (V (W.val x)) x y else (1 : Op n) x y

/-- The one-hot word `e_ℓ` of length `L`: Eq. (29)'s `X_ℓ` is the X-product of this word. -/
def unitWord (L ℓ : ℕ) : Qubits L :=
  fun j => if (j : ℕ) = ℓ then 1 else 0

/-- `|i⟩|b⟩ ↦ |i⟩|b ⊕ d_i⟩` on basis labels of the index register (first `k` wires) and a word
register (last `w` wires), with `i` read by `toNat`. -/
def wordFlip {k w : ℕ} (d : ℕ → Qubits w) (y : Qubits (k + w)) : Qubits (k + w) :=
  Fin.append (fun i => y (Fin.castAdd w i))
    (fun j => y (Fin.natAdd k j) + d (toNat fun i => y (Fin.castAdd w i)) j)

/-- The ideal data lookup as a permutation matrix: the word-valued form of the query model's
`bitOracle` (`QCertBench.Query.bitOracle`), which is its case `w = 1`. -/
def wordOracle {k w : ℕ} (d : ℕ → Qubits w) : Op (k + w) :=
  Matrix.of fun x y => if x = wordFlip d y then 1 else 0

/-! ## The claims -/

/-- **Unary iteration applies an operation controlled on each index value** (§III intro, p. 9; §III A,
Fig. 7; §III B, p. 11). For any family of operations `V ℓ` on the system register, with any gate
circuits `leaf ℓ q` implementing them controlled on a flag wire `q`: on a unit vector with the
ancillas in `|0⟩` and an in-range index, with arbitrary superposition and entanglement, **every**
outcome pattern has probability `(1/2)^(L-1)` and leaves exactly `selectOp W V φ`, with no extra
phase, the ancillas back in `|0⟩` jointly with everything else. -/
def SelectCorrect : Prop :=
  ∀ (n L w : ℕ) (W : IterWires n (Nat.clog 2 L) w) (V : ℕ → Op w)
    (leaf : ℕ → Fin n → Circuit Gate n),
    (∀ ℓ < L, ∀ q, W.IsFlag q → gateOp (leaf ℓ q) = ctrlOn q (embed W.sysEmb (V ℓ))) →
    ∀ φ : State n, ‖φ‖ = 1 → W.AncillasZero φ → W.InRange L φ →
    ∀ bs : List (Fin 2), bs.length = (unary W L leaf).measCount →
      (unary W L leaf).prob bs φ = (1 / 2) ^ (L - 1) ∧
      (unary W L leaf).output bs φ = act (selectOp W V) φ ∧
      W.AncillasZero ((unary W L leaf).output bs φ)

/-- **The structure of the circuit and its T-count** (§III A, p. 11: "always ends up with `L - 1` AND
computations (even when `L` is not a power of 2), each AND takes 4 T gates to compute, and we have no
other T-consuming operations in the circuit"). For every `L ≥ 1`: `L - 1` measurements; the leaves
come one after another for `ℓ = 0, …, L - 1`, each controlled by the control wire or an ancilla; and
on **every** outcome pattern the T-count is `4 (L - 1)` plus the T gates of the leaves, whatever they
are. -/
def UnaryStructure : Prop :=
  ∀ (n L w : ℕ) (W : IterWires n (Nat.clog 2 L) w) (leaf : ℕ → Fin n → Circuit Gate n), 1 ≤ L →
    (unary W L leaf).measCount = L - 1 ∧
    (unaryLeaves W L).map Prod.fst = List.range L ∧
    (∀ x ∈ unaryLeaves W L, W.IsFlag x.2) ∧
    ∀ bs : List (Fin 2), bs.length = (unary W L leaf).measCount →
      (unary W L leaf).tCount bs =
        4 * (L - 1) + ((unaryLeaves W L).map fun x => tCount (leaf x.1 x.2)).sum

/-- **Indexed X-products** (Fig. 10 read for any content of the data register; §III B, p. 12: "each
`X_ℓ` could be replaced by multiple Pauli operations"). On every outcome pattern, each with
probability `(1/2)^(L-1)`, the word `d_ℓ` is XORed onto the system register if the control is on, and
nothing happens otherwise; the ancillas return to `|0⟩`. -/
def XorCorrect : Prop :=
  ∀ (n L w : ℕ) (W : IterWires n (Nat.clog 2 L) w) (d : ℕ → Qubits w) (φ : State n),
    ‖φ‖ = 1 → W.AncillasZero φ → W.InRange L φ →
    ∀ bs : List (Fin 2), bs.length = (unary W L (W.xorLeaf d)).measCount →
      (unary W L (W.xorLeaf d)).prob bs φ = (1 / 2) ^ (L - 1) ∧
      (∀ z, (unary W L (W.xorLeaf d)).output bs φ z =
        if z W.ctrl = 1 then φ (W.xorOn (d (W.val z)) z) else φ z) ∧
      W.AncillasZero ((unary W L (W.xorLeaf d)).output bs φ)

/-- **Eq. (29), Fig. 7:** `|c⟩|ℓ⟩|ψ⟩ ↦ |c⟩|ℓ⟩(X_ℓ)^c|ψ⟩`, with the system register's wire `sys ℓ`
flipped on the labels with the control on and index `ℓ`, and the out-of-range labels of amplitude
zero. Every outcome pattern, with probability `(1/2)^(L-1)`; ancillas back in `|0⟩`. -/
def IndexedNot : Prop :=
  ∀ (n L : ℕ) (W : IterWires n (Nat.clog 2 L) L) (φ : State n),
    ‖φ‖ = 1 → W.AncillasZero φ → W.InRange L φ →
    ∀ bs : List (Fin 2), bs.length = (unary W L (W.xorLeaf (unitWord L))).measCount →
      (unary W L (W.xorLeaf (unitWord L))).prob bs φ = (1 / 2) ^ (L - 1) ∧
      (∀ (z : Qubits n) (ℓ : Fin L), W.val z = ℓ →
        (unary W L (W.xorLeaf (unitWord L))).output bs φ z =
          if z W.ctrl = 1 then φ (Function.update z (W.sys ℓ) (z (W.sys ℓ) + 1)) else φ z) ∧
      (∀ z, L ≤ W.val z → (unary W L (W.xorLeaf (unitWord L))).output bs φ z = 0) ∧
      W.AncillasZero ((unary W L (W.xorLeaf (unitWord L))).output bs φ)

/-- **Eq. (31), Fig. 10:** `QROM_d Σ α_ℓ |ℓ⟩|0⟩ = Σ α_ℓ |ℓ⟩|d_ℓ⟩`. With the control at `1` and the
data register at `|0⟩`, jointly, the output's amplitude at a label is the input's amplitude at that
label with the data cleared if the data register holds `d_ℓ` for the label's index `ℓ`, and `0`
otherwise. Every outcome pattern, with probability `(1/2)^(L-1)`; ancillas back in `|0⟩`. The word
length `w` is arbitrary. -/
def QromLookup : Prop :=
  ∀ (n L w : ℕ) (W : IterWires n (Nat.clog 2 L) w) (d : ℕ → Qubits w) (φ : State n),
    ‖φ‖ = 1 → W.AncillasZero φ → W.InRange L φ →
    (∀ z, z W.ctrl ≠ 1 → φ z = 0) → (∀ j, AncillaZero (W.sys j) φ) →
    ∀ bs : List (Fin 2), bs.length = (unary W L (W.xorLeaf d)).measCount →
      (unary W L (W.xorLeaf d)).prob bs φ = (1 / 2) ^ (L - 1) ∧
      (∀ z, (unary W L (W.xorLeaf d)).output bs φ z =
        if ∀ j, z (W.sys j) = d (W.val z) j then φ (W.xorOn (d (W.val z)) z) else 0) ∧
      W.AncillasZero ((unary W L (W.xorLeaf d)).output bs φ)

/-- **The exact counts of QROM** (§III A, p. 11; Fig. 10: "T-count of `4L - 4`, which is due entirely
to the unary iteration", "independent of the number of bits used to store each element"). For every
`L ≥ 1`, every word length and every data: `L - 1` measurements; on **every** outcome pattern, T-count
`+ 4 = 4L`; every gate on any branch is a T gate or a Clifford gate. The counts are read from the same
program as `XorCorrect` and `QromLookup`. Measurements and Clifford gates are not T gates: the
measurement count is its own clause. -/
def QromCost : Prop :=
  ∀ (n L w : ℕ) (W : IterWires n (Nat.clog 2 L) w) (d : ℕ → Qubits w), 1 ≤ L →
    (unary W L (W.xorLeaf d)).measCount = L - 1 ∧
    (∀ bs : List (Fin 2), bs.length = (unary W L (W.xorLeaf d)).measCount →
      (unary W L (W.xorLeaf d)).tCount bs + 4 = 4 * L) ∧
    ∀ i ∈ (unary W L (W.xorLeaf d)).instrs, isT i.gate = true ∨ isClifford i.gate = true

/-- **The block's `O(L)`** (§III intro, p. 9: "a number of T gates scaling as `O(L)`"), with the
constant chosen first, for indexed X-products on any `L`, including `L = 0`. -/
def LinearT : Prop :=
  ∃ C : ℕ, ∀ (n L w : ℕ) (W : IterWires n (Nat.clog 2 L) w) (d : ℕ → Qubits w)
    (bs : List (Fin 2)), bs.length = (unary W L (W.xorLeaf d)).measCount →
    (unary W L (W.xorLeaf d)).tCount bs ≤ C * L

/-- **What a later item may use** (the library's edge: "QROM implements a data-lookup oracle"). With
the control at `1`, the ancillas at `|0⟩` and an in-range index, on every outcome pattern, the run acts
as the permutation `wordOracle d` on the index and data wires; `wordOracle d` is unitary; and for words
of one bit it is the query model's `bitOracle`. The measured program is not itself a box of the query
model, which has no measurements: this theorem is the bridge. If `L = 2 ^ k`, `InRange` holds of every
state. -/
def QueryInterface : Prop :=
  (∀ (n L w : ℕ) (W : IterWires n (Nat.clog 2 L) w) (d : ℕ → Qubits w) (φ : State n),
    ‖φ‖ = 1 → W.AncillasZero φ → W.InRange L φ → (∀ z, z W.ctrl ≠ 1 → φ z = 0) →
    ∀ bs : List (Fin 2), bs.length = (unary W L (W.xorLeaf d)).measCount →
      (unary W L (W.xorLeaf d)).output bs φ = act (embed W.idxSysEmb (wordOracle d)) φ) ∧
  (∀ (k w : ℕ) (d : ℕ → Qubits w),
    wordOracle (k := k) d ∈ Matrix.unitaryGroup (Qubits (k + w)) ℂ) ∧
  (∀ (k : ℕ) (d : ℕ → Qubits 1),
    wordOracle (k := k) d = QCertBench.Query.bitOracle fun x => d (toNat x) 0)

/-- The statement of item `QROM`. -/
def Statement : Prop :=
  SelectCorrect ∧ UnaryStructure ∧ XorCorrect ∧ IndexedNot ∧ QromLookup ∧ QromCost ∧ LinearT ∧
    QueryInterface

end

end QCertBench.QROM
