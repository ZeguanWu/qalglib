import QCertBench.ARITH.Basic

/-!
# MBU: measurement-based uncomputation, the temporary logical-AND (statement)

Item `MBU` (`items/MBU/ITEM.md`), library block `mbu`, source library key `Gid18`: C. Gidney,
*Halving the cost of quantum addition*, arXiv:1709.06648**v3** (Quantum 2, 74 (2018)). Everything
below was read on rendered crops of Figure 3 and its caption (p. 3), the text after it (p. 3), and
the definition of `|T⟩` (p. 1), on 2026-11-01.

## What the source says

The source's claim is one figure with its caption (Figure 3, "How to compute and uncompute the
logical-AND of two qubits"):

* **Top circuit, the computation.** `|x⟩|y⟩|T⟩ ↦ |x⟩|y⟩|xy⟩`, with a T-count of 4, because "the
  `|T⟩` state input contributes to the T-count".
* **Bottom circuit, the uncomputation.** `H` on the `xy` wire, measure it, and on outcome 1 apply
  `CZ` to `x, y`. It "requires only Clifford gates, and so has a T-count of zero".
* **The alternative.** "Simply do the reverse of the computation circuit": "a net T-count of 2
  (because a `|T⟩` state is recovered)", so "a T-count of 6" for the whole temporary logical-AND.

The block's general garbage bit `g(x)` is not in the source. The source has only `g = xy`, so that
is what is stated (`items/MBU/ITEM.md`, R1, and issue MBU-1).

## Model (each point is a reading choice in `ITEM.md`)

* **Registers.** `n` wires of CIRCUIT's register, with three distinct wires `x`, `y`, `a`
  (`AndWires`). All the other wires are the environment, and the state on all `n` wires is
  arbitrary. So the values of `x` and `y` can be in any superposition and entangled with anything.
* **Gates.** CIRCUIT's `Gate`: `T = R_{π/4}`, `T† = R_{-π/4}`, `S = R_{π/2}`, `Z = R_π`,
  `CZ = ctrl Z`. The elementary set is not changed.
* **T-count** is `tCount`, CIRCUIT's `Circuit.count` of the symbols `R_{±π/4}`, read from the same
  list whose operator is proved correct. `isClifford` lists the source's Clifford gates, so that a
  T-count of zero is not obtained by a gate outside the set.
* **`|T⟩` input.** `tPrep a` is `H` then `T` on the wire `a`, which makes `|T⟩` from `|0⟩`. So the
  T-count of 4 is 3 gates of the printed circuit and 1 for the `|T⟩` state, as the caption counts
  it, from one list.
* **Classically controlled gates.** CIRCUIT has none. `MeasFix` is the smallest form: a circuit,
  one measured wire, and one circuit per outcome. A run has exactly one measurement, so the
  source's "measurement-depth of 1" holds by construction. The cost is stated for every outcome.
* **The measured wire.** The figure ends the wire at the meter. After the measurement that wire
  holds the outcome `b`, so the state after outcome `1` has the wire `a` at `1`: the theorem says
  `X_a` of the state with the garbage removed. It is not claimed to be `|0⟩`. A later item that
  reuses the wire applies `X` itself.
-/

namespace QCertBench.MBU

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH

noncomputable section

variable {n : ℕ}

/-! ## Gates and counts -/

/-- The operator of a circuit of elementary gates. -/
abbrev gateOp (C : Circuit Gate n) : Op n :=
  Circuit.eval (fun _ g => g.mat) C

/-- `T = R_{π/4} = diag(1, e^{iπ/4})`. -/
def T : Gate 1 := Gate.phase (Real.pi / 4)

/-- `T† = R_{-π/4}`. -/
def Tdg : Gate 1 := Gate.phase (-(Real.pi / 4))

/-- `S = R_{π/2} = diag(1, i)`. -/
def S : Gate 1 := Gate.phase (Real.pi / 2)

/-- `CZ`, the controlled `Z = R_π`. -/
def CZ : Gate 2 := Gate.ctrl (Gate.phase Real.pi)

open Classical in
/-- The symbol is `T` or `T†`. -/
def isT : {k : ℕ} → Gate k → Bool
  | _, .phase φ => decide (φ = Real.pi / 4 ∨ φ = -(Real.pi / 4))
  | _, _ => false

open Classical in
/-- The symbol is a Clifford gate of the source's circuits: `H`, `X`, `S`, `S†`, `Z`, `SWAP`,
`CNOT`, `CZ`. -/
def isClifford : {k : ℕ} → Gate k → Bool
  | _, .H => true
  | _, .X => true
  | _, .phase φ => decide (φ = Real.pi / 2 ∨ φ = -(Real.pi / 2) ∨ φ = Real.pi)
  | _, .SWAP => true
  | _, .ctrl .X => true
  | _, .ctrl (.phase φ) => decide (φ = Real.pi)
  | _, _ => false

/-- The number of `T` and `T†` gates in a circuit. -/
def tCount (C : Circuit Gate n) : ℕ :=
  Circuit.count (fun _ g => isT g) C

/-- A one-qubit gate on the wire `a`. -/
def oneC (g : Gate 1) (a : Fin n) : Circuit Gate n :=
  [⟨g, wire a⟩]

/-- `CZ` on the wires `s`, `t`; no instruction if `s = t`, as ARITH's `cnotC`. -/
def czC (s t : Fin n) : Circuit Gate n :=
  if h : s = t then [] else [⟨CZ, ⟨![s, t], injective_vec2 h⟩⟩]

/-! ## The wires, and the circuits of Figure 3 -/

/-- The two control wires and the ancilla of a temporary logical-AND. -/
structure AndWires (n : ℕ) where
  /-- The first control. -/
  x : Fin n
  /-- The second control. -/
  y : Fin n
  /-- The ancilla, which holds `xy` while the AND is computed. -/
  a : Fin n
  hxy : x ≠ y
  hxa : x ≠ a
  hya : y ≠ a

/-- `H`, `T` on the wire `a`: `|0⟩ ↦ |T⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2`. -/
def tPrep (a : Fin n) : Circuit Gate n :=
  oneC Gate.H a ++ oneC T a

/-- The top circuit of Figure 3, in time order, on the `|T⟩` ancilla `a`. The fan-outs of the figure
are two `CNOT`s each. -/
def andBody (W : AndWires n) : Circuit Gate n :=
  cnotC W.x W.a ++ cnotC W.y W.a ++
  cnotC W.a W.x ++ cnotC W.a W.y ++
  oneC Tdg W.x ++ oneC Tdg W.y ++ oneC T W.a ++
  cnotC W.a W.x ++ cnotC W.a W.y ++
  oneC Gate.H W.a ++ oneC S W.a

/-- The whole computation: the `|T⟩` preparation and the top circuit of Figure 3. -/
def andCompute (W : AndWires n) : Circuit Gate n :=
  tPrep W.a ++ andBody W

/-- The ideal operation that the figure's wire notation stands for: ARITH's Toffoli gate, with
controls `x`, `y` and target `a`. -/
def andOp (W : AndWires n) : Op n :=
  gateOp (toffC W.x W.y W.a)

/-- `X` on the wire `a`. -/
def xOp (a : Fin n) : Op n :=
  embed (wire a) Gate.X.mat

/-- The state `φ` has the wire `a` in `|0⟩`, jointly with everything else. -/
def AncillaZero (a : Fin n) (φ : State n) : Prop :=
  ∀ z, z a ≠ 0 → φ z = 0

/-- The state `ψ` has the wire `a` holding `xy`: every basis label of nonzero amplitude has
`z a = z x * z y` (in `Fin 2`, the product is the AND). It says nothing else about `ψ`. -/
def AndHolds (W : AndWires n) (ψ : State n) : Prop :=
  ∀ z, z W.a ≠ z W.x * z W.y → ψ z = 0

/-- The input of the top circuit: `|T⟩` on the wire `a`, from a state with that wire in `|0⟩`. -/
def tInput (a : Fin n) (φ : State n) : State n :=
  act (gateOp (tPrep a)) φ

/-! ## Measure and fix up -/

/-- A program with one measurement and classically controlled gates: the circuit `pre`, then a
computational-basis measurement of the wire `meas`, then the circuit `fix b` for the outcome `b`. -/
structure MeasFix (n : ℕ) where
  /-- The gates before the measurement. -/
  pre : Circuit Gate n
  /-- The measured wire. -/
  meas : Fin n
  /-- The gates applied after outcome `b`. -/
  fix : Fin 2 → Circuit Gate n

/-- The probability of outcome `b` on the input `φ` (CIRCUIT's `prob`, `measProj`). -/
def MeasFix.outcomeProb (P : MeasFix n) (φ : State n) (b : Fin 2) : ℝ :=
  prob (measProj (wire P.meas)) (act (gateOp P.pre) φ) ![b]

/-- The final state after outcome `b` on the input `φ`: CIRCUIT's `post`, then `fix b`. -/
def MeasFix.output (P : MeasFix n) (φ : State n) (b : Fin 2) : State n :=
  act (gateOp (P.fix b)) (post (measProj (wire P.meas)) (act (gateOp P.pre) φ) ![b])

/-- The T-count of the run with outcome `b`. -/
def MeasFix.tCount (P : MeasFix n) (b : Fin 2) : ℕ :=
  MBU.tCount P.pre + MBU.tCount (P.fix b)

/-- The bottom circuit of Figure 3: `H` on the ancilla, measure it, and on outcome `1` apply `CZ` to
the controls. -/
def andUncompute (W : AndWires n) : MeasFix n where
  pre := oneC Gate.H W.a
  meas := W.a
  fix := fun b => if b = 1 then czC W.x W.y else []

/-! ## The claims -/

/-- **`|T⟩`** (Gidney p. 1: `|T⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2`). On a state whose wire `a` is `|0⟩`,
`tPrep a` puts that wire in `|T⟩`, jointly with everything else. -/
def TStateInput : Prop :=
  ∀ (n : ℕ) (a : Fin n) (φ : State n), AncillaZero a φ → ∀ z,
    tInput a φ z =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (if z a = 1 then Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) else 1) *
        φ (Function.update z a 0)

/-- **Figure 3, top: correctness.** On any joint state with `a` in `|T⟩`, the printed circuit acts
as the ideal AND, with no extra phase; the ideal AND writes `xy` on the wire `a` and changes
nothing else, on any superposition and with any entanglement. -/
def AndComputeCorrect : Prop :=
  ∀ (n : ℕ) (W : AndWires n) (φ : State n), AncillaZero W.a φ →
    act (gateOp (andBody W)) (tInput W.a φ) = act (andOp W) φ ∧
    (∀ z, act (andOp W) φ z =
      if z W.a = z W.x * z W.y then φ (Function.update z W.a 0) else 0) ∧
    AndHolds W (act (andOp W) φ)

/-- **Figure 3, top: cost** ("a T-count of 4"; "the `|T⟩` state input contributes to the
T-count"). `1` for the `|T⟩` state and `3` in the printed circuit; every other gate is Clifford.
The T-count is read from the list whose operator `AndComputeCorrect` is about. -/
def AndComputeCost : Prop :=
  ∀ (n : ℕ) (W : AndWires n),
    tCount (tPrep W.a) = 1 ∧ tCount (andBody W) = 3 ∧ tCount (andCompute W) = 4 ∧
    ∀ i ∈ andCompute W, isT i.gate = true ∨ isClifford i.gate = true

/-- **Figure 3, bottom: correctness of both outcomes.** On any unit vector whose wire `a` holds
`xy`, with arbitrary superposition and entanglement, each outcome has probability `1/2`. Outcome `0`
leaves exactly the state with the garbage removed, `andOp W ψ`. Outcome `1`, after the `CZ`, leaves
the same state with the measured wire reading `1`. Neither has an extra phase. -/
def AndUncomputeCorrect : Prop :=
  ∀ (n : ℕ) (W : AndWires n) (ψ : State n), ‖ψ‖ = 1 → AndHolds W ψ →
    (andUncompute W).outcomeProb ψ 0 = 1 / 2 ∧
    (andUncompute W).outcomeProb ψ 1 = 1 / 2 ∧
    (andUncompute W).output ψ 0 = act (andOp W) ψ ∧
    (andUncompute W).output ψ 1 = act (xOp W.a) (act (andOp W) ψ)

/-- **Figure 3, bottom: cost** ("requires only Clifford gates, and so has a T-count of zero"). On
every outcome the T-count is `0` and all gates are Clifford. The correction is not free in gates: it
is one `CZ` on outcome `1`, none on outcome `0`, after the one `H`. -/
def AndUncomputeCost : Prop :=
  ∀ (n : ℕ) (W : AndWires n),
    (∀ b, (andUncompute W).tCount b = 0) ∧
    (∀ i ∈ (andUncompute W).pre, isClifford i.gate = true) ∧
    (∀ b, ∀ i ∈ (andUncompute W).fix b, isClifford i.gate = true) ∧
    Circuit.size (andUncompute W).pre = 1 ∧
    Circuit.size ((andUncompute W).fix 0) = 0 ∧
    Circuit.size ((andUncompute W).fix 1) = 1

/-- **Figure 3: the temporary logical-AND end to end** (p. 3: "Computing the temporary logical-AND
has a T-count of 4, but uncomputing it has a T-count of 0"). From a unit vector with `a` in `|0⟩`,
compute and uncompute: each outcome has probability `1/2`, and the state is the input on outcome
`0`, and the input with the measured wire at `1` on outcome `1`. The computation is `andCompute`,
which is `andBody` on `tInput`, and every outcome's total T-count is `4`. -/
def TemporaryAnd : Prop :=
  ∀ (n : ℕ) (W : AndWires n) (φ : State n), ‖φ‖ = 1 → AncillaZero W.a φ →
    (andUncompute W).outcomeProb (act (gateOp (andCompute W)) φ) 0 = 1 / 2 ∧
    (andUncompute W).outcomeProb (act (gateOp (andCompute W)) φ) 1 = 1 / 2 ∧
    (andUncompute W).output (act (gateOp (andCompute W)) φ) 0 = φ ∧
    (andUncompute W).output (act (gateOp (andCompute W)) φ) 1 = act (xOp W.a) φ ∧
    ∀ b, tCount (andCompute W) + (andUncompute W).tCount b = 4

/-- **Figure 3, the alternative** ("simply do the reverse of the computation circuit"; "a net T-count
of 2 (because a `|T⟩` state is recovered)"; "a T-count of 6"). The reversed sequence of adjoint gates
(CIRCUIT's `Circuit.inverse`) takes a state whose wire `a` holds `xy` back to the state with `|T⟩` on
that wire. It has `3` T gates, and `3 - 1 = 2`, `4 + 2 = 6` are read from the same lists. -/
def ReverseAlternative : Prop :=
  ∀ (n : ℕ) (W : AndWires n),
    (∀ ψ : State n, AndHolds W ψ →
      act (gateOp (Circuit.inverse (fun _ g => g.adjoint) (andBody W))) ψ =
        tInput W.a (act (andOp W) ψ) ∧ AncillaZero W.a (act (andOp W) ψ)) ∧
    tCount (Circuit.inverse (fun _ g => g.adjoint) (andBody W)) = 3 ∧
    tCount (Circuit.inverse (fun _ g => g.adjoint) (andBody W)) - tCount (tPrep W.a) = 2 ∧
    tCount (andCompute W) +
      (tCount (Circuit.inverse (fun _ g => g.adjoint) (andBody W)) - tCount (tPrep W.a)) = 6

/-- The statement of item `MBU`. -/
def Statement : Prop :=
  TStateInput ∧ AndComputeCorrect ∧ AndComputeCost ∧
  AndUncomputeCorrect ∧ AndUncomputeCost ∧ TemporaryAnd ∧ ReverseAlternative

end

end QCertBench.MBU
