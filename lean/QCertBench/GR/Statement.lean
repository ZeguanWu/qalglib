import QCertBench.CROT.Statement
import QCertBench.QLSP.StatePrep
import QCertBench.UNCOMPUTE.Statement

/-!
# GR: Grover–Rudolph state preparation (statement)

Item `GR` (`items/GR/ITEM.md`), library block `gr`: "Prepares `∑_i √p_i |i⟩` when the probability
mass of every dyadic interval is efficiently computable. Bit by bit: compute the conditional
probability that the next bit is `0`, rotate a fresh qubit by `θ = arccos √(p_left/p)`, then
uncompute the angle." This file defines the program and states the item's claims; it proves nothing.
`QCertBench.GR.Main` states `statement : Statement`.

## Source

Formulas were checked against the rendered PDF pages on 2026-11-01.
L. Grover, T. Rudolph, *Creating superpositions that correspond to efficiently integrable
probability distributions*, arXiv:quant-ph/0208112v1 (library source `GR`), pp. 1–2:
* (1) `|ψ({p_i})⟩ = ∑_i √p_i |i⟩`;
* (2) `|ψ_m⟩ = ∑_{i=0}^{2^m-1} √(p_i^(m)) |i⟩`, "where, as usual, the integer `i`, is interpreted in
  binary as the tensor product sequence of qubit states"; `p_i^(m)` is "the probability for the
  random variable `x` to lie [in] region `i`";
* (3) `√(p_i^(m)) |i⟩ → √α_i |i⟩|0⟩ + √β_i |i⟩|1⟩`, where `α` (resp. `β`) "is the probability for `x`
  to lie in the left (resp. right) half of region `i`";
* (4) `|ψ_{m+1}⟩ = ∑_{i=0}^{2^{m+1}-1} √(p_i^(m+1)) |i⟩`; "This process is then repeated until
  `m = n` … If such an evolution is possible, then clearly it is efficient.";
* the function `f(i)`, printed with upper limit `(x_R^i - x_L^i)/2` in the numerator and described as
  "the probability that, given `x` lies in region `i`, it also lies in the left half of this
  region" (issue GR-1: the upper limit must be the midpoint);
* (5) `√(p_i^(m)) |i⟩|0…0⟩ → √(p_i^(m)) |i⟩|θ_i⟩`, "where `θ_i ≡ arccos √f(i)`";
* (6) `√(p_i^(m)) |i⟩|θ_i⟩|0⟩ → √(p_i^(m)) |i⟩|θ_i⟩(cos θ_i|0⟩ + sin θ_i|1⟩)`, "and we then uncompute
  the register containing `|θ_i⟩` to leave us in a state of the form (3)".

## Model (each point is a reading choice listed in `ITEM.md`)

* **The distribution** is a function `p` on `n`-bit labels with `0 ≤ p` and `∑ p = 1`
  (`IsDist`): the source's `{p_i}`. The discretization of a density is `densityDist`.
* **Regions.** Region `i : Qubits m` of level `m` is the set of labels whose first `m` bits are `i`
  (`InRegion`), wire `0` most significant (CIRCUIT's `toNat`, the source's "integer `i` in binary").
  It is the dyadic interval `[i 2^{n-m}, (i+1) 2^{n-m})` (`MassLaw`). `mass p i` is `p_i^(m)`,
  `push i 0` and `push i 1` are the left and right halves: the new qubit is the least significant
  bit of the longer label.
* **The angle.** `condProb p i` is `f(i)` and `grAngle p i` is `θ_i = arccos √f(i)`.
* **A branch with no mass.** The source does not discuss it. There `f(i)` is `0/0`, and the
  amplitude of the branch is `0`, so every angle is allowed: `IsGRAngle` constrains `θ` only where
  `mass p i ≠ 0`. (In Lean `grAngle p i` is the value `arccos 0 = π/2` there, which is one choice.)
* **The angle subroutine is a hypothesis.** The source's assumption is an efficient classical
  integrator; (5) is the reversible circuit it yields. Here a program may call black boxes
  `U m`, one per level `m < n` (item `AA`'s query model), on `m + d' + w` qubits: label `i`, angle
  register (`d'`), work (`w`), in the order of FIXEDPOINT's `angle_map` and CROT's `crCircuit`.
  `IsAngleBoxes F U` says every `U m` is unitary and maps `|i⟩|0⟩|0⟩` to `|i⟩|F m i⟩|0⟩`: this is (5)
  with work qubits that return to `|0⟩`. It is universally quantified, not implemented (AGENTS.md
  rule 3). The inverse is granted, because the source says "uncompute"; a controlled version is
  not (`UNCOMPUTE.invAccess`).
* **The angle register** holds a `d'`-bit fixed-point fraction (FIXEDPOINT's `fracVal`) and rotates by
  CROT's `rotCircuit π d'`: `|y⟩|0⟩ ↦ |y⟩(cos(π fracVal y)|0⟩ + sin(π fracVal y)|1⟩)`, so the rotation
  angle is `regAngle F m i = π fracVal (F m i)`. The source's `θ_i ∈ [0, π/2]` needs `θ_i/π` in the
  register (`roundedBits`, FIXEDPOINT's `trunc`).
* **Registers.** `n` target qubits, then angle (`d'`), then work (`w`), on `n + (d' + w)` wires, so
  the output is `QLSP`'s `IsStatePrep` with garbage on the last `d' + w` wires. Level `m` uses the
  first `m` wires as the label and wire `m` as CROT's signal qubit (`boxWires`, `rotSignalWires`).
* **Program.** `grLevel` is CROT's Figure 4.2 form with a box: call `U m`, `rotCircuit π d'`, call
  `(U m)†`. `grProgram n d' w` runs the levels `0, …, n - 1` in order. It depends only on the sizes,
  never on `p` or the boxes.
* **Exactness.** The source writes `|θ_i⟩` as if a register held the real number exactly and says
  nothing of precision. The exact state is claimed in two forms only: with the ideal rotation by the
  real angle (`ExactRecursion`), and when the register's angle equals `θ_i` on every branch with
  mass (`ExactRun`). For any other register content `Run` gives the exact output, `treeState`,
  which is not the target state in general.
* **Cost.** From the program: `n` levels, each one call of `U m`, one of `(U m)†` and `d'`
  controlled `R_y` gates (CROT's unit). Calls and gates are counted apart. With `T m` gates per call
  of box `m`, the total is `n d' + 2 ∑_m T m` (QLSP's `gateCost`). No absolute gate count is claimed.
* **`RoundingError`** is **not** a claim of the source, and not part of `Statement`: it is this
  item's own local derivation, for the library's finite-precision edge and HHL's issue HI6.
-/

namespace QCertBench.GR

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.FIXEDPOINT QCertBench.Query
open QCertBench.StatePrep QCertBench.CROT Matrix

noncomputable section

/-! ## Distributions, regions and angles -/

/-- A probability distribution `{p_i}` on `n`-bit labels (Grover–Rudolph (1)). -/
def IsDist {n : ℕ} (p : Qubits n → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The label `x` lies in region `i` of level `m`: its first `m` bits are `i`. -/
def InRegion {n m : ℕ} (i : Qubits m) (x : Qubits n) : Prop :=
  ∀ (j : Fin n) (hj : (j : ℕ) < m), x j = i ⟨j, hj⟩

open Classical in
/-- The mass `p_i^(m)` of region `i` of level `m` (Grover–Rudolph (2)). -/
def mass {n m : ℕ} (p : Qubits n → ℝ) (i : Qubits m) : ℝ :=
  ∑ x, if InRegion i x then p x else 0

/-- The label `i` with one more bit `b`: for `b = 0` the left half of region `i`, for `b = 1` the
right half. -/
def push {m : ℕ} (i : Qubits m) (b : Fin 2) : Qubits (m + 1) :=
  Fin.append i ![b]

/-- `f(i)`: the probability of the left half of region `i`, given region `i`. -/
def condProb {n m : ℕ} (p : Qubits n → ℝ) (i : Qubits m) : ℝ :=
  mass p (push i 0) / mass p i

/-- `θ_i ≡ arccos √f(i)` (Grover–Rudolph, after (5)). -/
def grAngle {n m : ℕ} (p : Qubits n → ℝ) (i : Qubits m) : ℝ :=
  Real.arccos (Real.sqrt (condProb p i))

/-- A family of angles, one for each region of each level `m < n`, that is `θ_i` on every region
with mass; on a region with no mass it is free. -/
def IsGRAngle {n : ℕ} (p : Qubits n → ℝ) (θ : ∀ m, Qubits m → ℝ) : Prop :=
  ∀ m, m < n → ∀ i : Qubits m, mass p i ≠ 0 → θ m i = grAngle p i

/-- Grover–Rudolph (1): `∑_x √p_x |x⟩`. -/
def grState {n : ℕ} (p : Qubits n → ℝ) : State n :=
  ∑ x, (Real.sqrt (p x) : ℂ) • ket x

/-- Grover–Rudolph (2), (4): `|ψ_m⟩ = ∑_i √(p_i^(m)) |i⟩`. -/
def psi {n : ℕ} (p : Qubits n → ℝ) (m : ℕ) : State m :=
  ∑ i : Qubits m, (Real.sqrt (mass p i) : ℂ) • ket i

/-! ## The state a family of angles gives -/

/-- The amplitude of the new qubit's value `b` after a rotation by `t`: `cos t` for `0`, `sin t`
for `1`. -/
def rotAmp (t : ℝ) (b : Fin 2) : ℝ :=
  ![Real.cos t, Real.sin t] b

/-- The amplitude of the label `x` when each level `m` rotates its qubit by `θ m` of the first `m`
bits: the product along the path of `x` in the binary tree. -/
def treeAmp (θ : ∀ m, Qubits m → ℝ) : ∀ m, Qubits m → ℝ
  | 0, _ => 1
  | m + 1, x => treeAmp θ m (addr x) * rotAmp (θ m (addr x)) (target x)

/-- The state of the labels of level `m` with the amplitudes `treeAmp θ m`. -/
def treeState (θ : ∀ m, Qubits m → ℝ) (m : ℕ) : State m :=
  ∑ x, (treeAmp θ m x : ℂ) • ket x

/-! ## The program -/

/-- The wires of the box of level `m < n`: the label on the first `m` wires of the target register,
then the angle and work registers. -/
def boxWires (n d' w m : ℕ) (hm : m < n) : Fin (m + d' + w) ↪ Fin (n + (d' + w)) :=
  ⟨fun j => if h : (j : ℕ) < m then ⟨j, by omega⟩ else ⟨n + ((j : ℕ) - m), by omega⟩, by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    apply Fin.ext
    by_cases h1 : (a : ℕ) < m <;> by_cases h2 : (b : ℕ) < m <;>
      simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hab <;> omega⟩

/-- The wires of CROT's rotation circuit at level `m < n`: the angle register, and wire `m` of the
target register as the signal qubit. -/
def rotSignalWires (n d' w m : ℕ) (hm : m < n) : Fin (d' + 1) ↪ Fin (n + (d' + w)) :=
  ⟨fun j => if h : (j : ℕ) < d' then ⟨n + j, by omega⟩ else ⟨m, by omega⟩, by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    apply Fin.ext
    by_cases h1 : (a : ℕ) < d' <;> by_cases h2 : (b : ℕ) < d' <;>
      simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at hab <;> omega⟩

/-- Programs on the target, angle and work registers that may call the boxes of the levels `m < n`,
box `m` on `m + d' + w` qubits, with the inverse and no controlled version. -/
abbrev GRProgram (n d' w : ℕ) : Type :=
  Program (Fin n) (fun m => (m : ℕ) + d' + w) (fun _ => UNCOMPUTE.invAccess) (n + (d' + w))

/-- **Level `m`** (Grover–Rudolph (5), (6) and the uncomputation), in time order: the box of level
`m` computes the angle, CROT's `rotCircuit π d'` rotates wire `m` by it, and the inverse of the box
uncomputes it. -/
def grLevel (n d' w m : ℕ) (hm : m < n) : GRProgram n d' w :=
  [⟨Sum.inr ⟨⟨m, hm⟩, .fwd⟩, boxWires n d' w m hm⟩] ++
    Program.ofCircuit ((rotCircuit Real.pi d').mapWires (rotSignalWires n d' w m hm)) ++
    [⟨Sum.inr ⟨⟨m, hm⟩, .inv rfl⟩, boxWires n d' w m hm⟩]

/-- The levels `0, …, k - 1`, in this order. -/
def grLevels (n d' w : ℕ) : ∀ k, k ≤ n → GRProgram n d' w
  | 0, _ => []
  | k + 1, h => grLevels n d' w k (Nat.le_of_succ_le h) ++ grLevel n d' w k (Nat.lt_of_succ_le h)

/-- **The Grover–Rudolph program**: all `n` levels (Grover–Rudolph: "This process is then repeated
until `m = n`"). It depends only on the sizes `n`, `d'`, `w`. -/
def grProgram (n d' w : ℕ) : GRProgram n d' w :=
  grLevels n d' w n le_rfl

/-- The boxes of `grProgram` are unitaries that compute the angle registers `F`, Grover–Rudolph (5):
`U m |i⟩|0⟩|0⟩ = |i⟩|F m i⟩|0⟩` for every region `i` of level `m < n`. -/
def IsAngleBoxes {n d' w : ℕ} (F : ∀ m, Qubits m → Qubits d')
    (U : ∀ m : Fin n, Op ((m : ℕ) + d' + w)) : Prop :=
  ∀ m : Fin n, U m ∈ unitaryGroup (Qubits ((m : ℕ) + d' + w)) ℂ ∧
    ∀ i : Qubits (m : ℕ),
      act (U m) (ket (Fin.append (Fin.append i (0 : Qubits d')) (0 : Qubits w))) =
        ket (Fin.append (Fin.append i (F m i)) (0 : Qubits w))

/-- The angle by which the rotation turns the new qubit when the angle register holds `F m i`:
`π fracVal (F m i)` (CROT: Lin Lin's `U_θ`). -/
def regAngle {d' : ℕ} (F : ∀ m, Qubits m → Qubits d') : ∀ m, Qubits m → ℝ :=
  fun m i => Real.pi * fracVal (F m i)

/-- The source's angle `θ_i` rounded to `d'` bits: FIXEDPOINT's `trunc d' (θ_i/π)`. -/
def roundedBits {n : ℕ} (d' : ℕ) (p : Qubits n → ℝ) : ∀ m, Qubits m → Qubits d' :=
  fun _ i => trunc d' (grAngle p i / Real.pi)

/-- The label `x` of level `k`, padded with `0` to the `n` target wires. -/
def padZero (n : ℕ) {k : ℕ} (x : Qubits k) : Qubits n :=
  fun j => if h : (j : ℕ) < k then x ⟨j, h⟩ else 0

/-- A controlled `R_y` gate (CROT's `isCtrlRy`) as an instruction of a program; box calls are not. -/
def isProgCtrlRy {n d' w : ℕ} (k : ℕ)
    (s : QSym (Fin n) (fun m => (m : ℕ) + d' + w) (fun _ => UNCOMPUTE.invAccess) k) : Bool :=
  Sum.elim (fun g => isCtrlRy ⟨k, g⟩) (fun _ => false) s

/-! ## The discretization of a density -/

/-- The left boundary `x_L^k` of region `k` of level `m`, for `2^m` equal regions of `[a, b]`; the
right boundary `x_R^k` is `regionPt a b m (k + 1)`. -/
def regionPt (a b : ℝ) (m k : ℕ) : ℝ :=
  a + (b - a) * ((k : ℝ) / 2 ^ m)

/-- The discretized version `{p_i}` of a density `ρ` on `[a, b]`: `p_x` is the integral of `ρ` over
region `x` of level `n`. -/
def densityDist (ρ : ℝ → ℝ) (a b : ℝ) (n : ℕ) : Qubits n → ℝ :=
  fun x => ∫ t in regionPt a b n (toNat x)..regionPt a b n (toNat x + 1), ρ t

/-! ## Claims -/

/-- **The regions and their masses** (Grover–Rudolph (2), (4)). The mass of the empty label is `1`;
masses are nonnegative; a region's mass is the sum of its halves' masses (`α_i + β_i = p_i^(m)`);
the masses of each level `m ≤ n` sum to `1`; at level `n` the mass is `p`; region `i` is the dyadic
interval `[i 2^{n-m}, (i+1) 2^{n-m})` of the integer `toNat`, and the left and right halves are the
integers `2i` and `2i + 1`. -/
def MassLaw : Prop :=
  ∀ (n : ℕ) (p : Qubits n → ℝ), IsDist p →
    (∀ i : Qubits 0, mass p i = 1) ∧
    (∀ (m : ℕ) (i : Qubits m), 0 ≤ mass p i) ∧
    (∀ m, m < n → ∀ i : Qubits m, mass p (push i 0) + mass p (push i 1) = mass p i) ∧
    (∀ m, m ≤ n → ∑ i : Qubits m, mass p i = 1) ∧
    (∀ i : Qubits n, mass p i = p i) ∧
    (∀ m, m ≤ n → ∀ i : Qubits m, mass p i =
      ∑ x, if toNat i * 2 ^ (n - m) ≤ toNat x ∧ toNat x < (toNat i + 1) * 2 ^ (n - m)
        then p x else 0) ∧
    ∀ (m : ℕ) (i : Qubits m) (b : Fin 2), toNat (push i b) = 2 * toNat i + (b : ℕ)

/-- **The discretization of a density** (Grover–Rudolph, the definition of `f(i)`, with the midpoint
of issue GR-1). For a nonnegative integrable density `ρ` with integral `1` on `[a, b]`, the
discretized `p` is a distribution, the mass of region `i` of level `m ≤ n` is the integral of `ρ`
over `[x_L^i, x_R^i]`, and for `m < n`
`f(i) = ∫_{x_L^i}^{(x_L^i + x_R^i)/2} ρ / ∫_{x_L^i}^{x_R^i} ρ`. -/
def DensityDiscretization : Prop :=
  ∀ (ρ : ℝ → ℝ) (a b : ℝ), a < b → IntervalIntegrable ρ MeasureTheory.volume a b →
    (∀ t ∈ Set.Icc a b, 0 ≤ ρ t) → ∫ t in a..b, ρ t = 1 → ∀ n : ℕ,
    IsDist (densityDist ρ a b n) ∧
    (∀ m, m ≤ n → ∀ i : Qubits m, mass (densityDist ρ a b n) i =
      ∫ t in regionPt a b m (toNat i)..regionPt a b m (toNat i + 1), ρ t) ∧
    ∀ m, m < n → ∀ i : Qubits m, condProb (densityDist ρ a b n) i =
      (∫ t in regionPt a b m (toNat i)..
          ((regionPt a b m (toNat i) + regionPt a b m (toNat i + 1)) / 2), ρ t) /
        ∫ t in regionPt a b m (toNat i)..regionPt a b m (toNat i + 1), ρ t

/-- **The angle** (Grover–Rudolph (3), (5), (6)). On a region with mass, `0 ≤ f(i) ≤ 1`,
`θ_i = arccos √f(i)` lies in `[0, π/2]`, `cos θ_i = √f(i)`, `sin θ_i = √(1 - f(i))`, and the rotation
splits the amplitude as in (3): `√(p_i^(m)) cos θ_i = √α_i`, `√(p_i^(m)) sin θ_i = √β_i`. On a
region with no mass, every angle `t` does the same (both sides are `0`). -/
def AngleIdentity : Prop :=
  ∀ (n : ℕ) (p : Qubits n → ℝ), IsDist p → ∀ m, m < n → ∀ i : Qubits m,
    (mass p i ≠ 0 →
      0 ≤ condProb p i ∧ condProb p i ≤ 1 ∧ 0 ≤ grAngle p i ∧ grAngle p i ≤ Real.pi / 2 ∧
      Real.cos (grAngle p i) = Real.sqrt (condProb p i) ∧
      Real.sin (grAngle p i) = Real.sqrt (1 - condProb p i) ∧
      Real.sqrt (mass p i) * Real.cos (grAngle p i) = Real.sqrt (mass p (push i 0)) ∧
      Real.sqrt (mass p i) * Real.sin (grAngle p i) = Real.sqrt (mass p (push i 1))) ∧
    (mass p i = 0 → ∀ t : ℝ,
      Real.sqrt (mass p i) * Real.cos t = Real.sqrt (mass p (push i 0)) ∧
      Real.sqrt (mass p i) * Real.sin t = Real.sqrt (mass p (push i 1)))

/-- **The exact recursion with the exact angle** (Grover–Rudolph (2)–(4) with the rotation of (6)).
`|ψ_0⟩` is the empty label with amplitude `1`, and `|ψ_n⟩` is (1). For every family `θ` of real
angles that is `θ_i` on the regions with mass, the unitary `∑_i |i⟩⟨i| ⊗ R_y(2θ m i)` (CROT's
`MultiplexedRotation`) maps `|ψ_m⟩|0⟩` to `|ψ_{m+1}⟩` for `m < n`; the amplitudes of `θ` are those of
`|ψ_m⟩` at every level `m ≤ n`. -/
def ExactRecursion : Prop :=
  ∀ (n : ℕ) (p : Qubits n → ℝ), IsDist p →
    psi p 0 = ket 0 ∧ psi p n = grState p ∧
    ∀ θ : ∀ m, Qubits m → ℝ, IsGRAngle p θ →
      (∀ m, m < n →
        KICKBACK.condOp (fun i : Qubits m => op1 (ryMat (2 * θ m i))) ∈
          unitaryGroup (Qubits (m + 1)) ℂ ∧
        act (KICKBACK.condOp (fun i : Qubits m => op1 (ryMat (2 * θ m i))))
            (tensor (psi p m) (ket ![0])) = psi p (m + 1)) ∧
      ∀ m, m ≤ n → treeState θ m = psi p m

/-- **The cost, from the program.** For all sizes: each box is called once forward and once
inverted, never in a controlled form; `2n` queries in all; `n d'` instructions are controlled `R_y`
gates, and all others are box calls; `2n + n d'` instructions in all. If a call of box `m` costs
`T m` gates, the program costs `n d' + 2 ∑_m T m` gates (QLSP's `gateCost`). -/
def Cost : Prop :=
  ∀ n d' w : ℕ,
    (∀ m : Fin n,
      Program.calls m Call.fwd (grProgram n d' w) = 1 ∧
      Program.calls m Call.inv (grProgram n d' w) = 1 ∧
      Program.calls m Call.ctrl (grProgram n d' w) = 0 ∧
      Program.calls m Call.ctrlInv (grProgram n d' w) = 0) ∧
    Program.queries (grProgram n d' w) = 2 * n ∧
    Circuit.count isProgCtrlRy (grProgram n d' w) = n * d' ∧
    (∀ i ∈ grProgram n d' w, i.gate.isRight = true ∨ isProgCtrlRy i.arity i.gate = true) ∧
    Circuit.size (grProgram n d' w) = 2 * n + n * d' ∧
    ∀ T : Fin n → ℕ, gateCost T (grProgram n d' w) = n * d' + 2 * ∑ m, T m

/-- **The run, for any angle registers.** For all sizes, all `F` and all boxes `U` computing `F`,
the program's operator is unitary; after `k ≤ n` levels from `|0⟩` it leaves
`∑_{x : Qubits k} A_x |x⟩|0⟩`, with the labels padded to `n` wires and angle and work registers in
`|0⟩`, where `A_x = treeAmp (regAngle F) k x`; the whole program leaves
`(∑_x A_x |x⟩) ⊗ |0⟩`. Angle and work return to `|0⟩` jointly with the target register. -/
def Run : Prop :=
  ∀ (n d' w : ℕ) (F : ∀ m, Qubits m → Qubits d') (U : ∀ m : Fin n, Op ((m : ℕ) + d' + w)),
    IsAngleBoxes F U →
    Program.eval U (grProgram n d' w) ∈ unitaryGroup (Qubits (n + (d' + w))) ℂ ∧
    (∀ (k : ℕ) (hk : k ≤ n),
      Program.run U (grLevels n d' w k hk) (ket 0) =
        ∑ x : Qubits k, (treeAmp (regAngle F) k x : ℂ) •
          ket (Fin.append (padZero n x) (0 : Qubits (d' + w)))) ∧
    Program.run U (grProgram n d' w) (ket 0) =
      tensor (treeState (regAngle F) n) (ket (0 : Qubits (d' + w)))

/-- **The exact preparation** (Grover–Rudolph (1)–(6)). For all sizes, every distribution `p`, and
all boxes `U` computing angle registers `F` whose angle is `θ_i` on every region with mass (free on
the others): after `k ≤ n` levels the program leaves `|ψ_k⟩` with the labels padded and angle and
work in `|0⟩`, the whole program leaves `(∑_x √p_x |x⟩) ⊗ |0⟩`, and its operator prepares
`∑_x √p_x |x⟩` in the sense of QLSP's `IsStatePrep`. -/
def ExactRun : Prop :=
  ∀ (n d' w : ℕ) (p : Qubits n → ℝ) (F : ∀ m, Qubits m → Qubits d')
    (U : ∀ m : Fin n, Op ((m : ℕ) + d' + w)),
    IsDist p → IsAngleBoxes F U → IsGRAngle p (regAngle F) →
    (∀ (k : ℕ) (hk : k ≤ n),
      Program.run U (grLevels n d' w k hk) (ket 0) =
        ∑ x : Qubits k, (Real.sqrt (mass p x) : ℂ) •
          ket (Fin.append (padZero n x) (0 : Qubits (d' + w)))) ∧
    Program.run U (grProgram n d' w) (ket 0) = tensor (grState p) (ket (0 : Qubits (d' + w))) ∧
    IsStatePrep (grState p) (Program.eval U (grProgram n d' w))

/-- **From a classical circuit to the boxes** (Grover–Rudolph, before (5): "Since `∫_a^b p(x)dx` is
efficiently computable classically, we can take an ancilla register … and construct a circuit which
efficiently performs the computation"), in relative form, with no claim about the integrator. There
is a constant `K` such that for all sizes, all angle registers `F` and all Boolean circuits `c m`
with `g` gates (item `ARITH`) computing `F (m + 1)` on the levels `m + 1` (level `0` has no input
and its angle is a constant, which `X` gates load), there are circuits `R m` of `X`, CNOT and Toffoli
gates with `|R m| ≤ K (g + d')` whose operators are boxes computing `F`, and the whole program then
costs at most `n d' + 2 n K (g + d')` gates. -/
def ClassicalBoxes : Prop :=
  ∃ K : ℕ, ∀ (n d' g : ℕ) (F : ∀ m, Qubits m → Qubits d')
    (c : ∀ m : ℕ, BoolCircuit (m + 1) d' g),
    (∀ (m : ℕ) (x : Qubits (m + 1)), (c m).eval x = F (m + 1) x) →
    ∃ R : ∀ m : Fin n, Circuit Gate ((m : ℕ) + d' + g),
      (∀ m : Fin n, ∀ i ∈ R m, InGateSet i) ∧
      (∀ m : Fin n, Circuit.size (R m) ≤ K * (g + d')) ∧
      IsAngleBoxes F (fun m => Circuit.eval (fun _ s => s.mat) (R m)) ∧
      gateCost (fun m => Circuit.size (R m)) (grProgram n d' g) ≤
        n * d' + 2 * (n * (K * (g + d')))

/-- The statement of item `GR`. -/
def Statement : Prop :=
  MassLaw ∧ DensityDiscretization ∧ AngleIdentity ∧ ExactRecursion ∧ Cost ∧ Run ∧ ExactRun ∧
    ClassicalBoxes

/-- **Not a claim of the source: this item's own local derivation** (`ITEM.md`, R9), for the library's
finite-precision edge `gr` → `fixedpoint` and HHL's issue HI6. If the angles of a family `θ` are
within `δ` of `θ_i` on the regions with mass, then `‖∑_x A_x|x⟩ - ∑_x √p_x|x⟩‖ ≤ n δ`. For the angle
registers `roundedBits`, the rounding error `δ` is `π/2^{d'}`, so the output of the program is within
`n π/2^{d'}` of `(∑_x √p_x |x⟩) ⊗ |0⟩`. -/
def RoundingError : Prop :=
  ∀ (n : ℕ) (p : Qubits n → ℝ), IsDist p →
    (∀ (θ : ∀ m, Qubits m → ℝ) (δ : ℝ), 0 ≤ δ →
      (∀ m, m < n → ∀ i : Qubits m, mass p i ≠ 0 → |θ m i - grAngle p i| ≤ δ) →
      ‖treeState θ n - grState p‖ ≤ n * δ) ∧
    ∀ (d' w : ℕ) (U : ∀ m : Fin n, Op ((m : ℕ) + d' + w)),
      IsAngleBoxes (roundedBits d' p) U →
      ‖Program.run U (grProgram n d' w) (ket 0) -
          tensor (grState p) (ket (0 : Qubits (d' + w)))‖ ≤ n * (Real.pi / 2 ^ d')

end

end QCertBench.GR
