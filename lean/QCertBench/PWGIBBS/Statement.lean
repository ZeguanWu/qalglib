import QCertBench.QPE.Statement
import QCertBench.CROT.Statement
import QCertBench.DENSITY.Statement
import QCertBench.MEDIAN.Statement

/-!
# PWGIBBS: Gibbs-state preparation by phase estimation (Poulin–Wocjan) (statement)

Item `PWGIBBS` (`items/PWGIBBS/ITEM.md`), library block `pwgibbs`, a target of the GIBBS family.
This file defines and states; it proves nothing. `QCertBench.PWGIBBS.Main` states
`statement : Statement`, which step 3 proves.

## Source

D. Poulin, P. Wocjan, *Sampling from the thermal quantum Gibbs state and evaluating partition
functions with a quantum computer*, PRL 103, 220502 (2009); arXiv:0905.2199**v2** (library source
`PW09`), main text pp. 1–4. Every formula below was checked against rendered pages (170 and 300 dpi)
on 2026-11-06. PW09 is a letter: most steps are stated with a citation or a one-line reason. The
claims below are those the main text derives (with the cited proofs it relies on: phase estimation,
item `QPE`; the median lemma of its Ref. [14], Nagaj–Wocjan–Zhang arXiv:0904.1549v1 Lemma 1). The
amplification step (Grover's algorithm, Ref. [6], and the fixed-point search of Refs. [7, 8]), the
roundoff and `|bad⟩` error analysis, the thermalization time `T_th(β)` and the partition-function
estimate by quantum counting (Ref. [4]) are not proved in the main text and are excluded
(`ITEM.md`, R1; issues GIBBS-4 to GIBBS-11).

* `Spectral`: `Z(β) = Tr e^{−βH} = ∑_a e^{−βE_a}` (p. 1), `ρ(β) = e^{−βH}/Z(β)` is a state,
  `Z(0) = D` (p. 2), and `U = e^{−iHt}` with `t = π/(4E_max)` (p. 2) is unitary with eigenvalues
  `e^{−itE_a} = e^{2πi(1 − E_a/(8E_max))}`.
* `Eq2`: Eq. (2), `Z(β_k) = Z(β_0) F_0 F_1 ⋯ F_{k−1}` with `Z(β_0) = D`.
* `FkExpect`: "`F_k = ∑_a (e^{−β_kE_a}/Z(β_k)) e^{−Δβ_kE_a} = ⟨e^{−Δβ_kH}⟩_{β_k}`" (p. 2).
* `Schedule`: "a polynomial-length cooling schedule can always be constructed by choosing
  `Δβ_k = log(2)/E_max`, which implies a cooling schedule of length `ℓ = E_max β/log 2`" with
  `F_k ≥ 1/2` (p. 2).
* `RelErr`: "If each ratio `F_k` is evaluated within accuracy `ε/ℓ`, the resulting relative error on
  `Z(β)` will be `O(ε)`" (p. 2).
* `Marked`: Eq. (3), the purified marked Gibbs state `|β⟩`, a unit vector whose "reduced system
  density matrix [is] equal to the Gibbs state" (p. 3).
* `QPEMark`: "prepare the system and scratchpad in any maximally entangled state
  `D^{−1/2} ∑_a |a⟩ ⊗ |φ_a⟩` and then apply QPE to the system register (ignoring fluctuations of
  `f`)" to obtain `|β_0⟩` (p. 3): the run of QPE's program on that state, and `|β_0⟩` exactly when
  the energies lie on the register's grid.
* `Rotation`: Eqs. (4), (5) and (7): the ancilla rotated by `θ(E, Δβ) = arcsin(e^{−ΔβE/2})`
  conditioned on the energy register, and its `|0⟩` branch `√(Z(β')/Z(β)) |β'⟩|0⟩`, with squared
  norm `Z(β')/Z(β)`; (7) with `Δβ_k = β_{k+1} − β_k` (printed `Δβ_{k+1}`, issue GIBBS-5).
* `Ideal`: the two steps together: QPE on the maximally entangled state, then the rotation, gives
  Eq. (4), and its `|0⟩` branch is `√(Z(β)/D) |β⟩|0⟩` (Eq. (5)).
* `Fejer`: `|f(E, E_a)|²`, the probability that QPE reads `E` (p. 2), in the form the transform
  gives: `sin²((E−E_a)/E_max · π/8 · 2^m) / (2^{2m} sin²((E−E_a)/E_max · π/8))`; the printed
  `sin(… π/4 · 2^m)/sin(… π/4)` is false (issue GIBBS-6).
* `Window`: "if we use an `(m + 4)`-qubit energy register—the probability that the estimated
  energy `E` deviates from its true value `E_a` by more [than the window] will be less than `1/16`
  [15]" (p. 3), with the window `2π·2^{−m}/t = 8E_max 2^{−m}` that phase estimation gives (printed
  `2^{−m}/t`, issue GIBBS-7).
* `MedianTail`, `Runs`, `BadWeight`: "we can perform `η` independent QPE procedures and compute the
  median `M` of the `η` results. The probability that this median value deviates from the true
  energy by more than [the window] is less than `2^{−η}` [14]" (p. 3), and Eq. (6)'s
  `⟨bad|bad⟩ ≤ 2^{−η}`: the `η` runs of QPE's program on the purified maximally mixed state, and the
  squared norm of the part whose median misses the window.
* `Uses`: "The central gate applies `r` repetitions of the time evolution operator `U` … Since `r`
  can be as large as `2^m − 1`, the running time of this procedure is `2^m`" (p. 2), counted from
  the program.

## Model (each point is a reading choice listed in `ITEM.md`)

* **System.** `q` qubits, `D = 2^q` (PW09: `n` particles of dimension `d`; the qubit case `d = 2`,
  R2). `H` is any operator on them with an orthonormal eigenbasis `u a` (`H|a⟩ = E_a|a⟩`, indexed
  by the `D` labels `a`), and `0 < H < E_max` is `0 < E_a < E_max` for every `a` (`Spec`). `H` is
  then Hermitian. `k`-locality is not used by any claim (R3).
* **`U = e^{−iHt}`**, `t = π/(4E_max)`, is the matrix exponential (`NormedSpace.exp`, as HAMSIM).
  It is an oracle: the cost counts its uses (R4). In QPE's program the target register is the system
  and the scratchpad (`q + s` qubits), and device `j` performs controlled-`(U ⊗ I)^{2^j}`, counted as
  `2^j` uses of `U` (`uUses`).
* **Registers.** QPE's estimate register (`m` qubits) comes first, then the system, then the
  scratchpad (`s` qubits); the ancilla is inserted after the energy register (`addAnc`). PW09 orders
  them `|a⟩ ⊗ |φ_a⟩ ⊗ |E_a⟩ ⊗ |θ⟩` (R5).
* **Energy reading** (`enRead`). QPE estimates the phase `1 − E_a/(8E_max)` of
  `e^{−itE_a} = e^{2πi(1 − tE_a/(2π))}` as `x/2^m`; the register `x` is read as the energy
  `8E_max·r` with `r` the representative of `−x/2^m` in `[−1/2, 1/2)`. This is PW09's grid
  `E ∈ (8E_max/2^m)·{0, 1, …, 2^m − 1}` with its upper half `[4E_max, 8E_max)` read as negative
  energies, which is the same reading modulo the phase's period `8E_max` (R6).
* **The rotation** (`rotOp`) is CROT's multiplexed rotation `∑_x |x⟩⟨x| ⊗ R_y(2(π/2 − θ(E(x), β)))`
  on the energy register and the ancilla, identity on the rest, so `|x⟩|0⟩ ↦ |x⟩|θ(E(x), β)⟩` with
  PW09's `|θ⟩ = sin θ|0⟩ + cos θ|1⟩`. For a negative reading Mathlib's `arcsin` gives `π/2`, so the
  amplitude is `1` (R7).
* **Median** (`medianBad`). The `η` readings' median is MEDIAN's `IsMedian`; the event is that some
  median misses the window, as MEDIAN states it. PW09's `m`-qubit median register and its coherent
  circuit are not modeled (R8).
* **Runs** (`runs`). Run `k + 1` is QPE's program on a fresh `m'`-qubit energy register and all
  earlier wires as its target; its devices perform controlled-`(I ⊗ U ⊗ I)^{2^j}` (identity on the
  earlier energy registers and the scratchpad), which is controlled-`U^{2^j}` on the system (R9).
-/

namespace QCertBench.PWGIBBS

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE Matrix

noncomputable section

/-! ## The Hamiltonian, `Z(β)`, `ρ(β)` and `U` -/

/-- **PW09 p. 2.** `H` acts on `q` qubits (`D = 2^q`), `u` is an orthonormal eigenbasis,
`H|a⟩ = E_a|a⟩`, and `0 < H < E_max`: `0 < E_a < E_max` for every `a`. -/
def Spec (q : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q)) (E : Qubits q → ℝ)
    (Emax : ℝ) : Prop :=
  (∀ a, act H (u a) = (E a : ℂ) • u a) ∧ ∀ a, 0 < E a ∧ E a < Emax

/-- `e^{−βH}`. -/
def boltz {q : ℕ} (H : Op q) (β : ℝ) : Op q :=
  NormedSpace.exp ((-(β : ℂ)) • H)

/-- **PW09 p. 1.** The partition function `Z(β) = Tr e^{−βH}` (its real part; `Spectral` shows the
trace is real). -/
def partZ {q : ℕ} (H : Op q) (β : ℝ) : ℝ :=
  (Matrix.trace (boltz H β)).re

/-- **PW09 p. 1.** The Gibbs state `ρ(β) = e^{−βH}/Z(β)`. -/
def gibbs {q : ℕ} (H : Op q) (β : ℝ) : Op q :=
  ((partZ H β : ℂ))⁻¹ • boltz H β

/-- **PW09 p. 2.** `t = π/(4E_max)`. -/
def tPW (Emax : ℝ) : ℝ :=
  Real.pi / (4 * Emax)

/-- **PW09 p. 2.** `U = e^{−iHt}` with `t = π/(4E_max)`. -/
def evolU {q : ℕ} (H : Op q) (Emax : ℝ) : Op q :=
  NormedSpace.exp ((-(Complex.I * (tPW Emax : ℂ))) • H)

/-- The phase of `e^{−itE} = e^{2πi(1 − E/(8E_max))}` that QPE estimates. -/
def phaseOf (Emax E : ℝ) : ℝ :=
  1 - E / (8 * Emax)

/-! ## Registers and states -/

/-- **The energy reading** (R6): the `m`-qubit register `x` holds the energy `8E_max · r`, where
`r = −x/2^m − round(−x/2^m) ∈ [−1/2, 1/2)`. -/
def enRead (Emax : ℝ) (m : ℕ) (x : Qubits m) : ℝ :=
  8 * Emax * (-(toNat x : ℝ) / 2 ^ m - round (-(toNat x : ℝ) / 2 ^ m))

/-- **PW09 p. 3.** "any maximally entangled state `D^{−1/2} ∑_a |a⟩ ⊗ |φ_a⟩`" of the system and
the scratchpad, written in the eigenbasis `u`. -/
def maxEnt {q s : ℕ} (u : OrthonormalBasis (Qubits q) ℂ (State q)) (φ : Qubits q → State s) :
    State (q + s) :=
  ∑ a, ((Real.sqrt (2 ^ q) : ℝ) : ℂ)⁻¹ • tensor (u a) (φ a)

/-- **PW09 Eq. (3).** The purified marked Gibbs state
`|β⟩ = ∑_a √(e^{−βE_a}/Z(β)) |E_a⟩ ⊗ |a⟩ ⊗ |φ_a⟩`, with the energy register first; `r a` is the
register label that holds `E_a`. -/
def marked {q s : ℕ} (m : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q))
    (E : Qubits q → ℝ) (φ : Qubits q → State s) (r : Qubits q → Qubits m) (β : ℝ) :
    State (m + (q + s)) :=
  ∑ a, ((Real.sqrt (Real.exp (-(β * E a)) / partZ H β) : ℝ) : ℂ) •
    tensor (ket (r a)) (tensor (u a) (φ a))

/-- Appending the ancilla qubit in `|0⟩` after the energy register:
`|x⟩|y⟩ ↦ |x⟩|0⟩|y⟩`, extended linearly. -/
def addAnc (m n : ℕ) (ψ : State (m + n)) : State (m + (1 + n)) :=
  ∑ x : Qubits m, ∑ y : Qubits n,
    ψ (Fin.append x y) • tensor (ket x) (tensor (ket ![0]) (ket y))

/-- **PW09 p. 3.** `θ(E, β) = arcsin(e^{−βE/2})`. -/
def theta (E β : ℝ) : ℝ :=
  Real.arcsin (Real.exp (-(β * E) / 2))

/-- **PW09 below (5).** `|θ⟩ = sin θ|0⟩ + cos θ|1⟩`. -/
def thetaKet (θ : ℝ) : State 1 :=
  (Real.sin θ : ℂ) • ket ![0] + (Real.cos θ : ℂ) • ket ![1]

/-- **The conditioned rotation** (PW09 p. 3: "an ancillary qubit initially in the state `|0⟩` that
we rotated by an angle `θ(E, β)` conditioned on the energy register"): KICKBACK's `condOp` of
`x ↦ R_y(2(π/2 − θ(E(x), β))) ⊗ I`, on the energy register, the ancilla and `n` further qubits. On
the energy register and the ancilla it is CROT's multiplexed rotation. -/
def rotOp (m n : ℕ) (en : Qubits m → ℝ) (β : ℝ) : Op (m + (1 + n)) :=
  KICKBACK.condOp fun x =>
    DENSITY.kron (op1 (ryMat (2 * (Real.pi / 2 - theta (en x) β)))) (1 : Op n)

/-- **PW09 p. 3.** `Π₀ = I ⊗ |0⟩⟨0| ⊗ I`: the ancilla in `|0⟩`. -/
def piZero (m n : ℕ) : Op (m + (1 + n)) :=
  DENSITY.kron (1 : Op m) (DENSITY.kron (proj ![0]) (1 : Op n))

/-! ## Repeated phase estimation -/

/-- The number of wires after `k` runs of phase estimation with `m'`-qubit energy registers on an
`n`-qubit target: the `k` energy registers, newest first, then the target. -/
def wires (m' n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => m' + wires m' n k

/-- The target operator as run `k + 1` sees it: `V` on the target, the identity on the `k` earlier
energy registers. -/
def liftOp (m' n : ℕ) (V : Op n) : (k : ℕ) → Op (wires m' n k)
  | 0 => V
  | k + 1 => DENSITY.kron (1 : Op m') (liftOp m' n V k)

/-- **`k` runs of QPE's program** (PW09 p. 3, "`η` independent QPE procedures"): run `k + 1` is
`qpeProgram m'` on a fresh energy register in `|0⟩` and, as its target, all earlier wires, with the
devices `W k`. -/
def runs (m' n : ℕ) (W : (k : ℕ) → Fin m' → Op (1 + wires m' n k)) (ψ : State n) :
    (k : ℕ) → State (wires m' n k)
  | 0 => ψ
  | k + 1 => (qpeProgram m' (wires m' n k)).run (W k) (tensor (ket 0) (runs m' n W ψ k))

/-- The basis vector `|x_k⟩ ⋯ |x_1⟩ ⊗ v` after `k` runs (`x i` is the outcome of run `i + 1`). -/
def chain (m' n : ℕ) (v : State n) : (k : ℕ) → (Fin k → Qubits m') → State (wires m' n k)
  | 0, _ => v
  | k + 1, x => tensor (ket (x (Fin.last k))) (chain m' n v k fun i => x i.castSucc)

/-- The amplitude of the outcomes `x` of `η` runs on the eigencomponent `a` of the purified
maximally mixed state: `D^{−1/2} ∏_i a_{x_i}(1 − E_a/(8E_max))`, with QPE's amplitude `amp`. -/
def runCoeff (q m' : ℕ) (Emax Ea : ℝ) (η : ℕ) (x : Fin η → Qubits m') : ℂ :=
  ((Real.sqrt (2 ^ q) : ℝ) : ℂ)⁻¹ * ∏ i, amp m' (phaseOf Emax Ea) (toNat (x i))

/-- **The bad event of PW09 Eq. (6)** for `η` runs with `(m + 4)`-qubit registers: some median of
the `η` energy readings misses `E_a` by more than the window `8E_max/2^m = 2π·2^{−m}/t`. -/
def medianBad (Emax Ea : ℝ) (m η : ℕ) (x : Fin η → Qubits (m + 4)) : Prop :=
  ∃ med : ℝ, MEDIAN.IsMedian (fun i => enRead Emax (m + 4) (x i)) med ∧
    8 * Emax / 2 ^ m < |med - Ea|

/-- The uses of `U` in a phase-estimation program: device `j` performs controlled-`U^{2^j}`, which
counts as `2^j` uses (PW09: "`r` repetitions of the time evolution operator `U`"). -/
def uUses {m n : ℕ} (P : QPEProgram m n) : ℕ :=
  ∑ j : Fin m, 2 ^ (j : ℕ) * P.calls j Call.fwd

/-! ## Claims -/

/-- **`Z`, `ρ` and `U` in the eigenbasis** (PW09 pp. 1–2). `e^{−βH} = ∑_a e^{−βE_a}|a⟩⟨a|`;
`Z(β) = Tr e^{−βH} = ∑_a e^{−βE_a} > 0`; `Z(0) = D`; `ρ(β)` is a density operator; `U` is unitary
and `U|a⟩ = e^{−itE_a}|a⟩ = e^{2πi(1 − E_a/(8E_max))}|a⟩` with `0 ≤ 1 − E_a/(8E_max) < 1`. -/
def Spectral : Prop :=
  ∀ (q : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q)) (E : Qubits q → ℝ)
    (Emax : ℝ), Spec q H u E Emax →
    (∀ β : ℝ, boltz H β = ∑ a, (Real.exp (-(β * E a)) : ℂ) • DENSITY.ketbra (u a)) ∧
    (∀ β : ℝ, Matrix.trace (boltz H β) = (partZ H β : ℂ) ∧
      partZ H β = ∑ a, Real.exp (-(β * E a)) ∧ 0 < partZ H β) ∧
    partZ H 0 = 2 ^ q ∧
    (∀ β : ℝ, DENSITY.IsDensity (gibbs H β)) ∧
    evolU H Emax ∈ unitaryGroup (Qubits q) ℂ ∧
    ∀ a, act (evolU H Emax) (u a) = Complex.exp (-(Complex.I * ((tPW Emax * E a : ℝ) : ℂ))) • u a ∧
      act (evolU H Emax) (u a) =
        Complex.exp (2 * Real.pi * Complex.I * (phaseOf Emax (E a) : ℂ)) • u a ∧
      0 ≤ phaseOf Emax (E a) ∧ phaseOf Emax (E a) < 1

/-- **PW09 Eq. (2).** For any schedule with `β_0 = 0`,
`Z(β_k) = Z(β_0) F_0 ⋯ F_{k−1} = D ∏_{j<k} Z(β_{j+1})/Z(β_j)`. -/
def Eq2 : Prop :=
  ∀ (q : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q)) (E : Qubits q → ℝ)
    (Emax : ℝ), Spec q H u E Emax →
    ∀ b : ℕ → ℝ, b 0 = 0 → ∀ k : ℕ,
      partZ H (b k) = 2 ^ q * ∏ j ∈ Finset.range k, partZ H (b (j + 1)) / partZ H (b j)

/-- **PW09 p. 2.** `F = Z(β')/Z(β) = ∑_a (e^{−βE_a}/Z(β)) e^{−(β'−β)E_a} = Tr(ρ(β) e^{−(β'−β)H})`. -/
def FkExpect : Prop :=
  ∀ (q : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q)) (E : Qubits q → ℝ)
    (Emax : ℝ), Spec q H u E Emax →
    ∀ b b' : ℝ,
      partZ H b' / partZ H b =
        ∑ a, Real.exp (-(b * E a)) / partZ H b * Real.exp (-((b' - b) * E a)) ∧
      partZ H b' / partZ H b = (Matrix.trace (gibbs H b * boltz H (b' - b))).re

/-- **PW09 p. 2, the cooling schedule.** A step `0 ≤ Δ ≤ ln 2/E_max` keeps `F ≥ 1/2`; for
`β > 0`, the schedule `β_k = min(k ln 2/E_max, β)`, `k = 0, …, ℓ`, with `ℓ = ⌈E_max β/ln 2⌉`
(R10), starts at `0`, ends at `β`, increases strictly, and has every `F_k ≥ 1/2`. -/
def Schedule : Prop :=
  ∀ (q : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q)) (E : Qubits q → ℝ)
    (Emax : ℝ), Spec q H u E Emax →
    (∀ b Δ : ℝ, 0 ≤ Δ → Δ ≤ Real.log 2 / Emax → 1 / 2 ≤ partZ H (b + Δ) / partZ H b) ∧
    ∀ β : ℝ, 0 < β →
      let Δ := Real.log 2 / Emax
      let ℓ := ⌈Emax * β / Real.log 2⌉₊
      let sch : ℕ → ℝ := fun k => min (k * Δ) β
      sch 0 = 0 ∧ sch ℓ = β ∧ (∀ k < ℓ, sch k < sch (k + 1)) ∧
        ∀ k < ℓ, 1 / 2 ≤ partZ H (sch (k + 1)) / partZ H (sch k)

/-- **PW09 p. 2.** "If each ratio `F_k` is evaluated within accuracy `ε/ℓ`, the resulting relative
error on `Z(β)` will be `O(ε)`": with a constant `C` chosen first, for every schedule with
`β_0 = 0` and every `F_k ≥ 1/2`, estimates `F̂_k` within `ε/ℓ` (`0 < ε ≤ 1`, R11) give
`|D ∏_k F̂_k − Z(β_ℓ)| ≤ C ε Z(β_ℓ)`. -/
def RelErr : Prop :=
  ∃ C : ℝ, ∀ (q : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q))
    (E : Qubits q → ℝ) (Emax : ℝ), Spec q H u E Emax →
    ∀ (ℓ : ℕ) (b : ℕ → ℝ) (Fhat : ℕ → ℝ) (ε : ℝ), 1 ≤ ℓ → 0 < ε → ε ≤ 1 → b 0 = 0 →
      (∀ k < ℓ, 1 / 2 ≤ partZ H (b (k + 1)) / partZ H (b k)) →
      (∀ k < ℓ, |Fhat k - partZ H (b (k + 1)) / partZ H (b k)| ≤ ε / ℓ) →
      |2 ^ q * ∏ k ∈ Finset.range ℓ, Fhat k - partZ H (b ℓ)| ≤ C * ε * partZ H (b ℓ)

/-- **PW09 Eq. (3) and "purified".** For an orthonormal scratchpad family `φ` and any labels `r`,
`|β⟩` is a unit vector, and tracing out the energy register and the scratchpad leaves `ρ(β)`. -/
def Marked : Prop :=
  ∀ (q s m : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q)) (E : Qubits q → ℝ)
    (Emax : ℝ) (φ : Qubits q → State s) (r : Qubits q → Qubits m) (β : ℝ),
    Spec q H u E Emax → Orthonormal ℂ φ → 0 ≤ β →
    ‖marked m H u E φ r β‖ = 1 ∧
      DENSITY.trB (m := q) (n := s)
          (DENSITY.trA (m := m) (n := q + s) (DENSITY.ketbra (marked m H u E φ r β))) =
        gibbs H β

/-- **PW09 p. 3, phase estimation on the maximally entangled state.** With device `j` performing
controlled-`(U ⊗ I)^{2^j}`, QPE's program gives
`D^{−1/2} ∑_a (∑_x a_x(1 − E_a/(8E_max))|x⟩) ⊗ |a⟩ ⊗ |φ_a⟩`; and "ignoring fluctuations of `f`"
(R12: every `E_a` on the grid `8E_max j/2^m`), it gives `|β_0⟩` exactly, with labels `r a` that
`enRead` reads as `E_a`. -/
def QPEMark : Prop :=
  ∀ (q s m : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q)) (E : Qubits q → ℝ)
    (Emax : ℝ) (φ : Qubits q → State s) (W : Fin m → Op (1 + (q + s))),
    Spec q H u E Emax →
    (∀ j : Fin m, W j = controlled (DENSITY.kron (evolU H Emax) (1 : Op s) ^ 2 ^ (j : ℕ))) →
    (qpeProgram m (q + s)).run W (tensor (ket 0) (maxEnt u φ)) =
        ∑ a, ((Real.sqrt (2 ^ q) : ℝ) : ℂ)⁻¹ •
          tensor (∑ x : Qubits m, amp m (phaseOf Emax (E a)) (toNat x) • ket x)
            (tensor (u a) (φ a)) ∧
      ((∀ a, ∃ j : ℕ, E a = 8 * Emax * j / 2 ^ m) →
        ∃ r : Qubits q → Qubits m, (∀ a, enRead Emax m (r a) = E a) ∧
          (qpeProgram m (q + s)).run W (tensor (ket 0) (maxEnt u φ)) = marked m H u E φ r 0)

/-- **PW09 Eqs. (4), (5) and (7)** (with `Δβ_k = β_{k+1} − β_k`, issue GIBBS-5). For labels `r`
read as the energies (`en (r a) = E_a`) and `0 ≤ β ≤ β'`: rotating the ancilla of `|β⟩|0⟩` by
`θ(E, β' − β)` gives `∑_a √(e^{−βE_a}/Z(β)) |E_a⟩|θ(E_a, β' − β)⟩|a⟩|φ_a⟩`; its `|0⟩` branch is
`√(Z(β')/Z(β)) |β'⟩|0⟩`, of squared norm `Z(β')/Z(β)` (for orthonormal `φ`). Eqs. (4)–(5) are
`β = 0`, where `Z(0) = D`. -/
def Rotation : Prop :=
  ∀ (q s m : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q)) (E : Qubits q → ℝ)
    (Emax : ℝ) (φ : Qubits q → State s) (r : Qubits q → Qubits m) (en : Qubits m → ℝ) (b b' : ℝ),
    Spec q H u E Emax → Orthonormal ℂ φ → (∀ a, en (r a) = E a) → 0 ≤ b → b ≤ b' →
    act (rotOp m (q + s) en (b' - b)) (addAnc m (q + s) (marked m H u E φ r b)) =
        ∑ a, ((Real.sqrt (Real.exp (-(b * E a)) / partZ H b) : ℝ) : ℂ) •
          tensor (ket (r a)) (tensor (thetaKet (theta (E a) (b' - b))) (tensor (u a) (φ a))) ∧
      act (piZero m (q + s))
          (act (rotOp m (q + s) en (b' - b)) (addAnc m (q + s) (marked m H u E φ r b))) =
        ((Real.sqrt (partZ H b' / partZ H b) : ℝ) : ℂ) •
          addAnc m (q + s) (marked m H u E φ r b') ∧
      ‖act (piZero m (q + s))
          (act (rotOp m (q + s) en (b' - b)) (addAnc m (q + s) (marked m H u E φ r b)))‖ ^ 2 =
        partZ H b' / partZ H b

/-- **PW09 Eqs. (4)–(5) from the start** ("ignoring fluctuations", R12). QPE on the maximally
entangled state, the ancilla appended in `|0⟩`, and the rotation by `θ(E, β)` (`0 ≤ β`) give
`|Ψ⟩ = D^{−1/2} ∑_a |E_a⟩|θ(E_a, β)⟩|a⟩|φ_a⟩` (Eq. (4)); `Π₀|Ψ⟩ = √(Z(β)/D) |β⟩|0⟩` (Eq. (5)),
of squared norm `Z(β)/D`. -/
def Ideal : Prop :=
  ∀ (q s m : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q)) (E : Qubits q → ℝ)
    (Emax : ℝ) (φ : Qubits q → State s) (W : Fin m → Op (1 + (q + s))) (β : ℝ),
    Spec q H u E Emax → Orthonormal ℂ φ → 0 ≤ β →
    (∀ a, ∃ j : ℕ, E a = 8 * Emax * j / 2 ^ m) →
    (∀ j : Fin m, W j = controlled (DENSITY.kron (evolU H Emax) (1 : Op s) ^ 2 ^ (j : ℕ))) →
    ∃ r : Qubits q → Qubits m, (∀ a, enRead Emax m (r a) = E a) ∧
      act (rotOp m (q + s) (enRead Emax m) β)
          (addAnc m (q + s) ((qpeProgram m (q + s)).run W (tensor (ket 0) (maxEnt u φ)))) =
        ∑ a, ((Real.sqrt (2 ^ q) : ℝ) : ℂ)⁻¹ •
          tensor (ket (r a)) (tensor (thetaKet (theta (E a) β)) (tensor (u a) (φ a))) ∧
      act (piZero m (q + s)) (act (rotOp m (q + s) (enRead Emax m) β)
          (addAnc m (q + s) ((qpeProgram m (q + s)).run W (tensor (ket 0) (maxEnt u φ))))) =
        ((Real.sqrt (partZ H β / 2 ^ q) : ℝ) : ℂ) • addAnc m (q + s) (marked m H u E φ r β) ∧
      ‖act (piZero m (q + s)) (act (rotOp m (q + s) (enRead Emax m) β)
          (addAnc m (q + s) ((qpeProgram m (q + s)).run W (tensor (ket 0) (maxEnt u φ)))))‖ ^ 2 =
        partZ H β / 2 ^ q

/-- **PW09 p. 2, `|f(E, E_a)|²`** (issue GIBBS-6). The probability `|a_x|²` that QPE's register
holds `x`, read as `E = enRead x`, on the eigenvector of energy `E_a`: with
`d = (E − E_a)/E_max` and `sin(πd/8) ≠ 0`, it is `sin²(πd/8 · 2^m) / (2^{2m} sin²(πd/8))`. -/
def Fejer : Prop :=
  ∀ (Emax Ea : ℝ) (m : ℕ) (x : Qubits m), 0 < Emax →
    Real.sin (Real.pi / 8 * ((enRead Emax m x - Ea) / Emax)) ≠ 0 →
    ‖amp m (phaseOf Emax Ea) (toNat x)‖ ^ 2 =
      Real.sin (Real.pi / 8 * ((enRead Emax m x - Ea) / Emax) * 2 ^ m) ^ 2 /
        ((2 ^ m) ^ 2 * Real.sin (Real.pi / 8 * ((enRead Emax m x - Ea) / Emax)) ^ 2)

/-- **PW09 p. 3, the `(m + 4)`-qubit register** (with its Ref. [15]; issue GIBBS-7). For
`0 < E_a < E_max` and `m ≥ 2`, the outcomes whose reading misses `E_a` by more than
`8E_max/2^m = 2π·2^{−m}/t` have total probability at most `1/16`. -/
def Window : Prop :=
  ∀ (Emax Ea : ℝ) (m : ℕ), 0 < Ea → Ea < Emax → 2 ≤ m →
    ∑ x ∈ Finset.univ.filter
        (fun x : Qubits (m + 4) => 8 * Emax / 2 ^ m < |enRead Emax (m + 4) x - Ea|),
      ‖amp (m + 4) (phaseOf Emax Ea) (toNat x)‖ ^ 2 ≤ 1 / 16

open scoped Classical in
/-- **PW09 p. 3, the median of `η` runs** (with its Ref. [14], NWZ Lemma 1). For `0 < E_a < E_max`,
`m ≥ 2` and `η ≥ 1`, under the product of the `η` runs' outcome probabilities the event that some
median of the readings misses `E_a` by more than the window has probability less than `2^{−η}`;
the other outcomes have probability more than `1 − 2^{−η}`. -/
def MedianTail : Prop :=
  ∀ (Emax Ea : ℝ) (m η : ℕ), 0 < Ea → Ea < Emax → 2 ≤ m → 1 ≤ η →
    ∑ x ∈ Finset.univ.filter (medianBad Emax Ea m η),
        ∏ i, ‖amp (m + 4) (phaseOf Emax Ea) (toNat (x i))‖ ^ 2 < (1 / 2) ^ η ∧
      1 - (1 / 2) ^ η < ∑ x ∈ Finset.univ.filter (fun x => ¬ medianBad Emax Ea m η x),
        ∏ i, ‖amp (m + 4) (phaseOf Emax Ea) (toNat (x i))‖ ^ 2

/-- **PW09 p. 3, `η` runs of QPE on the purified maximally mixed state.** With the devices of run
`k + 1` performing controlled-`(I ⊗ U ⊗ I)^{2^j}`, the state after `η` runs is
`∑_a ∑_x D^{−1/2} ∏_i a_{x_i}(1 − E_a/(8E_max)) |x_η⟩ ⋯ |x_1⟩|a⟩|φ_a⟩`. -/
def Runs : Prop :=
  ∀ (q s m' η : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q)) (E : Qubits q → ℝ)
    (Emax : ℝ) (φ : Qubits q → State s) (W : (k : ℕ) → Fin m' → Op (1 + wires m' (q + s) k)),
    Spec q H u E Emax →
    (∀ (k : ℕ) (j : Fin m'), W k j =
      controlled (liftOp m' (q + s) (DENSITY.kron (evolU H Emax) (1 : Op s)) k ^ 2 ^ (j : ℕ))) →
    runs m' (q + s) W (maxEnt u φ) η =
      ∑ a, ∑ x : Fin η → Qubits m',
        runCoeff q m' Emax (E a) η x • chain m' (q + s) (tensor (u a) (φ a)) η x

open scoped Classical in
/-- **PW09 Eq. (6), `⟨bad|bad⟩ ≤ 2^{−η}`.** For orthonormal `φ`, `m ≥ 2` and `η ≥ 1`, the part of the
state after `η` runs (`Runs`, `(m + 4)`-qubit registers) whose median misses the window has squared
norm less than `2^{−η}`. -/
def BadWeight : Prop :=
  ∀ (q s m η : ℕ) (H : Op q) (u : OrthonormalBasis (Qubits q) ℂ (State q)) (E : Qubits q → ℝ)
    (Emax : ℝ) (φ : Qubits q → State s),
    Spec q H u E Emax → Orthonormal ℂ φ → 2 ≤ m → 1 ≤ η →
    ‖∑ a, ∑ x ∈ Finset.univ.filter (medianBad Emax (E a) m η),
        runCoeff q (m + 4) Emax (E a) η x • chain (m + 4) (q + s) (tensor (u a) (φ a)) η x‖ ^ 2 <
      (1 / 2) ^ η

/-- **PW09 p. 2, the cost of QPE in uses of `U`.** The program `qpeProgram m` uses `U` exactly
`2^m − 1` times; `η` runs with `m'`-qubit registers use it `η(2^{m'} − 1)` times. -/
def Uses : Prop :=
  (∀ m n : ℕ, uUses (qpeProgram m n) = 2 ^ m - 1) ∧
    ∀ m' n η : ℕ, ∑ k ∈ Finset.range η, uUses (qpeProgram m' (wires m' n k)) = η * (2 ^ m' - 1)

/-- The statement of item `PWGIBBS`. -/
def Statement : Prop :=
  Spectral ∧ Eq2 ∧ FkExpect ∧ Schedule ∧ RelErr ∧ Marked ∧ QPEMark ∧ Rotation ∧ Ideal ∧ Fejer ∧
    Window ∧ MedianTail ∧ Runs ∧ BadWeight ∧ Uses

end

end QCertBench.PWGIBBS
