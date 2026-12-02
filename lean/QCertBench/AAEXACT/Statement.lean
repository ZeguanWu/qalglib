import QCertBench.PHASEREFL.Statement

/-!
# AAEXACT: exact amplitude amplification with known success probability (statement)

Item `AAEXACT` (`items/AAEXACT/ITEM.md`), library block `aaexact`, a target of the AA family. It
uses the blocks `aa` (item `AA`: the query model, `aaProgram`, the rotation `sin((2m + 1)θ)`),
`circuit` (item `CIRCUIT`: the one-qubit rotation `R_y`) and, for Method 2, `phaserefl` (item
`PHASEREFL`: `S_χ(φ)`, `S₀(ϕ)`, `Q(𝒜, χ, ϕ, φ)` and Lemma 5). This file defines and states; it
proves nothing. `QCertBench.AAEXACT.Main` states `statement : Statement`.

## Source

G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum amplitude amplification and estimation*,
Contemp. Math. 305 (2002), arXiv:quant-ph/0005055v1 (library source `BHMT`, registry key
`arxiv:quant-ph/0005055`), §2.1, pp. 10–12:
* p. 10: "We now consider the situation where the success probability `a` of the quantum algorithm
  `𝒜` is known. If `a = 0` or `a = 1`, then amplitude amplification will not change the success
  probability, so in the rest of this section, we assume that `0 < a < 1`." "We now describe 2
  optimal methods for obtaining this, but other approaches are possible."
* p. 10, Method 1: "By Equation 8, if we measure the state `Q^m 𝒜|0⟩`, then the outcome is good
  with probability `sin²((2m + 1)θ_a)`. In particular, if `m̃ = π/4θ_a − 1/2` happens to be an
  integer, then we would succeed with certainty after `m̃` applications of `Q`. In general,
  `m̄ = ⌈m̃⌉` iterations is a fraction of 1 iteration too many, but we can compensate for that by
  choosing `θ̄_a = π/(4m̄ + 2)`, an angle slightly smaller than `θ_a`. Any quantum algorithm that
  succeeds with probability `ā` such that `sin²(θ̄_a) = ā`, will succeed with certainty after `m̄`
  iterations of amplitude amplification. Given `𝒜` and its initial success probability `a`, it is
  easy to construct a new quantum algorithm that succeeds with probability `ā ≤ a`:"
* p. 11: "Let `ℬ` denote the quantum algorithm that takes a single qubit in the initial state `|0⟩`
  and rotates it to the superposition `√(1 − ā/a)|0⟩ + √(ā/a)|1⟩`. Apply both `𝒜` and `ℬ`, and
  define a good solution as one in which `𝒜` produces a good solution, and the outcome of `ℬ` is
  the state `|1⟩`. Theorem 4 follows."
* **Theorem 4** (Quadratic speedup with known `a`): "Let `𝒜` be any quantum algorithm that uses no
  measurements, and let `χ : ℤ → {0, 1}` be any Boolean function. There exists a quantum algorithm
  that given the initial success probability `a > 0` of `𝒜`, finds a good solution with certainty
  using a number of applications of `𝒜` and `𝒜⁻¹` which is in `Θ(1/√a)` in the worst case."
* pp. 11–12, Method 2: Eq. (10) and Lemma 5 (item `PHASEREFL`); "Let `m̃ = π/4θ_a − 1/2`, and
  suppose that `m̃` is not an integer. In the second method … we also apply `⌈m̃⌉` iterations of
  amplitude amplification, but now we slow down the speed of the very last iteration only". After
  `⌊m̃⌋` iterations with `ϕ = φ = π` the state is
  `(1/√a) sin((2⌊m̃⌋ + 1)θ_a)|Ψ₁⟩ + (1/√(1 − a)) cos((2⌊m̃⌋ + 1)θ_a)|Ψ₀⟩` (Eq. (8)); then `Q` is
  applied once more with angles `ϕ`, `φ` "both between 0 and 2π", satisfying
  **(11)** `e^{iφ}(1 − e^{iϕ})√a sin((2⌊m̃⌋ + 1)θ_a)
           = ((1 − e^{iϕ})a + e^{iϕ}) (1/√(1 − a)) cos((2⌊m̃⌋ + 1)θ_a)`.
  "By Lemma 5, this ensures that the resulting superposition has inner product zero with `|Ψ₀⟩`,
  and thus a subsequent measurement will yield a good solution with certainty." "The problem of
  choosing `ϕ, φ ∈ ℝ` such that Equation 11 holds is equivalent to requiring that
  **(12)** `cot((2⌊m̃⌋ + 1)θ_a) = e^{iφ} sin(2θ_a)(−cos(2θ_a) + i cot(ϕ/2))⁻¹`.
  By appropriate choices of `ϕ` and `φ`, the right hand side of Equation 12 can be made equal to
  any nonzero complex number of norm at most `tan(2θ_a)`. Thus, since the left hand side of this
  equation is equal to some real number smaller than `tan(2θ_a)`, there exist `ϕ, φ ∈ ℝ` such that
  Equation 12 is satisfied, and hence also such that the expression in Equation 11 vanishes."

`θ_a` is BHMT Eq. (5): `sin²(θ_a) = a`, `0 ≤ θ_a ≤ π/2`. The library block `aaexact` states the
same, with "for example `m̃ = 1.5` gives `m = 2` in method 1 and one ordinary iteration in
method 2" (checked in `Sanity.lean`). Formulas were checked against rendered PDF pages (130 dpi)
on 2026-11-07.

## Model (each point is a reading choice in `items/AAEXACT/ITEM.md`)

* **Angles.** `thetaA a = arcsin √a` is Eq. (5)'s `θ_a`; `mTilde`, `mBar = ⌈m̃⌉`, `mFloor = ⌊m̃⌋`,
  `thetaBar = π/(4m̄ + 2)` and `aBar = sin²(θ̄_a)` are the printed quantities. They are functions
  of the public `a` only.
* **Registers and boxes.** As in item `AA`: `𝒜` is a black box `U` on `n` qubits with inverse
  access, `χ : Qubits n → Fin 2` is called through its phase oracle `S_χ`; both are universally
  quantified, and a theorem holds for every unitary `U` and every `χ` whose initial success
  probability `goodProb χ (U|0⟩)` is the given `a`.
* **Method 1's register** is `1 + n` qubits: wire `0` is `ℬ`'s qubit, wires `1, …, n` are `𝒜`'s.
  `ℬ` is item `CIRCUIT`'s elementary gate `R_y(t)` with `t = 2 arcsin √(ā/a)` (`rotAngle`); its
  inverse is `R_y(−t)`. The new algorithm `𝒜 ⊗ ℬ` is `prefixProg`, and its good outcomes are
  `chiB χ`: `ℬ`'s outcome is `1` and the system part is good.
* **Access for Method 1** (`access`): `𝒜` and `𝒜⁻¹`, as in `AA`; `S_χ` **controlled**, because
  the phase flip of Method 1's good outcomes, `S_{χ'}` for `χ'(b, x) = b ∧ χ(x)`, is `S_χ`
  controlled by `ℬ`'s qubit; no inverse access to `S_χ` (it is its own inverse) and no uncontrolled
  call is needed. `−S₀` on all `1 + n` wires is item `AA`'s `zeroRefl`, from elementary gates,
  not counted.
* **The program** `method1Prog n a`: `𝒜` and `ℬ`, then `m̄` rounds of `controlled S_χ`, `ℬ⁻¹`,
  `𝒜⁻¹`, `−S₀`, `𝒜`, `ℬ`. Counts are read from the program (`Program.calls`, `Program.queries`).
* **Success** of Theorem 4 is `goodProb (chiSys χ)`: measuring all `1 + n` wires gives an outcome
  whose system part `x` has `χ(x) = 1`. "With certainty" is probability `1`.
* **`Θ(1/√a)`** is two explicit constants `c, C > 0` chosen first, then `n`, then the algorithm as
  a function of the public `a`, then `a ∈ (0, 1]`, then `𝒜` and `χ`. The count is the number of
  calls to `𝒜` and `𝒜⁻¹` in the program, the same on every run ("in the worst case").
* **Method 2** is stated on operators, as item `PHASEREFL` stated Lemma 5: `⌊m̃⌋` rounds of item
  `AA`'s program, then BHMT's `Q(𝒜, χ, ϕ, φ)` (`PHASEREFL.genQ`) once. No program and no count
  for its last iteration.
* **Eq. (12)** is read for `0 < ϕ < 2π`, where `cot(ϕ/2)` is defined. Mathlib's `Real.cot` and
  `Real.tan` are `cos/sin` and `sin/cos`, `0` where the denominator is `0`; `tan(2θ_a)` at
  `θ_a = π/4` is handled by a separate case.
-/

namespace QCertBench.AAEXACT

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA QCertBench.PHASEREFL Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## The angles of §2.1 -/

/-- `θ_a` of **BHMT Eq. (5)**: `sin²(θ_a) = a` and `0 ≤ θ_a ≤ π/2`, that is `arcsin √a`. -/
def thetaA (a : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt a)

/-- `m̃ = π/(4θ_a) − 1/2` (BHMT p. 10). -/
def mTilde (a : ℝ) : ℝ :=
  Real.pi / (4 * thetaA a) - 1 / 2

/-- Method 1's number of iterations `m̄ = ⌈m̃⌉` (BHMT p. 10). -/
def mBar (a : ℝ) : ℕ :=
  ⌈mTilde a⌉₊

/-- Method 2's number of ordinary iterations `⌊m̃⌋` (BHMT p. 12). -/
def mFloor (a : ℝ) : ℕ :=
  ⌊mTilde a⌋₊

/-- `θ̄_a = π/(4m̄ + 2)` (BHMT p. 10). -/
def thetaBar (a : ℝ) : ℝ :=
  Real.pi / (4 * (mBar a : ℝ) + 2)

/-- `ā = sin²(θ̄_a)`, the success probability of the modified algorithm (BHMT p. 10). -/
def aBar (a : ℝ) : ℝ :=
  Real.sin (thetaBar a) ^ 2

/-- The angle `t` of `ℬ = R_y(t)`, with `R_y(t)|0⟩ = cos(t/2)|0⟩ + sin(t/2)|1⟩`:
`t = 2 arcsin √(ā/a)`, so that `ℬ|0⟩ = √(1 − ā/a)|0⟩ + √(ā/a)|1⟩` (BHMT p. 11). -/
def rotAngle (a : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sqrt (aBar a / a))

/-! ## Method 1's register: `ℬ`'s qubit, then `𝒜`'s `n` qubits -/

section Register

variable {n : ℕ}

/-- The system part of a label of `1 + n` qubits: wires `1, …, n`, where `𝒜` acts. -/
def sysPart (y : Qubits (1 + n)) : Qubits n :=
  fun j => y (Fin.natAdd 1 j)

/-- The bit on wire `0`, `ℬ`'s qubit. -/
def bBit (y : Qubits (1 + n)) : Fin 2 :=
  y (Fin.castAdd n 0)

/-- `χ` read on the system part: the outcome is a good solution of `𝒜`. -/
def chiSys (χ : Qubits n → Fin 2) (y : Qubits (1 + n)) : Fin 2 :=
  χ (sysPart y)

/-- Method 1's good outcomes (BHMT p. 11): "`𝒜` produces a good solution, and the outcome of `ℬ`
is the state `|1⟩`". -/
def chiB (χ : Qubits n → Fin 2) (y : Qubits (1 + n)) : Fin 2 :=
  if bBit y = 1 then χ (sysPart y) else 0

end Register

/-! ## Method 1's program -/

/-- The access Method 1 uses: `𝒜` and `𝒜⁻¹`; `S_χ` controlled (Method 1's `S_{χ'}`), no inverse. -/
def access : Box → Access
  | .A => ⟨true, false⟩
  | .chi => ⟨false, true⟩

/-- Programs on `1 + n` qubits that call `𝒜` (on wires `1, …, n`) and controlled `S_χ`. -/
abbrev ExactProgram (n : ℕ) : Type :=
  Program Box (size n) access (1 + n)

/-- Call `𝒜` on the system wires `1, …, n`. -/
def callA (n : ℕ) : Instr (QSym Box (size n) access) (1 + n) :=
  ⟨Sum.inr ⟨Box.A, BoxSym.fwd⟩, Fin.natAddEmb 1⟩

/-- Call `𝒜⁻¹` on the system wires `1, …, n`. -/
def callAinv (n : ℕ) : Instr (QSym Box (size n) access) (1 + n) :=
  ⟨Sum.inr ⟨Box.A, BoxSym.inv rfl⟩, Fin.natAddEmb 1⟩

/-- Call `S_χ` controlled by wire `0` (`ℬ`'s qubit), on the system wires: the phase flip of
Method 1's good outcomes `chiB χ`. -/
def callCtrlChi (n : ℕ) : Instr (QSym Box (size n) access) (1 + n) :=
  ⟨Sum.inr ⟨Box.chi, BoxSym.ctrl rfl⟩, Function.Embedding.refl _⟩

/-- `R_y(t)` on wire `0`: `ℬ` for `t = rotAngle a`, `ℬ⁻¹` for `−t`. -/
def rotB (n : ℕ) (t : ℝ) : Instr (QSym Box (size n) access) (1 + n) :=
  ⟨Sum.inl (Gate.Ry t), Fin.castAddEmb n⟩

/-- The modified algorithm `𝒜 ⊗ ℬ`: `𝒜`, then `ℬ = R_y(t)`. -/
def prefixProg (n : ℕ) (t : ℝ) : ExactProgram n :=
  [callA n, rotB n t]

/-- One round of amplitude amplification of `𝒜 ⊗ ℬ` for the good outcomes `chiB χ`, in time
order: `S_{χ'}` (controlled `S_χ`), `ℬ⁻¹`, `𝒜⁻¹`, `−S₀` on all `1 + n` wires, `𝒜`, `ℬ`. -/
def roundProg (n : ℕ) (t : ℝ) : ExactProgram n :=
  [callCtrlChi n, rotB n (-t), callAinv n] ++ Program.ofCircuit (zeroRefl (1 + n)) ++
    [callA n, rotB n t]

/-- **Method 1** (BHMT pp. 10–11): `𝒜 ⊗ ℬ`, then `m̄ = ⌈m̃⌉` rounds. -/
def method1Prog (n : ℕ) (a : ℝ) : ExactProgram n :=
  prefixProg n (rotAngle a) ++ (List.replicate (mBar a) (roundProg n (rotAngle a))).flatten

/-! ## Method 2's equations -/

/-- `(2⌊m̃⌋ + 1)θ_a`, the angle after Method 2's ordinary iterations. -/
def angleL (a : ℝ) : ℝ :=
  (2 * (mFloor a : ℝ) + 1) * thetaA a

/-- **BHMT Eq. (11)**:
`e^{iφ}(1 − e^{iϕ})√a sin((2⌊m̃⌋ + 1)θ_a)
= ((1 − e^{iϕ})a + e^{iϕ}) (1/√(1 − a)) cos((2⌊m̃⌋ + 1)θ_a)`,
with BHMT's `ϕ` (the angle of `S₀`) as `φ₀` and BHMT's `φ` (the angle of `S_χ`) as `φ`. -/
def Eq11 (a φ₀ φ : ℝ) : Prop :=
  expI φ * (1 - expI φ₀) * (Real.sqrt a : ℂ) * (Real.sin (angleL a) : ℂ) =
    ((1 - expI φ₀) * (a : ℂ) + expI φ₀) * ((1 / Real.sqrt (1 - a) : ℝ) : ℂ) *
      (Real.cos (angleL a) : ℂ)

/-- The right side of **BHMT Eq. (12)**: `e^{iφ} sin(2θ)(−cos(2θ) + i cot(ϕ/2))⁻¹`. -/
def rhs12 (θ φ₀ φ : ℝ) : ℂ :=
  expI φ * (Real.sin (2 * θ) : ℂ) *
    (-(Real.cos (2 * θ) : ℂ) + Complex.I * (Real.cot (φ₀ / 2) : ℂ))⁻¹

/-- **BHMT Eq. (12)**: `cot((2⌊m̃⌋ + 1)θ_a) = e^{iφ} sin(2θ_a)(−cos(2θ_a) + i cot(ϕ/2))⁻¹`. -/
def Eq12 (a φ₀ φ : ℝ) : Prop :=
  (Real.cot (angleL a) : ℂ) = rhs12 (thetaA a) φ₀ φ

/-! ## The claims -/

/-- **BHMT p. 10**, the angles of Method 1, for `0 < a ≤ 1`: `θ_a` is Eq. (5)'s angle; `m̃ ≥ 0`;
`θ̄_a ≤ θ_a` ("an angle slightly smaller than `θ_a`"); `(2m̄ + 1)θ̄_a = π/2`; and `0 < ā ≤ a`. -/
def Angles : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 →
    Real.sin (thetaA a) ^ 2 = a ∧ 0 < thetaA a ∧ thetaA a ≤ Real.pi / 2 ∧ 0 ≤ mTilde a ∧
      thetaBar a ≤ thetaA a ∧ (2 * (mBar a : ℝ) + 1) * thetaBar a = Real.pi / 2 ∧
      0 < aBar a ∧ aBar a ≤ a

/-- **BHMT p. 10**: "Any quantum algorithm that succeeds with probability `ā` such that
`sin²(θ̄_a) = ā`, will succeed with certainty after `m̄` iterations of amplitude amplification",
with `θ̄_a = π/(4m̄ + 2)`, for every `m̄`, on item `AA`'s program `Q^{m̄}𝒜`. -/
def CertainAfter : Prop :=
  ∀ (n m : ℕ) (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
    goodProb χ (act U (ket 0)) = Real.sin (Real.pi / (4 * (m : ℝ) + 2)) ^ 2 →
    goodProb χ ((aaProgram n m).run (boxes U χ) (ket 0)) = 1

/-- **BHMT p. 10**: "if `m̃ = π/4θ_a − 1/2` happens to be an integer, then we would succeed with
certainty after `m̃` applications of `Q`" (`m̃ ≥ 0`, so the integer is a natural number). -/
def IntegerCase : Prop :=
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2) (k : ℕ), U ∈ unitaryGroup (Qubits n) ℂ →
    0 < goodProb χ (act U (ket 0)) → mTilde (goodProb χ (act U (ket 0))) = k →
    goodProb χ ((aaProgram n k).run (boxes U χ) (ket 0)) = 1

/-- **BHMT p. 11**, algorithm `ℬ` and the new algorithm: `ℬ = R_y(t)` takes `|0⟩` to
`√(1 − ā/a)|0⟩ + √(ā/a)|1⟩`; applying `𝒜` and `ℬ` succeeds with probability `ā` when a good
solution is one in which `𝒜` produces a good solution and the outcome of `ℬ` is `|1⟩`. -/
def Modified : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a → a ≤ 1 →
    act (Gate.Ry (rotAngle a)).mat (ket ![0]) =
        (Real.sqrt (1 - aBar a / a) : ℂ) • ket ![0] + (Real.sqrt (aBar a / a) : ℂ) • ket ![1] ∧
      ∀ (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
        goodProb χ (act U (ket 0)) = a →
        goodProb (chiB χ) ((prefixProg n (rotAngle a)).run (boxes U χ) (ket 0)) = aBar a

/-- **Method 1** (BHMT pp. 10–11), the construction behind Theorem 4, with the program's counts:
`m̄ + 1` calls to `𝒜`, `m̄` to `𝒜⁻¹`, `m̄` to controlled `S_χ`, and nothing else; for every unitary
`𝒜` and every `χ` with initial success probability `a`, measuring the final state gives, with
probability `1`, an outcome good for `𝒜 ⊗ ℬ` (`chiB`) and hence good for `𝒜` (`chiSys`). -/
def Method1 : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a → a ≤ 1 →
    (method1Prog n a).calls Box.A Call.fwd = mBar a + 1 ∧
      (method1Prog n a).calls Box.A Call.inv = mBar a ∧
      (method1Prog n a).calls Box.chi Call.ctrl = mBar a ∧
      (method1Prog n a).queries = 3 * mBar a + 1 ∧
      ∀ (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
        goodProb χ (act U (ket 0)) = a →
        goodProb (chiB χ) ((method1Prog n a).run (boxes U χ) (ket 0)) = 1 ∧
          goodProb (chiSys χ) ((method1Prog n a).run (boxes U χ) (ket 0)) = 1

/-- Method 1's number of applications of `𝒜` and `𝒜⁻¹`, `2m̄ + 1`, is in `Θ(1/√a)`:
`1/√a ≤ 2m̄ + 1 ≤ 4/√a` for `0 < a ≤ 1`. -/
def CountBounds : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1 →
    1 / Real.sqrt a ≤ 2 * (mBar a : ℝ) + 1 ∧ 2 * (mBar a : ℝ) + 1 ≤ 4 / Real.sqrt a

/-- **BHMT Theorem 4.** There are constants `c, C > 0` such that for every `n` there is an
algorithm, given the initial success probability `a`, that for every `0 < a ≤ 1` calls `𝒜` and
`𝒜⁻¹` between `c/√a` and `C/√a` times in all (the same count on every run), and for every unitary
`𝒜` and every `χ` with initial success probability `a` finds a good solution with certainty. -/
def Theorem4 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, ∃ prog : ℝ → ExactProgram n,
      ∀ a : ℝ, 0 < a → a ≤ 1 →
        c / Real.sqrt a ≤
            (((prog a).calls Box.A Call.fwd + (prog a).calls Box.A Call.inv : ℕ) : ℝ) ∧
          (((prog a).calls Box.A Call.fwd + (prog a).calls Box.A Call.inv : ℕ) : ℝ) ≤
            C / Real.sqrt a ∧
          ∀ (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
            goodProb χ (act U (ket 0)) = a →
            goodProb (chiSys χ) ((prog a).run (boxes U χ) (ket 0)) = 1

/-- **BHMT p. 12** ("By Lemma 5, this ensures that the resulting superposition has inner product
zero with `|Ψ₀⟩`, and thus a subsequent measurement will yield a good solution with certainty"):
for `0 < a < 1` and angles satisfying Eq. (11), `Q(𝒜, χ, ϕ, φ)` applied after `⌊m̃⌋` ordinary
iterations gives a state orthogonal to `|Ψ₀⟩`, which is good with probability `1`. -/
def Eq11Certain : Prop :=
  ∀ (n : ℕ) (U : Op n) (χ : Qubits n → Fin 2) (a : ℝ), U ∈ unitaryGroup (Qubits n) ℂ →
    goodProb χ (act U (ket 0)) = a → 0 < a → a < 1 →
    ∀ φ₀ φ : ℝ, Eq11 a φ₀ φ →
      ⟪ROT2.bad (goodSub χ) (act U (ket 0)),
          act (genQ U χ φ₀ φ) ((aaProgram n (mFloor a)).run (boxes U χ) (ket 0))⟫_ℂ = 0 ∧
        goodProb χ (act (genQ U χ φ₀ φ) ((aaProgram n (mFloor a)).run (boxes U χ) (ket 0))) = 1

/-- **BHMT p. 12**: "The problem of choosing `ϕ, φ ∈ ℝ` such that Equation 11 holds is equivalent
to requiring that" Eq. (12). For `0 < a < 1` with `m̃` not an integer (Method 2's assumption):
Eq. (11) forces `e^{iϕ} ≠ 1`, and for `0 < ϕ < 2π`, where `cot(ϕ/2)` is defined, Eqs. (11) and
(12) are equivalent. -/
def Eq11Iff12 : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → (∀ k : ℤ, mTilde a ≠ k) →
    (∀ φ₀ φ : ℝ, Eq11 a φ₀ φ → expI φ₀ ≠ 1) ∧
      ∀ φ₀ φ : ℝ, 0 < φ₀ → φ₀ < 2 * Real.pi → (Eq11 a φ₀ φ ↔ Eq12 a φ₀ φ)

/-- **BHMT p. 12**, as its argument needs it (issue AAEXACT-1): "the right hand side of Equation
12 can be made equal to any nonzero complex number of norm at most `tan(2θ_a)`". Printed
`tan(2θ_a)` is negative for `θ_a > π/4` and undefined at `θ_a = π/4`; here every nonzero `z` with
`‖z‖ ≤ |tan(2θ)|`, and every nonzero `z` at `θ = π/4`, is a value, with `0 < ϕ < 2π`,
`0 ≤ φ < 2π`. -/
def Eq12Range : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → ∀ z : ℂ, z ≠ 0 →
    (θ = Real.pi / 4 ∨ ‖z‖ ≤ |Real.tan (2 * θ)|) →
    ∃ φ₀ φ : ℝ, 0 < φ₀ ∧ φ₀ < 2 * Real.pi ∧ 0 ≤ φ ∧ φ < 2 * Real.pi ∧ rhs12 θ φ₀ φ = z

/-- **BHMT p. 12**, as its argument needs it (issue AAEXACT-1): "the left hand side of this
equation is equal to some real number smaller than `tan(2θ_a)`". For `0 < a < 1` with `m̃` not an
integer, `cot((2⌊m̃⌋ + 1)θ_a)` is positive, and at most `|tan(2θ_a)|` unless `θ_a = π/4`. (As
printed it is false for `1/2 < a < 1`, where `tan(2θ_a) < 0`.) -/
def Eq12Lhs : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → (∀ k : ℤ, mTilde a ≠ k) →
    0 < Real.cot (angleL a) ∧
      (thetaA a = Real.pi / 4 ∨ Real.cot (angleL a) ≤ |Real.tan (2 * thetaA a)|)

/-- **Method 2** (BHMT pp. 11–12): for `0 < a < 1` with `m̃` not an integer, `⌊m̃⌋ + 1 = ⌈m̃⌉`
iterations in all; there are angles `0 < ϕ < 2π`, `0 ≤ φ < 2π`, depending on `a` only, that
satisfy Eqs. (11) and (12); and for every unitary `𝒜` and every `χ` with initial success
probability `a`, applying `Q(𝒜, χ, ϕ, φ)` after `⌊m̃⌋` ordinary iterations gives a good outcome
with certainty. -/
def Method2 : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a → a < 1 → (∀ k : ℤ, mTilde a ≠ k) →
    mFloor a + 1 = mBar a ∧
      ∃ φ₀ φ : ℝ, 0 < φ₀ ∧ φ₀ < 2 * Real.pi ∧ 0 ≤ φ ∧ φ < 2 * Real.pi ∧
        Eq11 a φ₀ φ ∧ Eq12 a φ₀ φ ∧
        ∀ (U : Op n) (χ : Qubits n → Fin 2), U ∈ unitaryGroup (Qubits n) ℂ →
          goodProb χ (act U (ket 0)) = a →
          goodProb χ (act (genQ U χ φ₀ φ) ((aaProgram n (mFloor a)).run (boxes U χ) (ket 0))) = 1

/-- The statement of item `AAEXACT`: BHMT §2.1, Method 1 with its steps and Theorem 4, and
Method 2 with its steps. -/
def Statement : Prop :=
  Angles ∧ CertainAfter ∧ IntegerCase ∧ Modified ∧ Method1 ∧ CountBounds ∧ Theorem4 ∧
    Eq11Certain ∧ Eq11Iff12 ∧ Eq12Range ∧ Eq12Lhs ∧ Method2

end

end QCertBench.AAEXACT
