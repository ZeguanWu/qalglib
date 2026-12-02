import QCertBench.BHMTPHASE.Defs
import QCertBench.AA.Statement
import QCertBench.KICKBACK.Statement

/-!
# AE: amplitude estimation (definitions)

Item `AE` (`items/AE/ITEM.md`), library block `ae`, the target of family AE. This file only
defines; it states and proves nothing, except one fact about an arity that a definition needs.
`QCertBench.AE.Statement` states the item's claims about these definitions. Later items (counting,
mean estimation, VTAA) build on this file, so every definition below is part of the frozen
statement.

## Source

G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum amplitude amplification and estimation*,
arXiv:quant-ph/0005055v1 (library source `BHMT`):
* Eq. (1): `Q = −𝒜 S₀ 𝒜⁻¹ S_χ`;
* Eq. (3): `|Ψ_±⟩ = (1/√2)((1/√a)|Ψ₁⟩ ± (ı/√(1−a))|Ψ₀⟩)`, for `0 < a < 1`;
* Eq. (14): `Λ_M(U) : |j⟩|y⟩ ↦ |j⟩(U^j|y⟩)`, `0 ≤ j < M`;
* Algorithm `Est_Amp(𝒜, χ, M)` (p. 18): "1. Initialize two registers of appropriate sizes to the
  state `|0⟩𝒜|0⟩`. 2. Apply `F_M` to the first register. 3. Apply `Λ_M(Q)` where
  `Q = −𝒜 S₀ 𝒜⁻¹ S_χ`. 4. Apply `F_M⁻¹` to the first register. 5. Measure the first register and
  denote the outcome `|y⟩`. 6. Output `ã = sin²(π y/M)`." "This algorithm can also be summarized …
  as the unitary transformation `(F_M⁻¹ ⊗ I) Λ_M(Q) (F_M ⊗ I)` applied on state `|0⟩𝒜|0⟩`, followed
  by a measurement of the first register and classical post-processing of the outcome. In practice,
  we could choose `M` to be a power of 2, which would allow us to use a Walsh-Hadamard transform
  instead of a Fourier transform in step 2."

## Model (each point is a reading choice listed in `ITEM.md`)

* **Every `M > 0`, as operators** (library issue AE-2). For every `M`, `Est_Amp` is the operator
  `estAmpOp` on `EuclideanSpace ℂ (Fin M × Qubits n)`: the first register has the labels `Fin M`,
  `F_M` is DFT's matrix (`BHMTPHASE`'s reading R2), the second register is an `n`-qubit register of
  CIRCUIT. No circuit and no query count is claimed for this form.
* **`M = 2^m`, as a program.** `estAmpProgram m n` is a program of AA's query model on `m + n`
  qubits, with the estimate register first. Its step 2 is `H^{⊗m}` (BHMT's remark above, as QPE's
  program), its step 3 is QPE's step 2 with device `j` replaced by `2^j` rounds of controlled-`Q`,
  and its step 4 is QFT's inverse circuit, as in QPE.
* **Access.** `𝒜` is a box with inverse access and no controlled access; `S_χ` is a box with
  controlled access and no inverse access (`aeAccess`). A controlled round of `Q` needs nothing
  more: on control `0`, `𝒜` and `𝒜⁻¹` cancel, so only `S_χ` and `−S₀` are controlled. `S₀` is not an
  oracle (as in AA), and controlled-`(−S₀)` is built from elementary gates (`ctrlZeroRefl`), not
  counted.
* **Measurement and output.** The first register is measured in the computational basis
  (`firstMeas`; CIRCUIT's `measProj (Fin.castAddEmb n)` for the program), CIRCUIT's Born rule gives
  the probabilities, and the output is `estimate M y = sin²(π y/M)`.
-/

namespace QCertBench.AE

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped Kronecker

noncomputable section

variable {n : ℕ}

/-! ## The iterate and its eigenvectors -/

/-- `Q = −𝒜 S₀ 𝒜⁻¹ S_χ` (BHMT Eq. (1)), the operator of AA's `iterProg` (AA's `Iterate`). -/
def iterOp (U : Op n) (χ : Qubits n → Fin 2) : Op n :=
  -(U * AA.refl0 n * Uᴴ * phaseOracle χ)

/-- `|Ψ₊⟩ = (1/√2)((1/√a)|Ψ₁⟩ + (ı/√(1−a))|Ψ₀⟩)` (BHMT Eq. (3)), with `|Ψ₁⟩`, `|Ψ₀⟩` the good and bad
parts of `ψ` (ROT2's `good`, `bad`) and `a` the good probability of `ψ` (AA's `goodProb`). -/
def eigenPlus (χ : Qubits n → Fin 2) (ψ : State n) : State n :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (((Real.sqrt (AA.goodProb χ ψ) : ℝ) : ℂ)⁻¹ • ROT2.good (AA.goodSub χ) ψ +
      (Complex.I / ((Real.sqrt (1 - AA.goodProb χ ψ) : ℝ) : ℂ)) • ROT2.bad (AA.goodSub χ) ψ)

/-- `|Ψ₋⟩ = (1/√2)((1/√a)|Ψ₁⟩ − (ı/√(1−a))|Ψ₀⟩)` (BHMT Eq. (3)). -/
def eigenMinus (χ : Qubits n → Fin 2) (ψ : State n) : State n :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (((Real.sqrt (AA.goodProb χ ψ) : ℝ) : ℂ)⁻¹ • ROT2.good (AA.goodSub χ) ψ -
      (Complex.I / ((Real.sqrt (1 - AA.goodProb χ ψ) : ℝ) : ℂ)) • ROT2.bad (AA.goodSub χ) ψ)

/-! ## `Est_Amp` for every `M`, as an operator -/

/-- States of the two registers of `Est_Amp`: labels `Fin M` for the first, `Qubits n` for the
second. -/
abbrev JointState (M n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin M × Qubits n)

/-- Operators on the two registers of `Est_Amp`. -/
abbrev JointOp (M n : ℕ) : Type :=
  Matrix (Fin M × Qubits n) (Fin M × Qubits n) ℂ

/-- An operator on the two registers, acting on states. -/
def jointAct {M : ℕ} (A : JointOp M n) : JointState M n →L[ℂ] JointState M n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Qubits n) A

/-- `|φ⟩|u⟩` on the two registers. -/
def pair {M : ℕ} (φ : EuclideanSpace ℂ (Fin M)) (u : State n) : JointState M n :=
  WithLp.toLp 2 fun p => φ p.1 * u p.2

/-- `Λ_M(V) : |j⟩|y⟩ ↦ |j⟩(V^j|y⟩)` for `0 ≤ j < M` (BHMT Eq. (14)). -/
def lambdaOp (M : ℕ) (V : Op n) : JointOp M n :=
  Matrix.of fun p q => if p.1 = q.1 then (V ^ (p.1 : ℕ)) p.2 q.2 else 0

/-- `(F_M⁻¹ ⊗ I) Λ_M(V) (F_M ⊗ I)` (BHMT p. 18). -/
def estAmpOp (M : ℕ) (V : Op n) : JointOp M n :=
  ((DFT.dft M)⁻¹ ⊗ₖ (1 : Op n)) * lambdaOp M V * (DFT.dft M ⊗ₖ (1 : Op n))

/-- Measuring the first register in the computational basis: outcome `y` has the projection
`|y⟩⟨y| ⊗ I`. -/
def firstMeas (M n : ℕ) (y : Fin M) : JointState M n →L[ℂ] JointState M n :=
  jointAct (Matrix.single y y (1 : ℂ) ⊗ₖ (1 : Op n))

/-- The state of `Est_Amp(𝒜, χ, M)` before its measurement: `(F_M⁻¹ ⊗ I) Λ_M(Q) (F_M ⊗ I)` on
`|0⟩𝒜|0⟩`. -/
def estAmpState (M : ℕ) [NeZero M] (U : Op n) (χ : Qubits n → Fin 2) : JointState M n :=
  jointAct (estAmpOp M (iterOp U χ)) (pair (EuclideanSpace.single 0 1) (act U (ket 0)))

/-- `Prob(y)`: the probability that step 5 of `Est_Amp(𝒜, χ, M)` measures the outcome `y`
(CIRCUIT's Born rule). -/
def estAmpProb (M : ℕ) [NeZero M] (U : Op n) (χ : Qubits n → Fin 2) (y : Fin M) : ℝ :=
  prob (firstMeas M n) (estAmpState M U χ) y

/-- The output of `Est_Amp` on the outcome `y`: `ã = sin²(π y/M)` (step 6). -/
def estimate (M y : ℕ) : ℝ :=
  Real.sin (Real.pi * ((y : ℝ) / M)) ^ 2

/-- The error bound of BHMT Theorem 12: `2πk √(a(1−a))/M + k² π²/M²`. -/
def errorBound (M k : ℕ) (a : ℝ) : ℝ :=
  2 * Real.pi * k * (Real.sqrt (a * (1 - a)) / M) + (k : ℝ) ^ 2 * (Real.pi ^ 2 / (M : ℝ) ^ 2)

/-- BHMT's mirror outcome of `y`: `M − y`, read modulo `M` (`y = 0` has the mirror `0`). -/
def mirror {M : ℕ} [NeZero M] (y : Fin M) : Fin M :=
  ⟨(M - (y : ℕ)) % M, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne M))⟩

/-! ## `Est_Amp` for `M = 2^m`, as a program -/

/-- The access `Est_Amp` uses: `𝒜` and `𝒜⁻¹`, and controlled-`S_χ`. -/
def aeAccess : AA.Box → Access
  | .A => ⟨true, false⟩
  | .chi => ⟨false, true⟩

/-- Programs on `w` wires that call `𝒜` and `S_χ`, both boxes on `n` qubits. -/
abbrev AEProgram (n w : ℕ) : Type :=
  Program AA.Box (AA.size n) aeAccess w

/-- Call `𝒜` on the wires `e`. -/
def callA {w : ℕ} (e : Fin n ↪ Fin w) : Instr (QSym AA.Box (AA.size n) aeAccess) w :=
  ⟨Sum.inr ⟨.A, .fwd⟩, e⟩

/-- Call `𝒜⁻¹` on the wires `e`. -/
def callAinv {w : ℕ} (e : Fin n ↪ Fin w) : Instr (QSym AA.Box (AA.size n) aeAccess) w :=
  ⟨Sum.inr ⟨.A, .inv rfl⟩, e⟩

/-- Call controlled-`S_χ` on the wires `e`, the control first. -/
def callCtrlChi {w : ℕ} (e : Fin (1 + n) ↪ Fin w) : Instr (QSym AA.Box (AA.size n) aeAccess) w :=
  ⟨Sum.inr ⟨.chi, .ctrl rfl⟩, e⟩

/-- `R_π` with `n` controls has arity `1 + n`. -/
theorem mcz_arity' (n : ℕ) : (AA.mcz n).1 = 1 + n :=
  (AA.mcz_arity n).trans (Nat.add_comm n 1)

/-- Controlled-`(−S₀)`, that is controlled-`(2|0⟩⟨0| − I)`, from elementary gates, the control on
wire `0`: an `X` on every target wire, `R_π` with `n` controls on all `1 + n` wires, an `X` on every
target wire, and `R_π` on the control wire. -/
def ctrlZeroRefl (n : ℕ) : Circuit Gate (1 + n) :=
  Circuit.mapWires (Fin.natAddEmb 1) (AA.xLayer n) ++
    [⟨(AA.mcz n).2, (finCongr (mcz_arity' n)).toEmbedding⟩] ++
    Circuit.mapWires (Fin.natAddEmb 1) (AA.xLayer n) ++
    [⟨Gate.phase Real.pi, AA.wire (Fin.castAdd n 0)⟩]

/-- One round of controlled-`Q`, the control on wire `0`, in time order: controlled-`S_χ`, `𝒜⁻¹`,
controlled-`(−S₀)`, `𝒜`. -/
def ctrlIter (n : ℕ) : AEProgram n (1 + n) :=
  [callCtrlChi (Function.Embedding.refl _), callAinv (Fin.natAddEmb 1)] ++
    Program.ofCircuit (ctrlZeroRefl n) ++ [callA (Fin.natAddEmb 1)]

/-- Step 3 for `M = 2^m`: `Λ_{2^m}(Q)`, for `j = 0, 1, …, m − 1` in this order, `2^j` rounds of
controlled-`Q` with the control on estimate wire `m − 1 − j` and the target register on the last
`n` wires (the wires of QPE's device `j`). -/
def powersQ (m n : ℕ) : AEProgram n (m + n) :=
  ((List.finRange m).map fun j : Fin m =>
    (List.replicate (2 ^ (j : ℕ)) (Circuit.mapWires (QPE.devWires m n j) (ctrlIter n))).flatten).flatten

/-- `Est_Amp(𝒜, χ, 2^m)` as a program on `m + n` wires: step 1 is `𝒜` on the last `n` wires (the
registers start in `|0⟩`), step 2 is `H^{⊗m}` on the first `m` wires, step 3 is `powersQ`, and step 4
is QFT's inverse circuit on the first `m` wires. Step 5 measures the first `m` wires
(`measProj (Fin.castAddEmb n)`). -/
def estAmpProgram (m n : ℕ) : AEProgram n (m + n) :=
  [callA (Fin.natAddEmb m)] ++
    Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb n) (QPE.hadamards m)) ++
    powersQ m n ++
    Program.ofCircuit
      (Circuit.mapWires (Fin.castAddEmb n) ((QFT.qftCircuit m).inverse fun _ g => g.adjoint))

/-- The probability that step 5 of the program measures the outcome `y`. -/
def programProb (m : ℕ) (U : Op n) (χ : Qubits n → Fin 2) (y : Qubits m) : ℝ :=
  prob (measProj (Fin.castAddEmb n)) ((estAmpProgram m n).run (AA.boxes U χ) (ket 0)) y

end

end QCertBench.AE
