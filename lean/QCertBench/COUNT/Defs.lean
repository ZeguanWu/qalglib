import QCertBench.AE.Defs

/-!
# COUNT: quantum counting (definitions)

Item `COUNT` (`items/COUNT/ITEM.md`), library block `count`, the target of family CNT. This file
only defines; it states and proves nothing. `QCertBench.COUNT.Statement` states the item's claims
about these definitions. Every definition below is part of the frozen statement.

## Sources

G. Brassard, P. Høyer, A. Tapp, *Quantum counting*, arXiv:quant-ph/9805082v1 (library source
`BHT`), §4 (pp. 7–11):
* "For simplicity, we assume that `P` and `N` are powers of 2, but this is not essential."
* `C_F : |m⟩ ⊗ |Ψ⟩ → |m⟩ ⊗ (G_F)^m|Ψ⟩`, `F_P : |k⟩ → (1/√P) ∑_{l=0}^{P−1} e^{2πıkl/P}|l⟩`.
* "`G_F = Q(W, F, −1, −1)` denotes the iteration originally used by Grover, where `W` denotes the
  Walsh–Hadamard transform on `n` qubits", with `Q(𝒜, χ, φ, ϕ) = −𝒜 S₀^φ 𝒜⁻¹ S_χ^ϕ` (Eq. (2), p. 3).
* "unitary transformation `C_F` performs exactly `P` Grover's iterations so that `P` evaluations of
  `F` are required."
* `Count(F, P)`: "1. `|Ψ₀⟩ ← W ⊗ W|0⟩|0⟩`. 2. `|Ψ₁⟩ ← C_F|Ψ₀⟩`. 3. `|Ψ₂⟩ ← |Ψ₁⟩` after the second
  register is measured (optional). 4. `|Ψ₃⟩ ← F_P ⊗ I|Ψ₂⟩` (if `f̃ > P/2` then `f̃ ← (P − f̃)`).
  5. `f̃ ←` measure `|Ψ₃⟩` (and `f̃` if needed). 6. output: `N sin²(f̃π/P)`."

G. Brassard, P. Høyer, M. Mosca, A. Tapp, arXiv:quant-ph/0005055v1 (library source `BHMT`), p. 20:
"we simply set `𝒜 = W` if `N` is a power of 2 … Setting `χ = f`, we then have `a = t/N`";
"`Count(f, M)`: 1. Output `t′ = N × Est_Amp(F_N, f, M)`." `Est_Amp` is item AE's (accepted
2026-10-31).

## Model (each point is a reading choice listed in `ITEM.md`)

* **`N = 2^n`** (BHT's assumption). `F` is a function on the basis labels of an `n`-qubit register,
  `Qubits n → Fin 2`, and `t = |F⁻¹(1)|` is `solutions F`.
* **`W`** is the operator of QPE's Hadamard layer `QPE.hadamards n` (accepted), and
  `G_F = Q(W, F, −1, −1) = −W S₀ W⁻¹ S_F` is AE's `iterOp (walsh n) F`: `S₀^{−1}` is AA's `refl0`,
  `S_F^{−1}` is AA's phase oracle of `F`.
* **Every `P > 0`, as operators.** `Count(F, P)` before its measurement is
  `(F_P ⊗ I) Λ_P(G_F) (F_P ⊗ I)` on `|0⟩ ⊗ W|0⟩`, with DFT's `F_P` (accepted; it is BHT's `F_P`
  entry by entry) and AE's `Λ_P` (`C_F`). Step 1's `W` on the first register is `F_P` on `|0⟩`:
  both give the uniform superposition, and `F_P` exists for every `P`. Step 3 is omitted (BHT:
  optional, its result "is not used"). No circuit and no count is claimed for this form.
* **`P = 2^p`, as a program.** `countProgram p n` is a program of AA's query model on `p + n`
  wires whose only black box is `F`. `F` is called through controlled `S_F` only, and each call
  is one evaluation of `F`. `W` and `W⁻¹` are Hadamard gates, controlled-`(−S₀)` is AE's
  `ctrlZeroRefl` (elementary gates), and step 4 is QFT's circuit for `F_{2^p}` (accepted). The
  structure follows AE's `estAmpProgram`, with `𝒜 = W` built from gates and with BHT's forward
  `F_P` in step 4 where BHMT's `Est_Amp` has `F_M⁻¹`.
* **Measurement and output.** The first register is measured in the computational basis (AE's
  `firstMeas`; CIRCUIT's `measProj (Fin.castAddEmb n)` for the program), CIRCUIT's Born rule gives
  the probabilities, and the output on the outcome `y` is `N sin²(πy/P) = N · AE.estimate P y`.
-/

namespace QCertBench.COUNT

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped Kronecker

noncomputable section

variable {n : ℕ}

/-! ## The problem and the iteration -/

/-- `t = |F⁻¹(1)|`, the number of solutions of `F` (BHT §4, "Counting Problem"). -/
def solutions (F : Qubits n → Fin 2) : ℕ :=
  (Finset.univ.filter fun x => F x = 1).card

/-- The Walsh–Hadamard transform `W` on `n` qubits: the operator of a Hadamard on every wire
(QPE's `hadamards`). -/
def walsh (n : ℕ) : Op n :=
  Circuit.eval (fun _ g => g.mat) (QPE.hadamards n)

/-- Grover's iteration `G_F = Q(W, F, −1, −1) = −W S₀ W⁻¹ S_F` (BHT Eq. (2) and p. 8): AE's
`iterOp` with `𝒜 = W` and `χ = F`. -/
def grover (F : Qubits n → Fin 2) : Op n :=
  AE.iterOp (walsh n) F

/-! ## `Count(F, P)` for every `P`, as an operator -/

/-- `(F_P ⊗ I) Λ_P(V) (F_P ⊗ I)`: steps 1 (on the first register), 2 and 4 of `Count(F, P)` with
`C_F = Λ_P(G_F)`. -/
def countOp (P : ℕ) (V : Op n) : AE.JointOp P n :=
  (DFT.dft P ⊗ₖ (1 : Op n)) * AE.lambdaOp P V * (DFT.dft P ⊗ₖ (1 : Op n))

/-- The state of `Count(F, P)` before step 5: `(F_P ⊗ I) C_F (F_P ⊗ I)` on `|0⟩ ⊗ W|0⟩`. -/
def countState (P : ℕ) [NeZero P] (F : Qubits n → Fin 2) : AE.JointState P n :=
  AE.jointAct (countOp P (grover F))
    (AE.pair (EuclideanSpace.single 0 1) (act (walsh n) (ket 0)))

/-- The probability that step 5 of `Count(F, P)` measures the outcome `f̃ = y` (CIRCUIT's Born
rule). -/
def countProb (P : ℕ) [NeZero P] (F : Qubits n → Fin 2) (y : Fin P) : ℝ :=
  prob (AE.firstMeas P n) (countState P F) y

/-- The output of `Count` on the outcome `y` (step 6): `t̃ = N sin²(πy/P)`. -/
def output (N P y : ℕ) : ℝ :=
  (N : ℝ) * AE.estimate P y

/-! ## The bounds -/

/-- The bound of BHT Theorem 5: `(2π/P)√(tN) + (π²/P²)N`. -/
def bhtBound (N P t : ℕ) : ℝ :=
  2 * Real.pi / P * Real.sqrt ((t : ℝ) * N) + Real.pi ^ 2 / (P : ℝ) ^ 2 * N

/-- The bound of BHMT Theorem 13: `2πk√(t(N−t))/M + π²k²N/M²`. -/
def bhmtBound (N M k t : ℕ) : ℝ :=
  2 * Real.pi * k * (Real.sqrt ((t : ℝ) * ((N : ℝ) - t)) / M) +
    Real.pi ^ 2 * (k : ℝ) ^ 2 * ((N : ℝ) / (M : ℝ) ^ 2)

/-! ## `Count(F, 2^p)` as a program -/

/-- The one black box of counting: the Boolean function `F`. -/
inductive CBox
  /-- `F`, called through its phase oracle `S_F`. -/
  | F
  deriving DecidableEq

/-- The box acts on all `n` qubits of the second register. -/
def cSize (n : ℕ) : CBox → ℕ :=
  fun _ => n

/-- The access counting uses: controlled `S_F`, and no inverse. -/
def cAccess : CBox → Access :=
  fun _ => ⟨false, true⟩

/-- The box's unitary: `S_F`, the phase oracle of `F`. -/
def cBoxes (F : Qubits n → Fin 2) : ∀ i, Op (cSize n i) :=
  fun _ => phaseOracle F

/-- Programs on `w` wires whose only black box is `F` on `n` qubits. -/
abbrev CountProgram (n w : ℕ) : Type :=
  Program CBox (cSize n) cAccess w

/-- Call controlled `S_F` on the wires `e`, the control first. -/
def callCtrlF {w : ℕ} (e : Fin (1 + n) ↪ Fin w) : Instr (QSym CBox (cSize n) cAccess) w :=
  ⟨Sum.inr ⟨.F, .ctrl rfl⟩, e⟩

/-- `W` on the wires `e`: a Hadamard on each. -/
def walshOn {w : ℕ} (e : Fin n ↪ Fin w) : CountProgram n w :=
  Program.ofCircuit (Circuit.mapWires e (QPE.hadamards n))

/-- `W⁻¹` on the wires `e`: the inverse of the Hadamard circuit (reversed, adjoint gates). -/
def walshInvOn {w : ℕ} (e : Fin n ↪ Fin w) : CountProgram n w :=
  Program.ofCircuit (Circuit.mapWires e ((QPE.hadamards n).inverse fun _ g => g.adjoint))

/-- One round of controlled `G_F`, the control on wire `0`, in time order: controlled `S_F`, `W⁻¹`,
controlled `(−S₀)` (AE's `ctrlZeroRefl`), `W`. -/
def ctrlGrover (n : ℕ) : CountProgram n (1 + n) :=
  [callCtrlF (Function.Embedding.refl _)] ++ walshInvOn (Fin.natAddEmb 1) ++
    Program.ofCircuit (AE.ctrlZeroRefl n) ++ walshOn (Fin.natAddEmb 1)

/-- Step 2 for `P = 2^p`, `C_F = Λ_{2^p}(G_F)`: for `j = 0, 1, …, p − 1` in this order, `2^j` rounds of
controlled `G_F` with the control on wire `p − 1 − j` and the second register on the last `n` wires
(the wires of QPE's device `j`), as AE's `powersQ`. -/
def cf (p n : ℕ) : CountProgram n (p + n) :=
  ((List.finRange p).map fun j : Fin p =>
    (List.replicate (2 ^ (j : ℕ))
      (Circuit.mapWires (QPE.devWires p n j) (ctrlGrover n))).flatten).flatten

/-- `Count(F, 2^p)` as a program on `p + n` wires, the first register on the first `p` wires.
Step 1 is `W ⊗ W`: `W` on the last `n` wires, then a Hadamard on each of the first `p` wires.
Step 2 is `cf`. Step 4 is QFT's circuit for `F_{2^p}` on the first `p` wires. Step 5 measures the
first `p` wires (`measProj (Fin.castAddEmb n)`). -/
def countProgram (p n : ℕ) : CountProgram n (p + n) :=
  walshOn (Fin.natAddEmb p) ++
    Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb n) (QPE.hadamards p)) ++
    cf p n ++
    Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb n) (QFT.qftCircuit p))

/-- The probability that step 5 of the program measures the outcome `y`. -/
def programProb (p : ℕ) (F : Qubits n → Fin 2) (y : Qubits p) : ℝ :=
  prob (measProj (Fin.castAddEmb n)) ((countProgram p n).run (cBoxes F) (ket 0)) y

end

end QCertBench.COUNT
