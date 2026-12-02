import QCertBench.QPE.Defs
import QCertBench.MEDIAN.Statement
import QCertBench.KICKBACK.Statement

/-!
# JORDANGRAD: Jordan's quantum gradient algorithm (definitions)

Item `JORDANGRAD` (`items/JORDANGRAD/ITEM.md`), library block `jordangrad`. This file only defines;
it states and proves nothing. `QCertBench.JORDANGRAD.Statement` states the item's claims about these
definitions. Later items (`gawgrad`, `aggwtomo`) build on this file, so every definition below is
part of the frozen statement.

## Sources

* A. Gilyén, S. Arunachalam, N. Wiebe, arXiv:1711.00465v3 (library source `GAW17`), §5.2:
  Definitions 17–18, Claim 19, Algorithm 2 (pp. 24–25), Lemma 20 (pp. 25–26), Theorem 21 (pp. 26–27).
  Checked against rendered PDF pages on 2026-11-01.
* J. van Apeldoorn, A. Cornelissen, A. Gilyén, G. Nannicini, arXiv:2207.08800v1 (`AGGW22`), §2.3,
  Lemma 8 (pp. 8–9). Checked against rendered PDF pages on 2026-11-01.
* S. P. Jordan, arXiv:quant-ph/0405146v2 (`Jor04`), pp. 1–2: the adder black box, the ancilla state
  and the kickback.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers.** `d` registers of `n` qubits each, on the `d * n` wires of CIRCUIT: wire `ℓ` of
  register `i` is wire `n i + ℓ` (`regWire`, Mathlib's `finProdFinEquiv`), so register `0` comes
  first and in each register the first wire is the most significant bit (CIRCUIT's `toNat`, used by
  QFT's `qftOp`). `regOf a i` is the label of register `i` in the label `a` of all the wires.
* **Grid labels (Def. 17).** The `n`-qubit label `b` stands for the grid point
  `x(b) = j(b)/2^n - 1/2 + 2^{-n-1}` (`gridPt`), with `j(b) = toNat b`.
* **`QFT_{G_n}` (Def. 18)** is the matrix `qftG n`, entry `(k, x)` being
  `2^{-n/2} e^{2πi 2^n x k}`. As gates (Claim 19) its inverse is `gridIQFT n`, which is QFT's inverse
  circuit between two layers of phase gates; it equals `(qftG n)ᴴ` up to a global phase, which no
  outcome probability sees.
* **The oracle is a black box** of AA's query model (`QCertBench.Query`): one box of `d * n` qubits,
  called forward only (`oracleAccess`), because GAW17 grants "access to a phase oracle" and
  Algorithm 2 makes one forward call. Its action is the hypothesis `IsPhaseBox`, for a universally
  quantified operator: the box is never implemented (AGENTS.md rule 3). It is the scaled oracle as
  printed, `O : |x⟩ ↦ e^{2πi 2^{n_ε} f(y + r x)}|x⟩` (Theorem 21), one call of it being one query.
* **The program** `jordanProgram d n` is fixed by `d` and `n` alone, before the oracle: a Hadamard on
  every wire, one oracle call, the inverse grid QFT on each register. The outcome law `outcomeProb`
  is CIRCUIT's Born rule for measuring all wires.
* **Repetition.** Theorem 21 repeats the program `t` times and takes the median coordinate-wise
  (`jordanEstimate`, with the concrete `medianValue`): `t` independent outcomes on one probability
  space, as in AE's `MedianBoost`. The `t` runs make `t` times the queries of one run.
* **Bit counts.** `n_ε = ⌈log₂(4/(rε))⌉` and `n_M = ⌈log₂(3rM)⌉` are integers and may be negative
  (`nEps`, `nMag`); `n = n_ε + n_M` is positive when `ε < M` (`gridBits`, with the claim `Params`).
-/

namespace QCertBench.JORDANGRAD

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix

noncomputable section

/-! ## Registers and the grid (GAW17 Def. 17) -/

/-- The wires of register `i`, among the `d * n` wires of `d` registers of `n` qubits: wire `ℓ` of
register `i` is wire `n i + ℓ`. -/
def regWire (d n : ℕ) (i : Fin d) : Fin n ↪ Fin (d * n) :=
  ⟨fun ℓ => finProdFinEquiv (i, ℓ), fun a b h => by
    simpa using finProdFinEquiv.injective h⟩

/-- The label of register `i` in a label of all the wires. -/
def regOf {d n : ℕ} (a : Qubits (d * n)) (i : Fin d) : Qubits n :=
  a ∘ regWire d n i

/-- **GAW17 Def. 17**: the grid point `x(b) = j(b)/2^n - 1/2 + 2^{-n-1}` of the `n`-qubit label `b`,
with `j(b) = toNat b` its integer. -/
def gridPt {n : ℕ} (b : Qubits n) : ℝ :=
  (toNat b : ℝ) / 2 ^ n - 1 / 2 + 1 / 2 ^ (n + 1)

/-- The point `(x_1, …, x_d)` of `G_n^d` of a label of all the wires. -/
def gridVec {d n : ℕ} (a : Qubits (d * n)) : Fin d → ℝ :=
  fun i => gridPt (regOf a i)

/-! ## The grid Fourier transform (GAW17 Def. 18, Claim 19) -/

/-- **GAW17 Def. 18**: `QFT_{G_n} : |x⟩ ↦ 2^{-n/2} ∑_{k ∈ G_n} e^{2πi 2^n x k}|k⟩`, as a matrix: entry
`(k, x)` is `2^{-n/2} e^{2πi 2^n x k}`, `x` and `k` being the grid points of the labels. -/
def qftG (n : ℕ) : Op n :=
  Matrix.of fun k x => ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * gridPt x * gridPt k : ℝ) : ℂ))

/-- The offset `a = 1/2 - 2^{-n-1}` of Def. 17: `x(b) = j(b)/2^n - a`. -/
def gridOffset (n : ℕ) : ℝ :=
  1 / 2 - 1 / 2 ^ (n + 1)

/-- The diagonal unitary `D : |j⟩ ↦ e^{-2πi a j}|j⟩` that conjugates the usual QFT in Claim 19, its
global phase `θ_n` kept apart. -/
def gridD (n : ℕ) : Op n :=
  Matrix.diagonal fun j =>
    Complex.exp (-(2 * Real.pi * Complex.I * ((gridOffset n * toNat j : ℝ) : ℂ)))

/-- The global phase of Claim 19, `θ_n = 2π 2^n a²`: `QFT_{G_n} = e^{iθ_n} D QFT_n D`. -/
def gridAngle (n : ℕ) : ℝ :=
  2 * Real.pi * (2 ^ n * gridOffset n ^ 2)

/-- The phase gate of `D†` on wire `t`: `R_φ` with `φ = 2π a 2^{n-1-t}`, the weight of wire `t` in
`j`. -/
def phaseInstr {n : ℕ} (t : Fin n) : Instr Gate n :=
  ⟨Gate.phase (2 * Real.pi * (gridOffset n * 2 ^ (n - 1 - (t : ℕ)))), wire1 t⟩

/-- `D†` as a layer of `n` phase gates ("`U` is a tensor product of `n` phase gates", Claim 19). -/
def gridPhases (n : ℕ) : Circuit Gate n :=
  (List.finRange n).map phaseInstr

/-- `QFT_{G_n}^{-1}` as a circuit, up to the global phase `e^{iθ_n}`: `D†`, QFT's inverse circuit,
`D†`. -/
def gridIQFT (n : ℕ) : Circuit Gate n :=
  gridPhases n ++ (qftCircuit n).inverse (fun _ g => g.adjoint) ++ gridPhases n

/-- An `n`-qubit operator applied to each of the `d` registers, register `0` first. -/
def onRegisters (d : ℕ) {n : ℕ} (M : Op n) : Op (d * n) :=
  ((List.finRange d).map fun i => embed (regWire d n i) M).reverse.prod

/-- The product state `v_0 ⊗ v_1 ⊗ ⋯ ⊗ v_{d-1}` of states of the `d` registers. -/
def regProd {d n : ℕ} (v : Fin d → State n) : State (d * n) :=
  WithLp.toLp 2 fun a => ∏ i, v i (regOf a i)

/-! ## Algorithm 2 -/

/-- The access to the phase oracle: forward calls only. -/
def oracleAccess : Unit → Access :=
  fun _ => ⟨false, false⟩

/-- Programs on the `d * n` wires that may call one black box on all of them. -/
abbrev JProgram (d n : ℕ) : Type :=
  Program Unit (fun _ => d * n) oracleAccess (d * n)

/-- Line 1: a Hadamard on each qubit of the input registers. -/
def hLayer (d n : ℕ) : JProgram d n :=
  Program.ofCircuit (QPE.hadamards (d * n))

/-- Line 2: one call of the oracle on all the wires. -/
def oracleCall (d n : ℕ) : JProgram d n :=
  [⟨Sum.inr ⟨(), BoxSym.fwd⟩, Function.Embedding.refl _⟩]

/-- Line 3: `QFT_{G_n}^{-1}` on each register, register `0` first. -/
def iqftLayer (d n : ℕ) : JProgram d n :=
  (List.finRange d).flatMap fun i =>
    Program.ofCircuit (Circuit.mapWires (regWire d n i) (gridIQFT n))

/-- **GAW17 Algorithm 2**, lines 1–3. -/
def jordanProgram (d n : ℕ) : JProgram d n :=
  hLayer d n ++ oracleCall d n ++ iqftLayer d n

/-- The state the program leaves when the box is `W`, from all qubits in `|0⟩`. -/
def finalState (d n : ℕ) (W : Op (d * n)) : State (d * n) :=
  (jordanProgram d n).run (fun _ => W) (ket 0)

/-- Line 4: the probability of the outcome `a` when all the wires of `χ` are measured. -/
def measureProb {d n : ℕ} (χ : State (d * n)) (a : Qubits (d * n)) : ℝ :=
  prob (measProj (Function.Embedding.refl (Fin (d * n)))) χ a

/-- The probability of the outcome `a` of one run of the program with the box `W`. -/
def outcomeProb (d n : ℕ) (W : Op (d * n)) (a : Qubits (d * n)) : ℝ :=
  measureProb (finalState d n W) a

/-- The Born probability of the event `E` when all the wires of `χ` are measured. -/
def eventProb {d n : ℕ} (χ : State (d * n)) (E : Qubits (d * n) → Prop) [DecidablePred E] : ℝ :=
  ∑ a ∈ Finset.univ.filter E, measureProb χ a

/-- `W` is the phase oracle `|a⟩ ↦ e^{2πi θ(a)}|a⟩` on the basis labels. -/
def IsPhaseBox {d n : ℕ} (W : Op (d * n)) (θ : Qubits (d * n) → ℝ) : Prop :=
  ∀ a, act W (ket a) = Complex.exp (2 * Real.pi * Complex.I * (θ a : ℂ)) • ket a

/-- The state `N^{-d/2} ∑_x e^{2πi θ(x)}|x⟩`, `N^d = 2^{d n}`: GAW17's `|φ⟩` and `|ψ⟩`. -/
def uniformPhase {d n : ℕ} (θ : Qubits (d * n) → ℝ) : State (d * n) :=
  ((Real.sqrt (2 ^ (d * n)) : ℝ) : ℂ)⁻¹ •
    ∑ a, Complex.exp (2 * Real.pi * Complex.I * (θ a : ℂ)) • ket a

/-- The state `N^{-1/2} ∑_x e^{2πi N γ x}|x⟩` of one register, a factor of GAW17's ideal `|ψ⟩`. -/
def regIdeal (n : ℕ) (γ : ℝ) : State n :=
  ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ • ∑ x : Qubits n,
    Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * γ * gridPt x : ℝ) : ℂ)) • ket x

open Classical in
/-- "For all but a `1/1000` fraction of the points `x ∈ G_n^d`": the labels where `p` fails number at
most `2^{d n}/1000`. -/
def AllButFraction {d n : ℕ} (p : Qubits (d * n) → Prop) : Prop :=
  ((Finset.univ.filter fun a => ¬ p a).card : ℝ) ≤ (1 / 1000) * 2 ^ (d * n)

/-! ## Theorem 21: bit counts, repetition and output -/

/-- `n_ε = ⌈log₂(4/(rε))⌉`. -/
def nEps (r ε : ℝ) : ℤ :=
  ⌈Real.logb 2 (4 / (r * ε))⌉

/-- `n_M = ⌈log₂(3rM)⌉`. -/
def nMag (r M : ℝ) : ℤ :=
  ⌈Real.logb 2 (3 * r * M)⌉

/-- `n = n_ε + n_M`, the number of qubits per register, as a natural number (`Params`: it is the
sum when `ε < M`). -/
def gridBits (r ε M : ℝ) : ℕ :=
  (nEps r ε + nMag r M).toNat

/-- The rescaling `N_M/r` of the output: `(N_M/r) g̃_i` estimates `g_i` (Theorem 21's proof). -/
def outputScale (r M : ℝ) : ℝ :=
  (2 : ℝ) ^ nMag r M / r

/-- The number of runs `⌈C log(d/ρ)⌉`. -/
def jordanReps (C : ℝ) (d : ℕ) (ρ : ℝ) : ℕ :=
  ⌈C * Real.log (d / ρ)⌉₊

/-- A median of `t` values: the value at position `⌊t/2⌋` in sorted order, and `0` for no values. -/
def medianValue {t : ℕ} (x : Fin t → ℝ) : ℝ :=
  if h : 0 < t then x (Tuple.sort x ⟨t / 2, Nat.div_lt_self h (by norm_num)⟩) else 0

/-- **Theorem 21's output**: from the outcomes `ω j` of `t` runs, the coordinate-wise median of the
rescaled grid vectors. -/
def jordanEstimate {d n t : ℕ} (r M : ℝ) (ω : Fin t → Qubits (d * n)) : Fin d → ℝ :=
  fun i => medianValue fun j => outputScale r M * gridVec (ω j) i

/-! ## Jordan's adder black box -/

/-- `|a⟩ ↦ |a + b mod 2^{n_o}⟩` on the `n_o` output qubits (Jor04 p. 1: "addition modulo `2^{n_o}`"),
as a permutation matrix. -/
def addOp (no b : ℕ) : Op no :=
  Matrix.of fun x y => if toNat x = (toNat y + b) % 2 ^ no then 1 else 0

/-- The output register's state `2^{-n_o/2} ∑_a e^{-2πi a/2^{n_o}}|a⟩`, the inverse QFT of `|1⟩` in
QFT's convention. Jor04 prints the exponent with `+`; see `ITEM.md`, issue JG-4. -/
def ancillaState (no : ℕ) : State no :=
  ((Real.sqrt (2 ^ no) : ℝ) : ℂ)⁻¹ • ∑ a : Qubits no,
    Complex.exp (-(2 * Real.pi * Complex.I * (((toNat a : ℝ) / 2 ^ no : ℝ) : ℂ))) • ket a

end

end QCertBench.JORDANGRAD
