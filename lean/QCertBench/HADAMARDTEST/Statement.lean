import QCertBench.CIRCUIT.Model

/-!
# HADAMARDTEST: the Hadamard test and the SWAP test (statement)

Item `HADAMARDTEST` (`items/HADAMARDTEST/ITEM.md`), library block `hadamardtest`, the target of
family `HTEST`. The block uses `circuit` and `measure` (item `CIRCUIT`, accepted 2026-10-28) and
`kickback` (item `KICKBACK`, accepted 2026-10-28). Registers, states, the elementary gates, the
controlled version `controlled U`, the measurement of wires `measProj`, the Born probability
`prob` and the two-qubit `swapMat` are those of the shared model `QCertBench.CIRCUIT.Model`;
nothing there is redefined. This file adds the definitions below and states the item's claims.
It proves nothing. `QCertBench.HADAMARDTEST.Main` states `statement : Statement`, which step 3
proves.

## Source

* L. Lin, *Lecture Notes on Quantum Algorithms for Scientific Computation*, arXiv:2201.08309v1
  (library source `LL`), §3.1 (the printed page is the PDF page):
  - p. 39–40: Fig. 3.1 (the real Hadamard test), the three-step display of the state, Eq. (3.3)
    and "This is well defined since `-1 ≤ Re⟨ψ|U|ψ⟩ ≤ 1`";
  - p. 40: Eq. (3.4) (`S = diag(1, i)`, "the phase gate"), Fig. 3.2 (`H`, `S†`, controlled-`U`,
    `H`), Eqs. (3.5)–(3.6), and "Combining the results from the two circuits, we obtain the
    estimate to `⟨ψ|U|ψ⟩`";
  - p. 40–41: Example 3.1, Fig. 3.3 (registers `|φ⟩`, `|ψ⟩` in this order, a controlled swap
    between two Hadamards) and Eq. (3.7),
    `p(0) = ½(1 + Re⟨φ, ψ|ψ, φ⟩) = ½(1 + |⟨φ|ψ⟩|²)`.
* Lin Lin Example 3.3, Eq. (3.12) (p. 41) prints the eigenvector case of the variant with `S` in
  place of `S†`; the general form `ImagTestS` is the block's sentence ("with `S = diag(1, i)` the
  sign flips").

Every formula was checked against rendered pages 39–41 of the PDF on 2026-11-09. Fig. 3.2 shows
`S†` (the withdrawn library issue HTEST-1 is confirmed withdrawn).

## Model (reading choices, listed in `ITEM.md`)

* **Registers.** The control qubit is the first wire (Lin Lin's "qubit 0", the top wire of the
  figures) and the system register of `k` qubits is on the last `k` wires, joined as in CIRCUIT
  (`tensor`). The input `|0⟩|ψ⟩` is `tensor (ket ![0]) ψ`.
* **Gates.** A one-qubit gate `g` on the control qubit is `g ⊗ I`, CIRCUIT's
  `embed (Fin.castAddEmb k) g.mat` (`onControl g`; Lin Lin's `H ⊗ I`). Controlled-`U` is CIRCUIT's
  `controlled U = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U`. The phase gate `S = diag(1, i)` of (3.4) is CIRCUIT's
  `R_φ` with `φ = π/2` (`gateS`), and `S†` is CIRCUIT's adjoint symbol of it, `R_{-π/2}`
  (`gateSdag`).
* **Circuits.** The operator of a figure is the product of its steps, the first step acting first
  (CIRCUIT's `Sequential`), as in KICKBACK's reading of CEMM (1.2). `U` is any unitary on `k`
  qubits; it is used once, as controlled-`U`.
* **Measurement.** `p(a)` is CIRCUIT's Born probability `prob` of outcome `|a⟩` when the first
  wire is measured in the computational basis (`measProj (Fin.castAddEmb k)`), `controlProb`.
* **Inner products.** `⟨ψ|U|ψ⟩` is Mathlib's `⟪ψ, act U ψ⟫_ℂ`, conjugate-linear in the first
  argument; `Re` and `Im` are `Complex.re` and `Complex.im`.
* **States.** As in CIRCUIT (reading R1), states are vectors of `State k`. The state identities
  hold for every vector `ψ`; the probabilities assume `‖ψ‖ = 1` (a quantum state).
* **The swap of two registers.** Lin Lin's "`n`-qubit swap gate" of Example 3.1 exchanges two
  `n`-qubit registers (Fig. 3.3). `regSwap n` is the operator of the circuit of `n` CIRCUIT `SWAP`
  gates (matrix `swapMat`), one on wires `i` and `n + i` for each `i`; claim `RegSwap` proves that
  it maps `|u⟩|v⟩` to `|v⟩|u⟩`. The SWAP test is the real Hadamard test with `U = regSwap n` on
  the input `|0⟩|φ⟩|ψ⟩`.
* **No cost claim.** The source states none; each test applies controlled-`U` once.
-/

namespace QCertBench.HADAMARDTEST

open QCertBench.CIRCUIT Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## Definitions -/

/-- A one-qubit gate `g` on the control qubit, the first wire of a `1 + k`-qubit register:
`g ⊗ I` (Lin Lin's `H ⊗ I`). -/
def onControl {k : ℕ} (g : Gate 1) : Op (1 + k) :=
  embed (Fin.castAddEmb k) g.mat

/-- The phase gate `S = diag(1, i)` (Lin Lin Eq. (3.4)): CIRCUIT's phase gate `R_φ` with
`φ = π/2`. -/
def gateS : Gate 1 :=
  Gate.phase (Real.pi / 2)

/-- `S† = diag(1, -i)`, the gate of Lin Lin's Fig. 3.2: CIRCUIT's adjoint symbol of `S`, which is
`R_{-π/2}`. -/
def gateSdag : Gate 1 :=
  Gate.adjoint gateS

/-- The operator of Lin Lin's Fig. 3.1: `H` on the control qubit, then controlled-`U`, then `H`
on the control qubit (the first factor on the right acts first). -/
def realTest {k : ℕ} (U : Op k) : Op (1 + k) :=
  onControl Gate.H * controlled U * onControl Gate.H

/-- The operator of Lin Lin's Fig. 3.2 with the one-qubit gate `g` after the first Hadamard:
`H`, then `g`, both on the control qubit, then controlled-`U`, then `H` on the control qubit.
Fig. 3.2 has `g = S†`. -/
def phaseTest {k : ℕ} (g : Gate 1) (U : Op k) : Op (1 + k) :=
  onControl Gate.H * controlled U * onControl g * onControl Gate.H

/-- `p(a)`: the probability of measuring the control qubit (qubit 0, the first wire) of the state
`φ` in `|a⟩`, by CIRCUIT's Born rule. -/
def controlProb {k : ℕ} (φ : State (1 + k)) (a : Fin 2) : ℝ :=
  prob (measProj (Fin.castAddEmb k)) φ ![a]

/-- The wires `i` and `n + i` of two `n`-qubit registers side by side: qubit `i` of the first
register and qubit `i` of the second. -/
def pairWires {n : ℕ} (i : Fin n) : Fin 2 ↪ Fin (n + n) :=
  ⟨![Fin.castAdd n i, Fin.natAdd n i], fun a b h => by
    have hne : Fin.castAdd n i ≠ Fin.natAdd n i := fun h' => by
      have hv : (i : ℕ) = n + i := congrArg Fin.val h'
      have hi := i.isLt
      omega
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hne
    · exact absurd h.symm hne
    · rfl⟩

/-- The circuit of `n` SWAP gates that exchanges two `n`-qubit registers: a `SWAP` on the wires
`i` and `n + i` for `i = 0, 1, …, n - 1`, in this order. -/
def swapCircuit (n : ℕ) : Circuit Gate (n + n) :=
  (List.finRange n).map fun i => ⟨Gate.SWAP, pairWires i⟩

/-- Lin Lin's "`n`-qubit swap gate" (Example 3.1, Fig. 3.3), the swap of two `n`-qubit
registers: the operator of `swapCircuit n` over CIRCUIT's elementary gates. -/
def regSwap (n : ℕ) : Op (n + n) :=
  Circuit.eval (fun _ g => g.mat) (swapCircuit n)

/-! ## Claims -/

/-- **The phase gate** (Lin Lin Eq. (3.4)): `S = diag(1, i)`; the gate `S†` of Fig. 3.2 is
`diag(1, -i)`, the adjoint of `S`. -/
def PhaseGate : Prop :=
  gateS.mat = op1 !![1, 0; 0, Complex.I] ∧
  gateSdag.mat = op1 !![1, 0; 0, -Complex.I] ∧
  gateSdag.mat = (gateS.mat)ᴴ

/-- **The real Hadamard test** (Lin Lin Fig. 3.1, the display before Eq. (3.3), Eq. (3.3)). For a
unitary `U`, the circuit maps `|0⟩|ψ⟩` by
`|0⟩|ψ⟩ ↦ (1/√2)(|0⟩ + |1⟩)|ψ⟩ ↦ (1/√2)(|0⟩|ψ⟩ + |1⟩U|ψ⟩)
  ↦ ½|0⟩(|ψ⟩ + U|ψ⟩) + ½|1⟩(|ψ⟩ - U|ψ⟩)`,
and for a state `ψ` the probability of measuring qubit 0 in `|0⟩` is
`p(0) = ½(1 + Re⟨ψ|U|ψ⟩)` (3.3), which is well defined since `-1 ≤ Re⟨ψ|U|ψ⟩ ≤ 1`. -/
def RealTest : Prop :=
  ∀ (k : ℕ) (U : Op k) (ψ : State k), U ∈ unitaryGroup (Qubits k) ℂ →
    act (onControl Gate.H) (tensor (ket ![0]) ψ) =
        tensor (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ket ![1])) ψ ∧
    act (controlled U * onControl Gate.H) (tensor (ket ![0]) ψ) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tensor (ket ![0]) ψ + tensor (ket ![1]) (act U ψ)) ∧
    act (realTest U) (tensor (ket ![0]) ψ) =
        (1 / 2 : ℂ) • tensor (ket ![0]) (ψ + act U ψ) +
          (1 / 2 : ℂ) • tensor (ket ![1]) (ψ - act U ψ) ∧
    (‖ψ‖ = 1 →
      controlProb (act (realTest U) (tensor (ket ![0]) ψ)) 0 = (1 + (⟪ψ, act U ψ⟫_ℂ).re) / 2 ∧
      -1 ≤ (⟪ψ, act U ψ⟫_ℂ).re ∧ (⟪ψ, act U ψ⟫_ℂ).re ≤ 1)

/-- **The imaginary Hadamard test** (Lin Lin Fig. 3.2, Eqs. (3.5)–(3.6)): with `S†` after the
first Hadamard, the circuit maps `|0⟩|ψ⟩` to `½|0⟩(|ψ⟩ - iU|ψ⟩) + ½|1⟩(|ψ⟩ + iU|ψ⟩)` (3.5), and
for a state `ψ` the probability of measuring qubit 0 in `|0⟩` is `p(0) = ½(1 + Im⟨ψ|U|ψ⟩)`
(3.6). -/
def ImagTest : Prop :=
  ∀ (k : ℕ) (U : Op k) (ψ : State k), U ∈ unitaryGroup (Qubits k) ℂ →
    act (phaseTest gateSdag U) (tensor (ket ![0]) ψ) =
        (1 / 2 : ℂ) • tensor (ket ![0]) (ψ - Complex.I • act U ψ) +
          (1 / 2 : ℂ) • tensor (ket ![1]) (ψ + Complex.I • act U ψ) ∧
    (‖ψ‖ = 1 →
      controlProb (act (phaseTest gateSdag U) (tensor (ket ![0]) ψ)) 0 =
        (1 + (⟪ψ, act U ψ⟫_ℂ).im) / 2)

/-- **The phase gate `S` in place of `S†`** (block `hadamardtest`: "with `S = diag(1, i)` the sign
flips"; Lin Lin Example 3.3, Eq. (3.12), prints the eigenvector case): the circuit maps `|0⟩|ψ⟩`
to `½|0⟩(|ψ⟩ + iU|ψ⟩) + ½|1⟩(|ψ⟩ - iU|ψ⟩)`, and for a state `ψ`,
`p(0) = ½(1 - Im⟨ψ|U|ψ⟩)`. -/
def ImagTestS : Prop :=
  ∀ (k : ℕ) (U : Op k) (ψ : State k), U ∈ unitaryGroup (Qubits k) ℂ →
    act (phaseTest gateS U) (tensor (ket ![0]) ψ) =
        (1 / 2 : ℂ) • tensor (ket ![0]) (ψ + Complex.I • act U ψ) +
          (1 / 2 : ℂ) • tensor (ket ![1]) (ψ - Complex.I • act U ψ) ∧
    (‖ψ‖ = 1 →
      controlProb (act (phaseTest gateS U) (tensor (ket ![0]) ψ)) 0 =
        (1 - (⟪ψ, act U ψ⟫_ℂ).im) / 2)

/-- **Combining the two circuits** (Lin Lin §3.1, after Eq. (3.6): "Combining the results from
the two circuits, we obtain the estimate to `⟨ψ|U|ψ⟩`"): the outcome-0 probabilities `p_Re(0)` of
Fig. 3.1 and `p_Im(0)` of Fig. 3.2 determine `⟨ψ|U|ψ⟩ = (2p_Re(0) - 1) + i(2p_Im(0) - 1)`. -/
def Combined : Prop :=
  ∀ (k : ℕ) (U : Op k) (ψ : State k), U ∈ unitaryGroup (Qubits k) ℂ → ‖ψ‖ = 1 →
    ⟪ψ, act U ψ⟫_ℂ =
      ((2 * controlProb (act (realTest U) (tensor (ket ![0]) ψ)) 0 - 1 : ℝ) : ℂ) +
        ((2 * controlProb (act (phaseTest gateSdag U) (tensor (ket ![0]) ψ)) 0 - 1 : ℝ) : ℂ) *
          Complex.I

/-- **The swap of two registers** (Lin Lin Example 3.1, Fig. 3.3): the circuit of `n` SWAP gates
is unitary and maps `|u⟩|v⟩` to `|v⟩|u⟩` for any two `n`-qubit vectors. -/
def RegSwap : Prop :=
  ∀ n : ℕ, regSwap n ∈ unitaryGroup (Qubits (n + n)) ℂ ∧
    ∀ u v : State n, act (regSwap n) (tensor u v) = tensor v u

/-- **The SWAP test** (Lin Lin Example 3.1, Fig. 3.3, Eq. (3.7)): the real Hadamard test with `U`
the swap of the two registers holding the states `|φ⟩|ψ⟩` gives outcome 0 with probability
`p(0) = ½(1 + Re⟨φ, ψ|ψ, φ⟩) = ½(1 + |⟨φ|ψ⟩|²)`. -/
def SwapTest : Prop :=
  ∀ (n : ℕ) (φ ψ : State n), ‖φ‖ = 1 → ‖ψ‖ = 1 →
    controlProb (act (realTest (regSwap n)) (tensor (ket ![0]) (tensor φ ψ))) 0 =
        (1 + (⟪tensor φ ψ, tensor ψ φ⟫_ℂ).re) / 2 ∧
    (1 + (⟪tensor φ ψ, tensor ψ φ⟫_ℂ).re) / 2 = (1 + ‖⟪φ, ψ⟫_ℂ‖ ^ 2) / 2

/-- The statement of item `HADAMARDTEST`. -/
def Statement : Prop :=
  PhaseGate ∧ RealTest ∧ ImagTest ∧ ImagTestS ∧ Combined ∧ RegSwap ∧ SwapTest

end

end QCertBench.HADAMARDTEST
