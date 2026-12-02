import QCertBench.DFT.Defs
import QCertBench.CIRCUIT.Model

/-!
# QFT: the `n`-qubit Fourier transform and its circuit (definitions)

Item `QFT` (`items/QFT/ITEM.md`), library blocks `product` and `qft`. This file only defines; it
states and proves nothing. `QCertBench.QFT.Statement` states the item's claims about these
definitions. Later items (QPE, item 8, first) build on this file, so every definition below is
part of the frozen statement.

## Sources

* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (library source `dW`), §4.4
  and §4.5 with Figure 4.1 (pp. 31–33).
* R. Cleve, A. Ekert, C. Macchiavello, M. Mosca, *Quantum algorithms revisited*,
  arXiv:quant-ph/9708016v1 (library source `CEMM`), §4, Eqs. (4.1)–(4.6) and Figure 5.
* D. Coppersmith, arXiv:quant-ph/0201067v1 (`Cop`), pp. 2–5; A. Barenco et al.,
  arXiv:quant-ph/9601018v1 (`BEST`), §3, network (10); D. Dervovic et al., arXiv:1802.08227v1
  (`DHM`), §2.2.2–2.2.3, Eqs. (8)–(10).

## Conventions (each is a reading choice listed in `ITEM.md`)

* **Registers and labels** are CIRCUIT's: `n` qubits have the labels `Qubits n`, wire `ℓ` (from
  `0`) is de Wolf's qubit `ℓ + 1`, and a label `k` is the integer `toNat k = ∑_ℓ k_ℓ 2^{n-1-ℓ}`,
  first wire most significant ("`k₁` being the most significant bit", de Wolf §4.5).
* **`F_{2^n}` on `n` qubits** is DFT's matrix `dft (2^n)` with its `Fin (2^n)` labels read as the
  integers of CIRCUIT's labels, through `labelEquiv`.
* **Product states.** `prodState v` is `v₀ ⊗ v₁ ⊗ ⋯ ⊗ v_{n-1}` for one-qubit vectors `v_ℓ`,
  wire `0` first, the order of de Wolf's `⨂_{ℓ=1}^{n}`. `qubitPhase θ` is the one-qubit vector
  `(|0⟩ + e^{2πiθ}|1⟩)/√2`.
* **The circuit** is de Wolf's (§4.5, Figure 4.1; CEMM Figure 5): for each wire `t = 0, …, n-1`
  in turn, a Hadamard on wire `t`, then the controlled-`R_s` gates `s = 2, …, n - t` on wire `t`,
  `R_s` controlled by wire `t + s - 1` (CIRCUIT's `ctrl` has its control on the first wire); then
  the wires are reversed by the `⌊n/2⌋` SWAPs of wires `i` and `n - 1 - i`, `i < ⌊n/2⌋`. The gates
  are CIRCUIT's `Gate.H`, `Gate.ctrl (Gate.R s)` and `Gate.SWAP`.
* **Gate kinds.** `isH`, `isSWAP` and `ctrlPhaseAngle` classify gate symbols, so that the
  statement can restrict a circuit to the gates the sources count and count each kind (CIRCUIT
  review note N1: `Circuit.size` charges 1 per instruction).
-/

namespace QCertBench.QFT

open QCertBench.CIRCUIT

noncomputable section

/-! ## `F_{2^n}` on `n` qubits -/

/-- The labels of `n` qubits as the integers `0, …, 2^n - 1`: Mathlib's base-2 encoding
`finFunctionFinEquiv` (least significant digit first) of the reversed label, so that the first
wire is the most significant bit, as in CIRCUIT's `toNat`. -/
def labelEquiv (n : ℕ) : Qubits n ≃ Fin (2 ^ n) :=
  (Fin.revPerm.arrowCongr (Equiv.refl (Fin 2))).trans finFunctionFinEquiv

/-- The quantum Fourier transform `F_{2^n}` as an `n`-qubit operator: entry `(x, y)` is
`(F_{2^n})_{toNat x, toNat y} = (1/√(2^n)) ω_{2^n}^{toNat x · toNat y}` (de Wolf §4.4: "In case
`N = 2^n` … this will be an `n`-qubit unitary"). -/
def qftOp (n : ℕ) : Op n :=
  (DFT.dft (2 ^ n)).submatrix (labelEquiv n) (labelEquiv n)

/-! ## Product states -/

/-- The product state `v₀ ⊗ v₁ ⊗ ⋯ ⊗ v_{n-1}` of one-qubit vectors `v_ℓ : ℂ²`, wire `0` first:
its amplitude at the label `x` is `∏_ℓ v_ℓ(x_ℓ)`. -/
def prodState {n : ℕ} (v : Fin n → Fin 2 → ℂ) : State n :=
  WithLp.toLp 2 fun x => ∏ ℓ, v ℓ (x ℓ)

/-- The one-qubit vector `(|0⟩ + e^{2πiθ}|1⟩)/√2`. -/
def qubitPhase (θ : ℝ) : Fin 2 → ℂ :=
  ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹,
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))]

/-- The binary fraction `0.k_{n-m+1} ⋯ k_n = ∑_{t=1}^{m} k_{n-m+t} 2^{-t}` of the last `m` bits of
the label `k` (de Wolf §4.5), for `m ≤ n`. With wires counted from `0`, de Wolf's bit `k_{n-m+t}`
is wire `i = n - m + t - 1`, which has the weight `2^{-(i + 1 - (n - m))}`. -/
def binFrac {n : ℕ} (k : Qubits n) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => n - m ≤ (i : ℕ)),
    ((k i : ℕ) : ℝ) / 2 ^ ((i : ℕ) + 1 - (n - m))

/-! ## The circuit -/

/-- The wire `t` of an `n`-qubit register, as the wires of a one-qubit gate. -/
def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => t, fun a b _ => Subsingleton.elim a b⟩

/-- The distinct wires `a, b` of an `n`-qubit register, in this order, as the wires of a two-qubit
gate. -/
def wire2 {n : ℕ} (a b : Fin n) (h : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- The Hadamard on wire `t`. -/
def hInstr {n : ℕ} (t : Fin n) : Instr Gate n :=
  ⟨Gate.H, wire1 t⟩

/-- The `j`-th controlled phase of wire `t`'s pass (`j = 0, 1, …`): `R_{j+2}` on wire `t`,
controlled by wire `t + 1 + j` (de Wolf §4.5: the phases are "conditioned on the values of the
later bits"; Figure 4.1). -/
def crInstr {n : ℕ} (t : Fin n) (j : Fin (n - 1 - t)) : Instr Gate n :=
  ⟨Gate.ctrl (Gate.R ((j : ℕ) + 2)),
    wire2 ⟨(t : ℕ) + 1 + j, by omega⟩ t (by simp [Fin.ext_iff]; omega)⟩

/-- Wire `t`'s pass: the Hadamard on wire `t`, then `R_2, …, R_{n-t}` on wire `t` controlled by
the wires `t + 1, …, n - 1`. -/
def pass {n : ℕ} (t : Fin n) : Circuit Gate n :=
  hInstr t :: (List.finRange (n - 1 - t)).map (crInstr t)

/-- The passes of all wires, `t = 0, 1, …, n - 1` in this order (de Wolf: "starting with
`ℓ = 1`"). -/
def passes (n : ℕ) : Circuit Gate n :=
  (List.finRange n).flatMap pass

/-- The `i`-th SWAP of the reversal: wires `i` and `n - 1 - i`, for `i < ⌊n/2⌋`. -/
def swapInstr {n : ℕ} (i : Fin (n / 2)) : Instr Gate n :=
  ⟨Gate.SWAP, wire2 ⟨i, by omega⟩ ⟨n - 1 - i, by omega⟩ (by simp [Fin.ext_iff]; omega)⟩

/-- The reversal of the wires: the `⌊n/2⌋` SWAPs of wires `i` and `n - 1 - i`. -/
def reversal (n : ℕ) : Circuit Gate n :=
  (List.finRange (n / 2)).map swapInstr

/-- The QFT circuit on `n` qubits: the passes, then the reversal (de Wolf §4.5, Figure 4.1). -/
def qftCircuit (n : ℕ) : Circuit Gate n :=
  passes n ++ reversal n

/-! ## Gate kinds -/

/-- The gate symbol is a Hadamard. -/
def isH : {k : ℕ} → Gate k → Bool
  | _, .H => true
  | _, _ => false

/-- The gate symbol is a SWAP. -/
def isSWAP : {k : ℕ} → Gate k → Bool
  | _, .SWAP => true
  | _, _ => false

/-- The angle `φ` of a phase gate `phase φ` (`R_φ = diag(1, e^{iφ})`), and `none` for every
other gate symbol. -/
def phaseAngle : {k : ℕ} → Gate k → Option ℝ
  | _, .phase φ => some φ
  | _, _ => none

/-- The angle `φ` of a controlled phase gate `ctrl (phase φ)` (a two-qubit gate, `|11⟩ ↦
e^{iφ}|11⟩`), and `none` for every other gate symbol. -/
def ctrlPhaseAngle : {k : ℕ} → Gate k → Option ℝ
  | _, .ctrl g => phaseAngle g
  | _, _ => none

end

end QCertBench.QFT
