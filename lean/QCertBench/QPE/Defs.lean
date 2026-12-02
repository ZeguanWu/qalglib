import QCertBench.QFT.Defs
import QCertBench.AA.Query

/-!
# QPE: quantum phase estimation (definitions)

Item `QPE` (`items/QPE/ITEM.md`), library block `qpe`, the target of the QPE family. This file
only defines; it states and proves nothing. `QCertBench.QPE.Statement` states the item's claims
about these definitions. Later items build on this file, so every definition below is part of
the frozen statement.

## Source

R. Cleve, A. Ekert, C. Macchiavello, M. Mosca, *Quantum algorithms revisited*,
arXiv:quant-ph/9708016v1 (library source `CEMM`), §5 with Figure 6 (pp. 10–11) and Appendix C
(pp. 17–18): "Suppose that `U` is any unitary transformation on `n` qubits and `|ψ⟩` is an
eigenvector of `U` with eigenvalue `e^{2πiφ}`, where `0 ≤ φ < 1`. … We do not explicitly know `U`
or `|ψ⟩` or `e^{2πiφ}`, but instead are given devices that perform controlled-`U`,
controlled-`U^{2^1}`, controlled-`U^{2^2}` (and so on) operations. Also, assume that we are given
a single preparation of the state `|ψ⟩`. From this, our goal is to obtain an `m`-bit estimator of
`φ`." The network of Figure 6 is followed by "the inverse of the QFT (which is the network of
Fig. 5 in the backwards direction)" and a measurement. With R. de Wolf, arXiv:1907.09415v6
(`dW`), §4.6 and Figure 4.2, for the same circuit.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers.** The estimate register (CEMM's `m` qubits) is on the first `m` wires and the
  target register of `U` (CEMM's `n` qubits, here `q`) on the last `q` wires, joined as in
  CIRCUIT (`tensor`, `Fin.append`). The first wire is the most significant bit of the estimate
  (CIRCUIT's `toNat`), as in CEMM (5.1), whose first factor carries `e^{2πi 2^{m-1} φ}`.
* **The devices are oracle boxes** (library issue QPE-2; AGENTS.md rule 3). Device `j < m` is a
  black box of the shared query model (`QCertBench.Query`, item `AA`) on `1 + q` qubits, its first
  wire the control; the statement assumes it performs controlled-`U^{2^j}`, for a universally
  quantified unitary `U`. The program may call each device forward only (no inverse and no
  controlled access: `devAccess`), because CEMM grants the devices and nothing else; the cost of
  making `U^{2^j}` is outside the theorem.
* **The program** `qpeProgram m q` is fixed by `m` and `q` alone, before the devices: Hadamards on
  the `m` estimate wires (CEMM Figure 6; dW: "`H^{⊗n} ⊗ I` would have the same effect"), then
  device `j` for `j = 0, 1, …, m - 1` with its control on wire `m - 1 - j` (Figure 6: `U^{2^j}`
  is controlled by the qubit that ends in `|0⟩ + e^{2πi(2^j φ)}|1⟩`), then the inverse QFT on the
  estimate register: the frozen QFT circuit of item `QFT` reversed with adjoint gates
  (`Circuit.inverse`, CEMM: "Fig. 5 in the backwards direction"). The measurement of the estimate
  register is CIRCUIT's `measProj (Fin.castAddEmb q)`.
* **Amplitudes.** `amp m φ x = 2^{-m} ∑_{y<2^m} e^{2πi(φ - x/2^m) y}`, the coefficient of `|x⟩` in
  CEMM (5.2) (the block's `a_y(φ)`, with its `x` and `y` exchanged).
* **Error** (CEMM App. C, "an error greater than `k/2^m`"): the distance of the estimate
  `x/2^m` from `φ` on the circle `ℝ/ℤ`, `circDist (x/2^m - φ)`, the distance to the nearest
  integer. CEMM measures it as `|δ + t/2^m|` for the outcome `a - t mod 2^m` with
  `-2^{m-1} ≤ t < 2^{m-1}`, which is this distance.
-/

namespace QCertBench.QPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT

noncomputable section

/-! ## The devices -/

/-- Every device acts on `1 + q` qubits: one control qubit and the `q` qubits of `U`. -/
abbrev devSize (m q : ℕ) : Fin m → ℕ :=
  fun _ => 1 + q

/-- The access to the devices: each may be called forward only (no inverse, no controlled
version). -/
def devAccess (m : ℕ) : Fin m → Access :=
  fun _ => ⟨false, false⟩

/-- Programs on the `m + q` qubits of the two registers that may call the `m` devices. -/
abbrev QPEProgram (m q : ℕ) : Type :=
  Program (Fin m) (devSize m q) (devAccess m) (m + q)

/-- The wires of device `j`: first its control, wire `m - 1 - j` of the estimate register, then
the `q` wires of the target register in order. -/
def devWires (m q : ℕ) (j : Fin m) : Fin (1 + q) ↪ Fin (m + q) :=
  ⟨Fin.append (fun _ : Fin 1 => Fin.castAdd q (Fin.rev j)) (Fin.natAdd m), by
    intro a b h
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => rw [Subsingleton.elim a b]
      | right b =>
        rw [Fin.append_left, Fin.append_right] at h
        have h' := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
        omega
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        rw [Fin.append_left, Fin.append_right] at h
        have h' := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
        omega
      | right b =>
        rw [Fin.append_right, Fin.append_right] at h
        rw [(Fin.natAdd_inj m).1 h]⟩

/-- One call of device `j` on its wires. -/
def devCall (m q : ℕ) (j : Fin m) : Instr (QSym (Fin m) (devSize m q) (devAccess m)) (m + q) :=
  ⟨Sum.inr ⟨j, BoxSym.fwd⟩, devWires m q j⟩

/-! ## The program -/

/-- The Hadamards on the `m` wires of a register, wire `0` first. -/
def hadamards (m : ℕ) : Circuit Gate m :=
  (List.finRange m).map hInstr

/-- Step 1: a Hadamard on each estimate wire. -/
def hLayer (m q : ℕ) : QPEProgram m q :=
  Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb q) (hadamards m))

/-- Step 2: the devices `j = 0, 1, …, m - 1` in this order (CEMM Figure 6). -/
def powers (m q : ℕ) : QPEProgram m q :=
  (List.finRange m).map (devCall m q)

/-- Step 3: the inverse QFT on the estimate register, the QFT circuit of item `QFT` reversed with
adjoint gates. -/
def iqft (m q : ℕ) : QPEProgram m q :=
  Program.ofCircuit
    (Circuit.mapWires (Fin.castAddEmb q) ((qftCircuit m).inverse fun _ g => g.adjoint))

/-- The phase-estimation program: steps 1, 2 and 3 in this order. Its estimate register is then
measured (`measProj (Fin.castAddEmb q)`). -/
def qpeProgram (m q : ℕ) : QPEProgram m q :=
  hLayer m q ++ powers m q ++ iqft m q

/-! ## Amplitudes and errors -/

/-- The amplitude of the outcome `x` (an integer `0 ≤ x < 2^m`) after the inverse QFT,
`2^{-m} ∑_{y=0}^{2^m-1} e^{-2πixy/2^m} e^{2πiφy} = 2^{-m} ∑_{y=0}^{2^m-1} e^{2πi(φ - x/2^m) y}`
(CEMM (5.2); the block's `a_x(φ)`). -/
def amp (m : ℕ) (φ : ℝ) (x : ℕ) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * ∑ y ∈ Finset.range (2 ^ m),
    Complex.exp (2 * Real.pi * Complex.I * (((φ - x / 2 ^ m) * y : ℝ) : ℂ))

/-- The distance from `r` to the nearest integer, `|r - round r|`: the distance of `r` from `0` on
the circle `ℝ/ℤ`. The error of an estimate `x/2^m` of a phase `φ` is `circDist (x/2^m - φ)`. -/
def circDist (r : ℝ) : ℝ :=
  |r - round r|

end

end QCertBench.QPE
