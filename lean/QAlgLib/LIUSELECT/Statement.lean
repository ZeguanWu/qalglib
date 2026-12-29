import QAlgLib.CTMODEL.Statement
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# LIUSELECT, part 1: exact rounded select oracles and the catalyst (statement)

Item `LIUSELECT` (`items/LIUSELECT/ITEM.md`), library block `liuselect` (wave 12), family `USYN`.
This file is the frozen statement of the item's first part: Lemma 11 of Liu et al. and the
catalyst state it uses. It defines and states; it proves nothing. Every definition below is part
of the frozen statement. The Clifford+T model is item `CTMODEL`'s. The later parts of the block
(Lemma 7's construction and Lemma 9; Lemma 7's cost (14) and Corollary 1) have their own
statement files.

## Source (formulas checked on rendered pages on 2026-12-08)

Liu et al., *T-efficient unitary synthesis via block-sparse Hamiltonian simulation*,
arXiv:2610.18589v1 (registry key `arxiv:2610.18589`, library label `Liu26`).

* **Lemma 11** (statement pp. 17–18, proof p. 18): "Let `M = 2^μ`, `d = 2^κ`, and `B ≥ κ + 2`,
  and let `W = ∑_x |x⟩⟨x| ⊗ V_x` with `V_x ∈ U(d)`. There are unitaries `Ṽ_x` with
  `‖Ṽ_x − V_x‖ ≤ 2^{2−B}πd`, a fixed `(B+1)`-qubit state `|Ψ⟩`, and a Clifford+T circuit `C` with
  `O(d√(MB) + d²B)` T gates and ancillas such that `C(|x⟩|ψ⟩|0^w⟩|Ψ⟩) = |x⟩ Ṽ_x|ψ⟩ |0^w⟩|Ψ⟩`
  (C3) for all `x` and `ψ`. The same holds, at the same cost, for the inverse, for the singly
  controlled version, and when some branches carry `Ṽ_y†` in place of `Ṽ_x`."
* **The catalyst** (p. 18, proof of Lemma 11): "The fixed catalyst state
  `|Ψ⟩ = 2^{−(B+1)/2} ∑_{k=0}^{2^{B+1}−1} e^{−2πik/2^{B+1}}|k⟩` implements each rounded angle
  exactly by phase kickback [44]. Adding an integer `a` modulo `2^{B+1}` to the catalyst register
  multiplies the state by `e^{2πia/2^{B+1}}` and leaves the catalyst unchanged."
* **Its product form** (p. 10): "`|Ψ⟩ = ⨂_{j=1}^{B+1} (|0⟩ + e^{−2πi/2^j}|1⟩)/√2`, with qubits
  ordered from most to least significant."
* **Conventions** (pp. 2–3): `‖·‖` is the operator norm; `M`, `d`, `μ`, `κ` as in Lemma 2.

## Model (each point is a reading choice listed in `items/LIUSELECT/ITEM.md`)

* **Registers** (R1). The program acts on, in this order, the address `|x⟩` (`μ` qubits), the target
  `|ψ⟩` (`κ` qubits), `w` clean work qubits and the catalyst (`B + 1` qubits), as (C3) writes them.
  The basis state `|k⟩` of a register is the label that encodes `k` with the first wire most
  significant (`CIRCUIT.toNat`), as p. 10 orders the catalyst's qubits.
* **The fixed state** (R2) is the catalyst of the proof (p. 18), `catalyst B`.
* **Exact given the catalyst** (R9): (C3) for every address `x` and every target vector `ψ`
  (`ExactGiven`). The work qubits start in `|0^w⟩` and come back to `|0^w⟩`, and the catalyst comes
  back unchanged, jointly with the output.
* **`O(d√(MB) + d²B)` T gates and ancillas** (R3): one constant `c`, chosen before everything else,
  bounds the T-count of the program (item `CTMODEL`'s `tCount`) and its number of ancillas, the `w`
  work qubits and the `B + 1` catalyst qubits (`CostExact`).
* **"The same holds, at the same cost"** (R4–R7): the same unitaries `Ṽ_x`, the same constant and
  the same bound for the inverse (branch `x` applies `Ṽ_x†`), for the singly controlled version
  (the control is the first address qubit, branch `(b, x)` applies `Ṽ_x^b`), and for every choice of
  branches that carry some `Ṽ_y†` in place of `Ṽ_x` (`mixBranch`).
* **The error** (R8) is the operator norm (Mathlib's `Matrix.Norms.L2Operator`) on `U(d)`; the
  global phase counts. `2^{2−B}πd` is written `4π · 2^κ / 2^B`.
* **Phase kickback** (R10): adding an integer `a` (of either sign) modulo `2^{B+1}` is the basis
  permutation `|k⟩ ↦ |(k + a) mod 2^{B+1}⟩` (`addMod`).
* **The product form** (R11) is stated amplitude by amplitude: the amplitude of `|k⟩` is the
  product over the qubits of the amplitudes of their bits.

## Claims

* `Kickback`, `CatalystProduct`: the catalyst (pp. 18 and 10).
* `Lemma11`: Lemma 11 with its four circuits.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The catalyst -/

/-- **The catalyst** `|Ψ⟩ = 2^{−(B+1)/2} ∑_{k=0}^{2^{B+1}−1} e^{−2πik/2^{B+1}} |k⟩` on `B + 1`
qubits (Liu26 p. 18). The sum runs over the labels `k` of the register, `|k⟩` being the basis state
whose label encodes the integer `toNat k` (first wire most significant). -/
def catalyst (B : ℕ) : State (B + 1) :=
  ((Real.sqrt (2 ^ (B + 1)) : ℝ) : ℂ)⁻¹ • ∑ k : Qubits (B + 1),
    Complex.exp (-(2 * Real.pi * Complex.I * (toNat k : ℂ) / 2 ^ (B + 1))) • ket k

/-- **Adding the integer `a` modulo `2^{B+1}`** to a register of `B + 1` qubits:
`|k⟩ ↦ |(k + a) mod 2^{B+1}⟩` (Liu26 p. 18), a permutation matrix of the basis states. -/
def addMod (B : ℕ) (a : ℤ) : Op (B + 1) :=
  Matrix.of fun z y => if (toNat z : ℤ) = ((toNat y : ℤ) + a) % 2 ^ (B + 1) then 1 else 0

/-- **Phase kickback** (Liu26 p. 18): adding an integer `a` modulo `2^{B+1}` to the catalyst
register multiplies the catalyst by `e^{2πia/2^{B+1}}`. -/
def Kickback : Prop :=
  ∀ (B : ℕ) (a : ℤ),
    act (addMod B a) (catalyst B) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / 2 ^ (B + 1)) • catalyst B

/-- The amplitude of the bit `b` in the qubit state `(|0⟩ + e^{−2πi/2^j}|1⟩)/√2`. -/
def factorAmp (j : ℕ) (b : Fin 2) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
    (if b = 1 then Complex.exp (-(2 * Real.pi * Complex.I / 2 ^ j)) else 1)

/-- **The product form** (Liu26 p. 10): `|Ψ⟩ = ⨂_{j=1}^{B+1} (|0⟩ + e^{−2πi/2^j}|1⟩)/√2`, the
qubits ordered from most to least significant. Wire `i` (counted from `0`, the most significant
first) carries the factor `j = i + 1`, so the amplitude of `|k⟩` is the product over the wires of
the amplitudes of the bits of `k`. -/
def CatalystProduct : Prop :=
  ∀ (B : ℕ) (k : Qubits (B + 1)),
    catalyst B k = ∏ i : Fin (B + 1), factorAmp ((i : ℕ) + 1) (k i)

/-! ## Lemma 11 -/

/-- **Eq. (C3), exact given the catalyst**: on every branch `x` and for every target vector `ψ`,
the program `C` maps `|x⟩|ψ⟩|0^w⟩|Ψ⟩` to `|x⟩ G_x|ψ⟩ |0^w⟩|Ψ⟩`. The registers are, in this order,
the address (`μ` qubits), the target (`κ` qubits), the clean work qubits (`w`) and the catalyst
(`B + 1` qubits). -/
def ExactGiven {μ κ w B : ℕ} (C : Program (((μ + κ) + w) + (B + 1))) (G : Qubits μ → Op κ) :
    Prop :=
  ∀ (x : Qubits μ) (ψ : State κ),
    act (progOp C) (tensor (tensor (tensor (ket x) ψ) (ket (0 : Qubits w))) (catalyst B)) =
      tensor (tensor (tensor (ket x) (act (G x) ψ)) (ket (0 : Qubits w))) (catalyst B)

/-- **A Clifford+T circuit with at most `c · bnd` T gates and ancillas that satisfies (C3)** for
the branches `G`: its T-count, and its number of ancillas (the `w` work qubits and the `B + 1`
catalyst qubits), are at most `c · bnd`. -/
def CostExact (c bnd : ℝ) (μ κ B : ℕ) (G : Qubits μ → Op κ) : Prop :=
  ∃ (w : ℕ) (C : Program (((μ + κ) + w) + (B + 1))),
    (tCount C : ℝ) ≤ c * bnd ∧ ((w + (B + 1) : ℕ) : ℝ) ≤ c * bnd ∧ ExactGiven C G

/-- **Lemma 11's bound** `d√(MB) + d²B`, with `M = 2^μ` and `d = 2^κ`. -/
def bound11 (μ κ B : ℕ) : ℝ :=
  (2 : ℝ) ^ κ * Real.sqrt ((2 : ℝ) ^ μ * B) + ((2 : ℝ) ^ κ) ^ 2 * B

/-- **The singly controlled version**: the control is the first address qubit, and the branch
`(b, x)` applies `G_x^b` (the identity when `b = 0`). -/
def ctrlBranch {μ κ : ℕ} (G : Qubits μ → Op κ) (z : Qubits (1 + μ)) : Op κ :=
  if z (Fin.castAdd μ 0) = 1 then G (fun i => z (Fin.natAdd 1 i)) else 1

/-- **Branches that carry adjoints**: branch `x` carries `G_x` when `s x = none`, and `G_y†` in
its place when `s x = some y`. -/
def mixBranch {μ κ : ℕ} (G : Qubits μ → Op κ) (s : Qubits μ → Option (Qubits μ))
    (x : Qubits μ) : Op κ :=
  match s x with
  | none => G x
  | some y => (G y)ᴴ

/-- **Liu26 Lemma 11** (exact rounded select oracles): there is an absolute constant `c` such that
for all `μ`, `κ`, `B ≥ κ + 2` and all `V_x ∈ U(2^κ)` (`x ∈ {0,1}^μ`) there are unitaries `Ṽ_x` with
`‖Ṽ_x − V_x‖ ≤ 2^{2−B}π·2^κ` and Clifford+T circuits with at most `c (d√(MB) + d²B)` T gates and
ancillas that are exact given the catalyst for the branches `Ṽ_x` (C3), for the inverse, for the
singly controlled version, and for every choice of branches carrying some `Ṽ_y†` in place of
`Ṽ_x`. -/
def Lemma11 : Prop :=
  ∃ c : ℝ, ∀ (μ κ B : ℕ), κ + 2 ≤ B → ∀ V : Qubits μ → Op κ,
    (∀ x, V x ∈ unitaryGroup (Qubits κ) ℂ) →
    ∃ Vt : Qubits μ → Op κ, (∀ x, Vt x ∈ unitaryGroup (Qubits κ) ℂ) ∧
      (∀ x, ‖Vt x - V x‖ ≤ 4 * Real.pi * 2 ^ κ / 2 ^ B) ∧
      CostExact c (bound11 μ κ B) μ κ B Vt ∧
      CostExact c (bound11 μ κ B) μ κ B (fun x => (Vt x)ᴴ) ∧
      CostExact c (bound11 μ κ B) (1 + μ) κ B (ctrlBranch Vt) ∧
      ∀ s : Qubits μ → Option (Qubits μ), CostExact c (bound11 μ κ B) μ κ B (mixBranch Vt s)

/-- **The statement of part 1 of item `LIUSELECT`**: the catalyst and Lemma 11. -/
def Statement : Prop :=
  Kickback ∧ CatalystProduct ∧ Lemma11

end

end QAlgLib.LIUSELECT
