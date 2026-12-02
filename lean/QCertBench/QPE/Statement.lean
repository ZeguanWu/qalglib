import QCertBench.QPE.Defs

/-!
# QPE: quantum phase estimation (statement)

Item `QPE` (`items/QPE/ITEM.md`), library block `qpe`. The definitions are in
`QCertBench.QPE.Defs`, whose header records the model; the circuit and measurement model is
CIRCUIT's (accepted 2026-10-28), the devices are boxes of AA's query model (accepted 2026-10-28),
and the QFT circuit and `F_{2^m}` are QFT's (frozen 2026-10-28, not yet accepted). This file
states; it proves nothing. `QCertBench.QPE.Main` states `statement : Statement`, which step 3
proves.

## Target

R. Cleve, A. Ekert, C. Macchiavello, M. Mosca, *Quantum algorithms revisited*,
arXiv:quant-ph/9708016v1 (library source `CEMM`), §5, Eqs. (5.1)–(5.4) with Figure 6
(pp. 10–11), and Appendix C, (C1)–(C10) and its last sentence (pp. 17–18). Every formula was
checked against rendered pages of the PDF on 2026-10-28.

* `Kickback51`: CEMM (5.1) and Figure 6, the state after the controlled powers, in product form
  and as `∑_y e^{2πiφy}|y⟩` (with the normalization `2^{-m/2}` of the block), the target register
  unchanged; and the uniform register before them (dW §4.6 step 2).
* `InverseQFT52`: CEMM (5.2), the state after the inverse QFT.
* `ExactCase`: CEMM p. 11, "in the special case where `φ = 0.a₁…a_m`, … This will produce the state
  `|a₁⋯a_m⟩` exactly"; also dW §4.6 ("with probability 1").
* `BestEstimate`: CEMM (5.3)–(5.4), "applying the inverse of the QFT produces the best `m`-bit
  approximation of `φ` with probability at least `4/π²`", with the best estimate read on the circle
  (`ITEM.md`, reading R3).
* `Tail`: CEMM App. C, (C3) and (C4)–(C9): the amplitude bound, and "The probability of getting an
  error greater than `k/2^m` is … `< 1/(2k-1)`".
* `Amplified`: CEMM App. C's last sentence, with `m = n + ⌈log₂(1/(2ε) + 1/2)⌉` bits, in the form
  that (C9) proves: an estimate within `1/2^n` of `φ` with probability at least `1 - ε` (CEMM prints
  `1/2^{n+1}`; `ITEM.md`, reading R5 and issue QPE-5).
* `Coherent`: the block's last sentence (Dervovic et al. arXiv:1802.08227v1 (52)–(53); Lin Lin
  arXiv:2201.08309v1 (4.39)): on `∑_j β_j|u_j⟩` the program acts coherently.
* `Cost`: CEMM p. 11, "the above algorithm … consists of `m` controlled-`U^{2^k}` operations, and
  `O(m²)` other operations", counted from the program.

## Not stated (see `ITEM.md`)

* The converse of the exact case (a single basis state only when `φ` is an `m`-bit fraction),
  which the block states and no source proves (issue QPE-4).
* CEMM's "rounding off the resulting `m'`-bit string to its most significant `m` bits" (§5), which
  App. C does not analyse.
* Nielsen–Chuang §5.2.1's form `t = n + ⌈log(2 + 1/2ε)⌉` (no copy available), Lin Lin's tail
  (3.49)–(3.50), Dervovic et al.'s Theorem 3 (stated without proof) and Kitaev's Lemmas 9–10 (block
  `kitaevpe`, item 163).
-/

namespace QCertBench.QPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix

noncomputable section

/-- **The setting of CEMM §5.** `U` is a unitary on `q` qubits; device `j` performs
controlled-`U^{2^j}` (CIRCUIT's `controlled`, control on its first wire); `ψ` satisfies
`U|ψ⟩ = e^{2πiφ}|ψ⟩`; and `0 ≤ φ < 1`. -/
def Setup (m q : ℕ) (U : Op q) (W : Fin m → Op (1 + q)) (ψ : State q) (φ : ℝ) : Prop :=
  U ∈ unitaryGroup (Qubits q) ℂ ∧
  (∀ j : Fin m, W j = controlled (U ^ 2 ^ (j : ℕ))) ∧
  act U ψ = Complex.exp (2 * Real.pi * Complex.I * φ) • ψ ∧
  0 ≤ φ ∧ φ < 1

/-- The probability of the outcome `y` when the estimate register is measured after the program
has run on `|0⟩^{⊗m}|ψ⟩` with the devices `W` (CIRCUIT's Born rule). -/
def outcomeProb (m q : ℕ) (W : Fin m → Op (1 + q)) (ψ : State q) (y : Qubits m) : ℝ :=
  prob (measProj (Fin.castAddEmb q)) ((qpeProgram m q).run W (tensor (ket 0) ψ)) y

/-- **CEMM (5.1), Figure 6; dW §4.6 step 2.** The Hadamards make the estimate register uniform,
`2^{-m/2} ∑_y |y⟩`; then the devices leave
`(|0⟩ + e^{2πi2^{m-1}φ}|1⟩)(|0⟩ + e^{2πi2^{m-2}φ}|1⟩)⋯(|0⟩ + e^{2πiφ}|1⟩) = ∑_{y=0}^{2^m-1} e^{2πiφy}|y⟩`,
each factor and the sum normalized, and the target register in `|ψ⟩`. -/
def Kickback51 : Prop :=
  ∀ (m q : ℕ) (U : Op q) (W : Fin m → Op (1 + q)) (ψ : State q) (φ : ℝ), Setup m q U W ψ φ →
    (hLayer m q).run W (tensor (ket 0) ψ) =
      tensor (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ • ∑ y : Qubits m, ket y) ψ ∧
    (hLayer m q ++ powers m q).run W (tensor (ket 0) ψ) =
      tensor (prodState fun ℓ : Fin m => qubitPhase (2 ^ (m - 1 - (ℓ : ℕ)) * φ)) ψ ∧
    (hLayer m q ++ powers m q).run W (tensor (ket 0) ψ) =
      tensor (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
        ∑ y : Qubits m, Complex.exp (2 * Real.pi * Complex.I * (φ * toNat y)) • ket y) ψ

/-- **CEMM (5.2).** After the inverse QFT the state is `(∑_x a_x(φ)|x⟩)|ψ⟩`, with
`a_x(φ) = 2^{-m} ∑_y e^{-2πixy/2^m} e^{2πiφy}` (`amp`). -/
def InverseQFT52 : Prop :=
  ∀ (m q : ℕ) (U : Op q) (W : Fin m → Op (1 + q)) (ψ : State q) (φ : ℝ), Setup m q U W ψ φ →
    (qpeProgram m q).run W (tensor (ket 0) ψ) =
      tensor (∑ x : Qubits m, amp m φ (toNat x) • ket x) ψ

/-- **CEMM p. 11; dW §4.6.** If `φ = 0.y₁⋯y_m = toNat y / 2^m`, the program produces `|y⟩|ψ⟩`
exactly, and (for a unit vector `ψ`) the measurement gives `y` with probability `1`. -/
def ExactCase : Prop :=
  ∀ (m q : ℕ) (U : Op q) (W : Fin m → Op (1 + q)) (ψ : State q) (φ : ℝ), Setup m q U W ψ φ →
    ∀ y : Qubits m, φ = toNat y / 2 ^ m →
      (qpeProgram m q).run W (tensor (ket 0) ψ) = tensor (ket y) ψ ∧
      (‖ψ‖ = 1 → outcomeProb m q W ψ y = 1)

/-- **CEMM (5.3)–(5.4).** Let `a/2^m` be a best `m`-bit estimate of `φ`, so that `φ = a/2^m + δ`
with `0 < |δ| ≤ 1/2^{m+1}` (`a = 2^m` is allowed and read as the outcome `0`: reading R3). Then the
coefficient of the outcome `a mod 2^m` is the geometric series
`2^{-m} ∑_{y=0}^{2^m-1} (e^{2πiδ})^y = 2^{-m} (1 - (e^{2πiδ})^{2^m}) / (1 - e^{2πiδ})`, and (for a
unit vector `ψ`) that outcome has probability at least `4/π²`. -/
def BestEstimate : Prop :=
  ∀ (m q : ℕ) (U : Op q) (W : Fin m → Op (1 + q)) (ψ : State q) (φ : ℝ), Setup m q U W ψ φ →
    ‖ψ‖ = 1 →
    ∀ (a : ℕ) (y : Qubits m), |φ - a / 2 ^ m| ≤ 1 / 2 ^ (m + 1) → φ ≠ a / 2 ^ m →
      toNat y = a % 2 ^ m →
      amp m φ (toNat y) = ((2 : ℂ) ^ m)⁻¹ * ∑ t ∈ Finset.range (2 ^ m),
        Complex.exp (2 * Real.pi * Complex.I * ((φ - a / 2 ^ m : ℝ) : ℂ)) ^ t ∧
      amp m φ (toNat y) = ((2 : ℂ) ^ m)⁻¹ *
        ((1 - Complex.exp (2 * Real.pi * Complex.I * ((φ - a / 2 ^ m : ℝ) : ℂ)) ^ 2 ^ m) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * ((φ - a / 2 ^ m : ℝ) : ℂ)))) ∧
      4 / Real.pi ^ 2 ≤ outcomeProb m q W ψ y

/-- **CEMM App. C, (C3) and (C4)–(C9).** If `φ` is not a fraction of `2^m`: every outcome `y` has
`|α| ≤ 1/(2^{m+1} e)`, where `α` is its amplitude and `e = circDist (y/2^m - φ)` its error; and
for every integer `k ≥ 1` (and a unit vector `ψ`) the probability of an error greater than `k/2^m`
is less than `1/(2k - 1)`. -/
def Tail : Prop :=
  ∀ (m q : ℕ) (U : Op q) (W : Fin m → Op (1 + q)) (ψ : State q) (φ : ℝ), Setup m q U W ψ φ →
    (∀ a : ℕ, φ ≠ a / 2 ^ m) →
    (∀ y : Qubits m,
      ‖amp m φ (toNat y)‖ ≤ 1 / (2 ^ (m + 1) * circDist (toNat y / 2 ^ m - φ))) ∧
    (‖ψ‖ = 1 → ∀ k : ℕ, 1 ≤ k →
      ∑ y ∈ Finset.univ.filter
          (fun y : Qubits m => (k : ℝ) / 2 ^ m < circDist (toNat y / 2 ^ m - φ)),
        outcomeProb m q W ψ y < (1 : ℝ) / (2 * k - 1))

/-- **CEMM App. C, last sentence, as (C9) proves it** (reading R5). For `ε > 0`, the program with
`m = n + ⌈log₂(1/(2ε) + 1/2)⌉` estimate qubits, fixed from `n` and `ε` before the devices, gives
(for a unit vector `ψ`) an estimate within `1/2^n` of `φ` on the circle with probability at least
`1 - ε`. CEMM prints "within `1/2^{n+1}`"; (C9) with `k = 2^{m-n}` gives `1/2^n` (issue QPE-5). -/
def Amplified : Prop :=
  ∀ (q n : ℕ) (ε : ℝ), 0 < ε →
    let m := n + ⌈Real.logb 2 (1 / (2 * ε) + 1 / 2)⌉₊
    ∀ (U : Op q) (W : Fin m → Op (1 + q)) (ψ : State q) (φ : ℝ), Setup m q U W ψ φ →
      ‖ψ‖ = 1 →
      1 - ε ≤ ∑ y ∈ Finset.univ.filter
          (fun y : Qubits m => circDist (toNat y / 2 ^ m - φ) ≤ 1 / 2 ^ n),
        outcomeProb m q W ψ y

/-- **The block's last sentence** (Dervovic et al. (52)–(53); Lin Lin (4.39); library edge
`qpe → spectral`). On a combination `∑_j β_j|u_j⟩` of eigenvectors `U|u_j⟩ = e^{2πiφ_j}|u_j⟩`
with `0 ≤ φ_j < 1`, the program gives `∑_j β_j (∑_x a_x(φ_j)|x⟩)|u_j⟩`: a superposition of
estimates. -/
def Coherent : Prop :=
  ∀ (m q : ℕ) (U : Op q) (W : Fin m → Op (1 + q)) {ι : Type} (s : Finset ι)
    (u : ι → State q) (φ : ι → ℝ) (β : ι → ℂ),
    U ∈ unitaryGroup (Qubits q) ℂ → (∀ j : Fin m, W j = controlled (U ^ 2 ^ (j : ℕ))) →
    (∀ i ∈ s, act U (u i) = Complex.exp (2 * Real.pi * Complex.I * φ i) • u i) →
    (∀ i ∈ s, 0 ≤ φ i ∧ φ i < 1) →
    (qpeProgram m q).run W (tensor (ket 0) (∑ i ∈ s, β i • u i)) =
      ∑ i ∈ s, β i • tensor (∑ x : Qubits m, amp m (φ i) (toNat x) • ket x) (u i)

/-- **CEMM p. 11**: "`m` controlled-`U^{2^k}` operations, and `O(m²)` other operations". The
program calls each device exactly once and makes `m` calls in all; every other instruction is an
elementary gate on at most two qubits; and with a constant `C` chosen first, there are at most
`C m²` of them. -/
def Cost : Prop :=
  (∀ m q : ℕ, (qpeProgram m q).queries = m ∧
    ∀ j : Fin m, (qpeProgram m q).calls j Call.fwd = 1) ∧
  (∀ m q : ℕ, ∀ i ∈ qpeProgram m q, i.gate.isLeft = true → i.arity ≤ 2) ∧
  ∃ C : ℕ, ∀ m q : ℕ, Circuit.count (fun _ s => s.isLeft) (qpeProgram m q) ≤ C * m ^ 2

/-- The statement of item `QPE`. -/
def Statement : Prop :=
  Kickback51 ∧ InverseQFT52 ∧ ExactCase ∧ BestEstimate ∧ Tail ∧ Amplified ∧ Coherent ∧ Cost

end

end QCertBench.QPE
