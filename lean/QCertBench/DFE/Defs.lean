import QCertBench.PAULI.Model
import QCertBench.DENSITY.Model
import QCertBench.FIDELITY.Model

/-!
# DFE: direct fidelity estimation (definitions)

Item `DFE` (`items/DFE/ITEM.md`), library block `dfe`, which uses blocks `pauli` (item PAULI),
`fidelity` (item FIDELITY), `tailbounds` and `hoeffding` (Mathlib). This file only defines;
`QCertBench.DFE.Statement` states the item's claims. Every definition below is part of the frozen
statement.

## Source

S. T. Flammia, Y.-K. Liu, *Direct fidelity estimation from few Pauli measurements*,
arXiv:1104.4695v3 (library source `FL11`), pp. 1–2: Eqs. (1)–(10), the Markov sentence and the
paragraph on well-conditioned states; p. 6 for the proofs of (5) and (8), Eqs. (12)–(18).
Formulas checked against rendered PDF pages on 2026-11-10.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Systems.** `n` qubits, `d = 2ⁿ` (`dim n`). Operators are CIRCUIT's `Op n`; the target is a pure
  state `ρ = |ψ⟩⟨ψ|` (DENSITY's `ketbra`, `‖ψ‖ = 1`) and the lab state `σ` is a density operator
  (DENSITY's `IsDensity`). The Pauli operators `W_k` are PAULI's `pauliString k`,
  `k : PauliIndex n` (the `d²` labels), and `χ_ρ(k) = tr(ρ W_k/√d)` is PAULI's `chi`; for Hermitian
  `ρ` it is real, and `chiR` is its real part.
* **Sampling the settings** (FL11 (3)). `k` is drawn with probability `Pr(k) = χ_ρ(k)²`
  (`samplingProb`, law `kLaw`); the `ℓ` settings `k₁, …, k_ℓ` are independent (`settingsLaw`, a
  product measure). `X = χ_σ(k)/χ_ρ(k)` (4) (`estX`; Lean's `x/0 = 0` only matters where
  `Pr(k) = 0`), `Y = (1/ℓ) ∑ Xᵢ` (`estY`), `ℓ = ⌈1/(ε²δ)⌉` (`numSettings`).
* **Measuring a Pauli observable** (FL11 p. 2: "We measure the Pauli observable `W_{kᵢ}` on each of
  these copies of `σ`, and get measurement outcomes `A_ij ∈ {1, −1}`"). The outcome law is the Born
  rule for the projective measurement of `W_k`: outcome `±1` has probability
  `tr(σ (I ± W_k)/2)` (`pauliMeasLaw`; `true` is `+1`, `false` is `−1`, `outVal`). Each of the
  `mᵢ` copies of `σ` is measured once; the outcomes of different copies are independent
  (`outcomesLaw`, a product measure over the slots `(i, j)`, `j < mᵢ`).
* **Copies and the finite-copy estimator.** `mᵢ = ⌈2/(d χ_ρ(kᵢ)² ℓ ε²) log(2/δ)⌉` (6) (`copies`),
  `X̃ᵢ = (1/(mᵢ √d χ_ρ(kᵢ))) ∑_j A_ij` (7) (`estXt`), `Ỹ = (1/ℓ) ∑ X̃ᵢ` (`estYt`), and the total
  number of copies `m = ∑ mᵢ` (`totalCopies`). `log` is the natural logarithm (as in (16)–(18)).
* **The two-stage protocol.** Its success probability (`successProb`) is the probability, over
  the settings and then the outcomes given the settings, that `|Ỹ − tr(ρσ)| ≤ 2ε`: the integral
  over `settingsLaw` of the conditional probability under `outcomesLaw`.
* **Well-conditioned states** (FL11 p. 2): "for all `k`, either `tr(ρW_k) = 0` or
  `|tr(ρW_k)| ≥ α`" (`IsWellConditioned`).
-/

namespace QCertBench.DFE

open Matrix MeasureTheory QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY

noncomputable section

variable {n : ℕ}

/-- The dimension `d = 2ⁿ`, as a real number. -/
abbrev dim (n : ℕ) : ℝ := 2 ^ n

/-- `χ_ρ(k)` as a real number (PAULI's `chi` is real for Hermitian `ρ`). -/
def chiR (ρ : Op n) (k : PauliIndex n) : ℝ := (chi ρ k).re

/-- FL11 (3): `Pr(k) = χ_ρ(k)²`. -/
def samplingProb (ρ : Op n) (k : PauliIndex n) : ℝ := chiR ρ k ^ 2

/-- The law of one sampled setting `k`, `Pr(k) = χ_ρ(k)²`. -/
def kLaw (ρ : Op n) : Measure (PauliIndex n) :=
  ∑ k, ENNReal.ofReal (samplingProb ρ k) • Measure.dirac k

/-- FL11 (4): `X = χ_σ(k)/χ_ρ(k)`. -/
def estX (ρ σ : Op n) (k : PauliIndex n) : ℝ := chiR σ k / chiR ρ k

/-- FL11: `ℓ = ⌈1/(ε²δ)⌉` settings. -/
def numSettings (ε δ : ℝ) : ℕ := ⌈1 / (ε ^ 2 * δ)⌉₊

/-- The law of the `ℓ` independent settings `k₁, …, k_ℓ`. -/
def settingsLaw (ρ : Op n) (ℓ : ℕ) : Measure (Fin ℓ → PauliIndex n) :=
  Measure.pi fun _ => kLaw ρ

/-- FL11: `Y = (1/ℓ) ∑ᵢ Xᵢ`. -/
def estY (ρ σ : Op n) {ℓ : ℕ} (ks : Fin ℓ → PauliIndex n) : ℝ :=
  (1 / ℓ) * ∑ i, estX ρ σ (ks i)

/-- FL11 (6): `mᵢ = ⌈2/(d χ_ρ(kᵢ)² ℓ ε²) log(2/δ)⌉` copies for the setting `kᵢ`. -/
def copies (ρ : Op n) (ℓ : ℕ) (ε δ : ℝ) (k : PauliIndex n) : ℕ :=
  ⌈2 / (dim n * chiR ρ k ^ 2 * ℓ * ε ^ 2) * Real.log (2 / δ)⌉₊

/-- A measurement outcome: `true` is `+1`, `false` is `−1`. -/
def outVal (b : Bool) : ℝ := if b then 1 else -1

/-- The projector `(I ± W_k)/2` onto the `±1` eigenspace of `W_k` (`true` for `+`). -/
def pauliProj (k : PauliIndex n) (b : Bool) : Op n :=
  (1 / 2 : ℂ) • ((1 : Op n) + (outVal b : ℂ) • pauliString k)

/-- Measuring the Pauli observable `W_k` on `σ`: outcome `±1` with probability
`tr(σ (I ± W_k)/2)` (the Born rule for a density operator). -/
def pauliMeasLaw (σ : Op n) (k : PauliIndex n) : Measure Bool :=
  ENNReal.ofReal ((σ * pauliProj k true).trace.re) • Measure.dirac true +
    ENNReal.ofReal ((σ * pauliProj k false).trace.re) • Measure.dirac false

/-- The measurement slots for the settings `ks`: copy `j < mᵢ` of setting `i`. -/
abbrev Slot (ρ : Op n) (ℓ : ℕ) (ε δ : ℝ) (ks : Fin ℓ → PauliIndex n) : Type :=
  Σ i : Fin ℓ, Fin (copies ρ ℓ ε δ (ks i))

/-- The law of all outcomes `A_ij` given the settings: independent Pauli measurements, copy `j`
of setting `i` measured with `W_{kᵢ}`. -/
def outcomesLaw (ρ σ : Op n) (ε δ : ℝ) {ℓ : ℕ} (ks : Fin ℓ → PauliIndex n) :
    Measure (Slot ρ ℓ ε δ ks → Bool) :=
  Measure.pi fun p => pauliMeasLaw σ (ks p.1)

/-- FL11 (7): `X̃ᵢ = (1/(mᵢ √d χ_ρ(kᵢ))) ∑_j A_ij`. -/
def estXt (ρ : Op n) (ℓ : ℕ) (ε δ : ℝ) (k : PauliIndex n) (A : Fin (copies ρ ℓ ε δ k) → Bool) :
    ℝ :=
  1 / (copies ρ ℓ ε δ k * Real.sqrt (dim n) * chiR ρ k) * ∑ j, outVal (A j)

/-- FL11: `Ỹ = (1/ℓ) ∑ᵢ X̃ᵢ`, the estimate. -/
def estYt (ρ : Op n) (ε δ : ℝ) {ℓ : ℕ} (ks : Fin ℓ → PauliIndex n) (A : Slot ρ ℓ ε δ ks → Bool) :
    ℝ :=
  (1 / ℓ) * ∑ i, estXt ρ ℓ ε δ (ks i) fun j => A ⟨i, j⟩

/-- FL11: the total number of copies `m = ∑ᵢ mᵢ`. -/
def totalCopies (ρ : Op n) (ε δ : ℝ) {ℓ : ℕ} (ks : Fin ℓ → PauliIndex n) : ℕ :=
  ∑ i, copies ρ ℓ ε δ (ks i)

/-- The success probability of the protocol with `ℓ` settings: over the settings, then the
outcomes given the settings, `|Ỹ − tr(ρσ)| ≤ 2ε`. -/
def successProb (ρ σ : Op n) (ℓ : ℕ) (ε δ : ℝ) : ℝ :=
  ∫ ks, (outcomesLaw ρ σ ε δ ks).real
      {A | |estYt ρ ε δ ks A - (ρ * σ).trace.re| ≤ 2 * ε} ∂(settingsLaw ρ ℓ)

/-- FL11 p. 2: `ρ` is well-conditioned with parameter `α` if for all `k`, either `tr(ρW_k) = 0` or
`|tr(ρW_k)| ≥ α`. -/
def IsWellConditioned (ρ : Op n) (α : ℝ) : Prop :=
  ∀ k, (ρ * pauliString k).trace = 0 ∨ α ≤ ‖(ρ * pauliString k).trace‖

end

end QCertBench.DFE
