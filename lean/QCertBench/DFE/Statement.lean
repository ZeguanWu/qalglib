import QCertBench.DFE.Defs

/-!
# DFE: direct fidelity estimation (statement)

Item `DFE` (`items/DFE/ITEM.md`), library block `dfe`. The definitions are in
`QCertBench.DFE.Defs`, whose header records the model. This file states; it proves nothing.
`QCertBench.DFE.Main` states `statement : Statement`, which step 3 proves.

## Target

S. T. Flammia, Y.-K. Liu, arXiv:1104.4695v3 (library source `FL11`), pp. 1–2 and 6, checked
against rendered PDF pages on 2026-11-10. For a pure target `ρ = |ψ⟩⟨ψ|` and any state `σ`:

* `Eq1`: (1), `F(ρ, σ) = (tr[(√ρ σ √ρ)^{1/2}])² = tr(ρσ)`, with item FIDELITY's root fidelity
  `fidelity` (so FL11's `F` is its square; FL11's footnote [5]: "Some authors define the square root
  of this as the fidelity").
* `Eq2`: (2), `tr(ρσ) = ∑_k χ_ρ(k) χ_σ(k)`.
* `Eq3`: (3) and footnote [6]: `Pr(k) = χ_ρ(k)²` is a probability distribution.
* `Unbiased`: (4) and "It is easy to see that `E X = tr(ρσ)`".
* `SecondMoment`: (12)–(14): `E X² ≤ 1` and `Var(X) ≤ 1`.
* `Eq5`: (5) with `ℓ = ⌈1/(ε²δ)⌉`: `Pr[|Y − tr(ρσ)| ≥ ε] ≤ δ`.
* `OutcomeMean`: "`E A_ij = √d χ_σ(kᵢ)`" for the Pauli measurement, and "`E Ỹ = Y`".
* `Eq8`: (8) for every choice of the settings: `Pr[|Ỹ − Y| ≥ ε] ≤ δ`.
* `Success`: "with probability `≥ 1 − 2δ`, the fidelity `F(ρ, σ)` lies in the range
  `[Ỹ − 2ε, Ỹ + 2ε]`".
* `Eq9`, `Eq10`: the expected copy counts (9), (10).
* `Markov`: "`Pr(m ≥ t · E(m)) ≤ 1/t`, for all `t ≥ 1`".
* `WellConditioned`: for `ρ` well-conditioned with parameter `α`: "`|X| ≤ 1/α`"; "`mᵢ ≤ 1 +
  2 log(2/δ)/(α²ℓε²)`" with certainty, so `m ≤ ℓ + 2 log(2/δ)/(α²ε²)`; and "we can choose the number
  of measurement settings to be `ℓ = O(log(1/δ)/(α²ε²))`", with `ℓ = ⌈2 log(2/δ)/(α²ε²)⌉`.

## Readings (see `ITEM.md`)

* Parameters: every `n`, every `ε > 0` and `0 < δ < 1`; `ℓ ≥ 1` where `ℓ` is free.
* The settings in `Eq8` and `OutcomeMean` are those of positive probability
  (`χ_ρ(kᵢ) ≠ 0` for all `i`); the others have probability `0`, and `X` is undefined there.
* (13) is printed with `=`; it holds only with `≤` (issue DFE-2), which is what `SecondMoment` states.

## Not stated (see `ITEM.md`)

* "stabilizer states (including the GHZ state) … are well-conditioned with `α = 1`" (PAULI-6) and
  "Dicke states with `k` excitations have `α = O(1/n^k)`": asserted without proof (rule 5).
* The W state (its well-conditioning and its sampling procedure, (19)–(28)), truncating bad events
  ((29)–(30)), dephasing and depolarizing noise, the comparison with tomography and its lower bounds
  (Lemma 1, (31)–(38)), the numerics, and the extension to channels ((11), (39)–(45)): outside the
  block.
-/

namespace QCertBench.DFE

open Matrix MeasureTheory QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY

noncomputable section

/-- **FL11 (1)**: for a pure state `ρ = |ψ⟩⟨ψ|` and a state `σ`, `tr(ρσ)` is real and equals the
square of item FIDELITY's root fidelity `F(ρ, σ)`. -/
def Eq1 : Prop :=
  ∀ (n : ℕ) (ψ : State n) (σ : Op n), ‖ψ‖ = 1 → IsDensity σ →
    (ketbra ψ * σ).trace = (((ketbra ψ * σ).trace.re : ℝ) : ℂ) ∧
    FIDELITY.fidelity (ketbra ψ) σ ^ 2 = (ketbra ψ * σ).trace.re

/-- **FL11 (2)**: `tr(ρσ) = ∑_k χ_ρ(k) χ_σ(k)` for Hermitian `ρ`, `σ`, with real `χ`. -/
def Eq2 : Prop :=
  ∀ (n : ℕ) (ρ σ : Op n), ρ.IsHermitian → σ.IsHermitian →
    (ρ * σ).trace.re = ∑ k, chiR ρ k * chiR σ k

/-- **FL11 (3)** and footnote [6]: for a pure state, `Pr(k) = χ_ρ(k)²` is a probability
distribution. -/
def Eq3 : Prop :=
  ∀ (n : ℕ) (ψ : State n), ‖ψ‖ = 1 →
    (∀ k, 0 ≤ samplingProb (ketbra ψ) k) ∧ ∑ k, samplingProb (ketbra ψ) k = 1 ∧
      IsProbabilityMeasure (kLaw (ketbra ψ))

/-- **FL11 (4)**: `E X = tr(ρσ)`, the expectation over `k ∼ Pr`. -/
def Unbiased : Prop :=
  ∀ (n : ℕ) (ψ : State n) (σ : Op n), ‖ψ‖ = 1 → IsDensity σ →
    ∫ k, estX (ketbra ψ) σ k ∂(kLaw (ketbra ψ)) = (ketbra ψ * σ).trace.re

/-- **FL11 (12)–(14)**: `E X² ≤ 1` and `Var(X) ≤ 1`. -/
def SecondMoment : Prop :=
  ∀ (n : ℕ) (ψ : State n) (σ : Op n), ‖ψ‖ = 1 → IsDensity σ →
    ∫ k, estX (ketbra ψ) σ k ^ 2 ∂(kLaw (ketbra ψ)) ≤ 1 ∧
      ProbabilityTheory.variance (estX (ketbra ψ) σ) (kLaw (ketbra ψ)) ≤ 1

/-- **FL11 (5)**: with `ℓ = ⌈1/(ε²δ)⌉` independent settings, `Pr[|Y − tr(ρσ)| ≥ ε] ≤ δ`. -/
def Eq5 : Prop :=
  ∀ (n : ℕ) (ψ : State n) (σ : Op n) (ε δ : ℝ), ‖ψ‖ = 1 → IsDensity σ → 0 < ε → 0 < δ → δ < 1 →
    (settingsLaw (ketbra ψ) (numSettings ε δ)).real
        {ks | ε ≤ |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re|} ≤ δ

/-- **The Pauli measurement and `E Ỹ = Y`** (FL11 p. 2): measuring `W_k` on a state `σ` has a
probability law with `E A = √d χ_σ(k)`; and for settings of positive probability, the expectation
of `Ỹ` over the outcomes is `Y`. -/
def OutcomeMean : Prop :=
  ∀ (n : ℕ) (σ : Op n), IsDensity σ →
    (∀ k : PauliIndex n, IsProbabilityMeasure (pauliMeasLaw σ k) ∧
      ∫ b, outVal b ∂(pauliMeasLaw σ k) = Real.sqrt (dim n) * chiR σ k) ∧
    ∀ (ψ : State n) (ε δ : ℝ) (ℓ : ℕ) (ks : Fin ℓ → PauliIndex n), ‖ψ‖ = 1 →
      0 < ε → 0 < δ → δ < 1 → 0 < ℓ → (∀ i, chiR (ketbra ψ) (ks i) ≠ 0) →
      ∫ A, estYt (ketbra ψ) ε δ ks A ∂(outcomesLaw (ketbra ψ) σ ε δ ks) =
        estY (ketbra ψ) σ ks

/-- **FL11 (8)**: for every choice of `ℓ ≥ 1` settings `k₁, …, k_ℓ` (of positive probability), with
`mᵢ` copies as in (6), `Pr[|Ỹ − Y| ≥ ε] ≤ δ` over the outcomes. -/
def Eq8 : Prop :=
  ∀ (n : ℕ) (ψ : State n) (σ : Op n) (ε δ : ℝ) (ℓ : ℕ) (ks : Fin ℓ → PauliIndex n),
    ‖ψ‖ = 1 → IsDensity σ → 0 < ε → 0 < δ → δ < 1 → 0 < ℓ →
    (∀ i, chiR (ketbra ψ) (ks i) ≠ 0) →
    (outcomesLaw (ketbra ψ) σ ε δ ks).real
        {A | ε ≤ |estYt (ketbra ψ) ε δ ks A - estY (ketbra ψ) σ ks|} ≤ δ

/-- **FL11 p. 2**: "with probability `≥ 1 − 2δ`, the fidelity `F(ρ, σ)` lies in the range
`[Ỹ − 2ε, Ỹ + 2ε]`", for the protocol with `ℓ = ⌈1/(ε²δ)⌉` settings. -/
def Success : Prop :=
  ∀ (n : ℕ) (ψ : State n) (σ : Op n) (ε δ : ℝ), ‖ψ‖ = 1 → IsDensity σ → 0 < ε → 0 < δ → δ < 1 →
    1 - 2 * δ ≤ successProb (ketbra ψ) σ (numSettings ε δ) ε δ

/-- **FL11 (9)**: for `ℓ ≥ 1` settings, `E(mᵢ) = ∑_{kᵢ} χ_ρ(kᵢ)² mᵢ ≤ 1 + (2d/(ℓε²)) log(2/δ)`. -/
def Eq9 : Prop :=
  ∀ (n : ℕ) (ψ : State n) (ε δ : ℝ) (ℓ : ℕ), ‖ψ‖ = 1 → 0 < ε → 0 < δ → δ < 1 → 0 < ℓ →
    ∫ k, (copies (ketbra ψ) ℓ ε δ k : ℝ) ∂(kLaw (ketbra ψ)) ≤
      1 + 2 * dim n / (ℓ * ε ^ 2) * Real.log (2 / δ)

/-- **FL11 (10)**: with `ℓ = ⌈1/(ε²δ)⌉`, `E(m) ≤ 1 + 1/(ε²δ) + (2d/ε²) log(2/δ)`. -/
def Eq10 : Prop :=
  ∀ (n : ℕ) (ψ : State n) (ε δ : ℝ), ‖ψ‖ = 1 → 0 < ε → 0 < δ → δ < 1 →
    ∫ ks, (totalCopies (ketbra ψ) ε δ ks : ℝ) ∂(settingsLaw (ketbra ψ) (numSettings ε δ)) ≤
      1 + 1 / (ε ^ 2 * δ) + 2 * dim n / ε ^ 2 * Real.log (2 / δ)

/-- **FL11 p. 2, Markov's inequality**: `Pr(m ≥ t · E(m)) ≤ 1/t` for all `t ≥ 1`. -/
def Markov : Prop :=
  ∀ (n : ℕ) (ψ : State n) (ε δ t : ℝ), ‖ψ‖ = 1 → 0 < ε → 0 < δ → δ < 1 → 1 ≤ t →
    (settingsLaw (ketbra ψ) (numSettings ε δ)).real
        {ks | t * ∫ ks', (totalCopies (ketbra ψ) ε δ ks' : ℝ)
            ∂(settingsLaw (ketbra ψ) (numSettings ε δ)) ≤ (totalCopies (ketbra ψ) ε δ ks : ℝ)} ≤
      1 / t

/-- **FL11 p. 2, well-conditioned states**: if `ρ` is well-conditioned with parameter `α > 0`,
* "`|X| ≤ 1/α`" (for every `k` of positive probability);
* "`mᵢ ≤ 1 + 2 log(2/δ)/(α²ℓε²)`" with certainty, hence `m ≤ ℓ + 2 log(2/δ)/(α²ε²)`;
* "we can choose the number of measurement settings to be `ℓ = O(log(1/δ)/(α²ε²))`": with
  `ℓ = ⌈2 log(2/δ)/(α²ε²)⌉`, `Pr[|Y − tr(ρσ)| ≥ ε] ≤ δ` (Hoeffding's inequality in place of
  Chebyshev's). -/
def WellConditioned : Prop :=
  ∀ (n : ℕ) (ψ : State n) (σ : Op n) (α : ℝ), ‖ψ‖ = 1 → IsDensity σ → 0 < α →
    IsWellConditioned (ketbra ψ) α →
    (∀ k, samplingProb (ketbra ψ) k ≠ 0 → |estX (ketbra ψ) σ k| ≤ 1 / α) ∧
    (∀ (ε δ : ℝ) (ℓ : ℕ), 0 < ε → 0 < δ → δ < 1 → 0 < ℓ →
      (∀ k, samplingProb (ketbra ψ) k ≠ 0 →
        (copies (ketbra ψ) ℓ ε δ k : ℝ) ≤ 1 + 2 * Real.log (2 / δ) / (α ^ 2 * ℓ * ε ^ 2)) ∧
      ∀ ks : Fin ℓ → PauliIndex n, (∀ i, samplingProb (ketbra ψ) (ks i) ≠ 0) →
        (totalCopies (ketbra ψ) ε δ ks : ℝ) ≤ ℓ + 2 * Real.log (2 / δ) / (α ^ 2 * ε ^ 2)) ∧
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → δ < 1 →
      (settingsLaw (ketbra ψ) ⌈2 * Real.log (2 / δ) / (α ^ 2 * ε ^ 2)⌉₊).real
          {ks | ε ≤ |estY (ketbra ψ) σ ks - (ketbra ψ * σ).trace.re|} ≤ δ)

/-- The statement of item `DFE`. -/
def Statement : Prop :=
  Eq1 ∧ Eq2 ∧ Eq3 ∧ Unbiased ∧ SecondMoment ∧ Eq5 ∧ OutcomeMean ∧ Eq8 ∧ Success ∧ Eq9 ∧ Eq10 ∧
    Markov ∧ WellConditioned

end

end QCertBench.DFE
