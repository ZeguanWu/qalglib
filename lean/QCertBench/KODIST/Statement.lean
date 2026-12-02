import QCertBench.KODIST.Model

/-!
# KODIST: the statement (Kothari–O'Donnell Theorem 1.3, Grover with complex phases)

Frozen statement of item `KODIST` (`items/KODIST/ITEM.md`), library blocks `kodist` and
`codeaccess`. The definitions are in `QCertBench.CODEACCESS.Model` and `QCertBench.KODIST.Model`,
also frozen.

**Source.** Kothari–O'Donnell arXiv:2208.07544v1, §1.1 (Theorem 1.3) and §3 (pp. 11–19).

**Claims.**
* `RotIdentity`: KO (17), `e^{iα}(1 + it) = 1 − it` for `α = −2 arctan t`.
* `ControlledRound`: KO Remark 3.3. A round is a controlled operation whose target acts as
  `𝒰 = REFL_p · ROT_{κy}` on the code register when the value bits and ancillas are `|0⟩`, and it
  calls `P`, `P†`, `Y` and `Y†` once each.
* `Prop315`: KO Proposition 3.15, `((𝟙 − 𝒰)/2)|1 + iy⟩ = iμ|1⟩`.
* `Concentration`: KO Theorem 3.18 with the constants `s₀ = 1/16`, `c₀ = 4/5`, `C₀ = 5/4`,
  `δ₀ = 2/9` (Corollary 3.23 with `t = 1`), for every decomposition of `|1⟩` into orthogonal
  eigenvectors of `𝒰` (Notation 3.4).
* `Theorem319`: KO Theorem 3.19 for the program with `κ = 1`: for `s ≤ 1/16` it answers "small"
  with probability at least `2/3` when `|μ| ≤ ε/2`, and "large" when `|μ| ≥ ε`.
* `Theorem13`: KO Theorem 1.3 for the program with `κ = 1/16` (Remark 3.20): for `s ≤ 1`, the same
  between (i) `|μ| ≤ ε/2` and (ii) `ε ≤ |μ| ≤ 2ε`.
* `Samples`: the program calls only `P`, `P†`, `Y` and `Y†`, `4(2^m − 1) + 1` times in all, and
  there is `C`, chosen first, with at most `C/(κε)` calls whenever `κε ≤ 1`.

**Not claimed** (see `ITEM.md`): Theorem 3.18 with the worse constants (35); KO's App. A
(finite-precision `arctan`) and every gate count; §3.6–3.7 (the elementary algorithm, sketched);
anything about inputs outside the two cases.
-/

namespace QCertBench.KODIST

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix
open scoped InnerProductSpace

noncomputable section

/-- **KO (17).** `α = −2 arctan t` gives `e^{iα}(1 + it) = 1 − it`. -/
def RotIdentity : Prop :=
  ∀ t : ℝ, Complex.exp ((angle t : ℂ) * Complex.I) * (1 + (t : ℂ) * Complex.I) =
    1 - (t : ℂ) * Complex.I

/-- **KO Remark 3.3.** For unitary `P` and a value oracle `Y`: the round's operator is
`controlled W` for an operator `W` on the work register that acts as `𝒰 = REFL_p · ROT_{κy}`
(`y = dec ∘ code`) on every code-register state when the value bits and ancillas are `|0⟩`; and
the round calls `P`, `P†`, `Y` and `Y†` once each, four calls in all. -/
def ControlledRound : Prop :=
  ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (κ : ℝ) (P : Op (a + g)) (Y : Op (a + (b + c)))
    (code : Qubits a → Qubits b),
    P ∈ unitaryGroup (Qubits (a + g)) ℂ → IsValueOracle a b c Y code →
    (∃ W : Op ((a + g) + (b + c)),
      (round a g b c dec κ).eval (boxes a g b c P Y) = controlled W ∧
      ∀ v : State (a + g), act W (tensor v (ket 0)) =
        tensor (act (koU P fun ℓ => κ * value dec code ℓ) v) (ket 0)) ∧
    (round a g b c dec κ).calls Box.P Call.fwd = 1 ∧
    (round a g b c dec κ).calls Box.P Call.inv = 1 ∧
    (round a g b c dec κ).calls Box.Y Call.fwd = 1 ∧
    (round a g b c dec κ).calls Box.Y Call.inv = 1 ∧
    (round a g b c dec κ).queries = 4

/-- **KO Proposition 3.15.** `((𝟙 − 𝒰)/2)|1 + iy⟩ = iμ|1⟩`, for a synthesizer with its garbage. -/
def Prop315 : Prop :=
  ∀ (a g : ℕ) (P : Op (a + g)) (p : Qubits a → ℝ) (garb : Qubits a → State g)
    (y : Qubits a → ℝ),
    SynthWith a g P p garb →
    (1 / 2 : ℂ) • (zvec p garb (fun ℓ => 1 + (y ℓ : ℂ) * Complex.I) -
        act (koU P y) (zvec p garb fun ℓ => 1 + (y ℓ : ℂ) * Complex.I)) =
      ((mean p y : ℂ) * Complex.I) • zvec p garb 1

/-- **KO Theorem 3.18** with `s₀ = 1/16`, `c₀ = 4/5`, `C₀ = 5/4`, `δ₀ = 2/9`. If `s² ≤ 1/16²`, then
for every decomposition `|1⟩ = ∑_i u_i` into mutually orthogonal eigenvectors of `𝒰`,
`𝒰 u_i = e^{iθ_i} u_i` with `−π < θ_i ≤ π` (Notation 3.4), the eigenvectors with
`(4/5) · 2|μ| ≤ |θ_i| ≤ (5/4) · 2|μ|` carry weight `∑ ‖u_i‖² ≥ 1 − 2/9`. -/
def Concentration : Prop :=
  ∀ (a g : ℕ) (P : Op (a + g)) (p : Qubits a → ℝ) (garb : Qubits a → State g)
    (y : Qubits a → ℝ),
    SynthWith a g P p garb → secondMoment p y ≤ (1 / 16) ^ 2 →
    ∀ {ι : Type} (s : Finset ι) (u : ι → State (a + g)) (θ : ι → ℝ),
      (∀ i ∈ s, act (koU P y) (u i) = Complex.exp ((θ i : ℂ) * Complex.I) • u i) →
      (∀ i ∈ s, -Real.pi < θ i ∧ θ i ≤ Real.pi) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i, u j⟫_ℂ = 0) →
      ∑ i ∈ s, u i = zvec p garb 1 →
      1 - 2 / 9 ≤ ∑ i ∈ s.filter (fun i => 4 / 5 * (2 * |mean p y|) ≤ |θ i| ∧
          |θ i| ≤ 5 / 4 * (2 * |mean p y|)), ‖u i‖ ^ 2

/-- **KO Theorem 3.19.** For `ε > 0`, a synthesizer `P` for `p` and a value oracle `Y` for
`y = dec ∘ code` with `s² ≤ 1/16²`, the program with `κ = 1` answers "small" with probability at
least `2/3` when `|μ| ≤ ε/2`, and "large" with probability at least `2/3` when `|μ| ≥ ε`. -/
def Theorem319 : Prop :=
  ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (ε : ℝ) (P : Op (a + g)) (Y : Op (a + (b + c)))
    (p : Qubits a → ℝ) (code : Qubits a → Qubits b),
    0 < ε → IsSynthesizer a g P p → IsValueOracle a b c Y code →
    secondMoment p (value dec code) ≤ (1 / 16) ^ 2 →
    (|mean p (value dec code)| ≤ ε / 2 → 2 / 3 ≤ probSmall a g b c dec 1 ε P Y) ∧
    (ε ≤ |mean p (value dec code)| → 2 / 3 ≤ probLarge a g b c dec 1 ε P Y)

/-- **KO Theorem 1.3** (with Remark 3.20's rescaling, `κ = 1/16`). For `ε > 0` and the code for
`y = dec ∘ code` with `𝔼[y²] ≤ 1`, the program distinguishes with confidence at least `2/3`
between (i) `|μ| ≤ ε/2` (answer "small") and (ii) `ε ≤ |μ| ≤ 2ε` (answer "large"). -/
def Theorem13 : Prop :=
  ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (ε : ℝ) (P : Op (a + g)) (Y : Op (a + (b + c)))
    (p : Qubits a → ℝ) (code : Qubits a → Qubits b),
    0 < ε → IsSynthesizer a g P p → IsValueOracle a b c Y code →
    secondMoment p (value dec code) ≤ 1 →
    (|mean p (value dec code)| ≤ ε / 2 → 2 / 3 ≤ probSmall a g b c dec (1 / 16) ε P Y) ∧
    (ε ≤ |mean p (value dec code)| → |mean p (value dec code)| ≤ 2 * ε →
      2 / 3 ≤ probLarge a g b c dec (1 / 16) ε P Y)

/-- **The samples** ("`O(1/ε)` samples"; Remark 3.3). The program calls `P` `2^m` times, `P†`, `Y`
and `Y†` each `2^m − 1` times, and no controlled form: `4(2^m − 1) + 1` uses of the code. And there
is `C`, chosen first, such that the program uses at most `C/(κε)` samples whenever
`0 < κε ≤ 1`. -/
def Samples : Prop :=
  (∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (κ ε : ℝ),
    (koProgram a g b c dec κ ε).calls Box.P Call.fwd = 2 ^ estBits κ ε ∧
    (koProgram a g b c dec κ ε).calls Box.P Call.inv = 2 ^ estBits κ ε - 1 ∧
    (koProgram a g b c dec κ ε).calls Box.Y Call.fwd = 2 ^ estBits κ ε - 1 ∧
    (koProgram a g b c dec κ ε).calls Box.Y Call.inv = 2 ^ estBits κ ε - 1 ∧
    (∀ i : Box, (koProgram a g b c dec κ ε).calls i Call.ctrl = 0 ∧
      (koProgram a g b c dec κ ε).calls i Call.ctrlInv = 0) ∧
    samples (koProgram a g b c dec κ ε) = 4 * (2 ^ estBits κ ε - 1) + 1) ∧
  ∃ C : ℝ, ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (κ ε : ℝ), 0 < κ → 0 < ε → κ * ε ≤ 1 →
    (samples (koProgram a g b c dec κ ε) : ℝ) ≤ C / (κ * ε)

/-- The statement of item `KODIST`. -/
def Statement : Prop :=
  RotIdentity ∧ ControlledRound ∧ Prop315 ∧ Concentration ∧ Theorem319 ∧ Theorem13 ∧ Samples

end

end QCertBench.KODIST
