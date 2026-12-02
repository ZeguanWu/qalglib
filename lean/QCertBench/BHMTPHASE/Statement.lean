import QCertBench.BHMTPHASE.Defs

/-!
# BHMTPHASE: estimating a phase from an `M`-point Fourier state (statement)

Item `BHMTPHASE` (`items/BHMTPHASE/ITEM.md`), library block `bhmtphase`. The definitions are in
`QCertBench.BHMTPHASE.Defs`, whose header records the model; `F_M` is DFT's matrix (accepted
2026-10-28), the measurement and the Born rule are CIRCUIT's (accepted 2026-10-28), the distance
on the circle and the amplitudes `QPE.amp` are QPE's (accepted 2026-10-28), and `F_{2^m}` on
registers is QFT's (accepted 2026-10-28). This file states; it proves nothing.
`QCertBench.BHMTPHASE.Main` states `statement : Statement`, which step 3 proves.

## Target

G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum amplitude amplification and estimation*,
arXiv:quant-ph/0005055v1 (library source `BHMT`), §4, pp. 15–18: Definitions 8 and 9, Lemma 10
and Theorem 11, with the sentence before Theorem 11. Every formula was checked against rendered
pages of the PDF on 2026-10-28.

* `BasisMeasurement`: the measurement "in the computational basis" of Theorem 11, as a projective
  measurement in CIRCUIT's model.
* `Definition8`: "`F_M|x⟩ = |S_M(x/M)⟩`" for `0 ≤ x ≤ M - 1`, and `|S_M(ω)⟩` is a state.
* `Definition9`: `d(ω₀, ω₁)` is the minimum `min_{z∈ℤ} |z + ω₁ - ω₀|`.
* `Lemma10`: `|⟨S_M(ω₀)|S_M(ω₁)⟩|² = 1` if `Δ = 0`, and `sin²(MΔπ)/(M² sin²(Δπ))` otherwise.
* `Theorem11`: the first display of its proof (`Prob(X = x) = |⟨S_M(x/M)|S_M(ω)⟩|²`); the integer
  case, with the sentence before the theorem (`F_M^{-1}|S_M(x/M)⟩ = |x⟩`); the probability of
  each outcome and its bound `1/(2MΔ)²`; `Prob(d(X/M, ω) ≤ k/M) ≥ 1 - 1/(2(k-1))` for every
  integer `k > 1`; and `Prob(d(X/M, ω) ≤ 1/M) ≥ 8/π²` for `M > 2`. The last two are stated for
  every `0 ≤ ω < 1`; when `Mω` is an integer they follow from the integer case (`ITEM.md`,
  reading R5).
* `RegisterForm` (library issue AE-2): for `M = 2^m`, the same states on CIRCUIT's `m`-qubit
  register with QFT's `F_{2^m}`: Definition 8 on the register, `F_{2^m}^{-1}|S_{2^m}(ω)⟩` has the
  amplitudes `QPE.amp` of CEMM (5.2), and its outcome probabilities are Theorem 11's.

## Not stated (see `ITEM.md`)

* The proof's "fact that for `M > 2`, the given expression attains its minimum at `Δ = 1/(2M)` in
  the range `0 ≤ Δ ≤ 1/M`", which BHMT assert without proof; the `8/π²` bound is proved here by
  another local derivation (issue BHMTPHASE-1).
* "`2πd(ω₀, ω₁)` is the length of the shortest arc on the unit circle" (a remark after
  Definition 9).
* Any circuit for `F_M` with `M` not a power of two (library issue AE-2).
-/

namespace QCertBench.BHMTPHASE

open QCertBench.CIRCUIT Matrix
open scoped InnerProductSpace

noncomputable section

/-- **The measurement in the computational basis** (BHMT Theorem 11; de Wolf §1.2.2): the
projections `|x⟩⟨x|` of `EuclideanSpace ℂ (Fin M)` form a projective measurement, and outcome `x`
has the probability `|φ_x|²`. -/
def BasisMeasurement : Prop :=
  ∀ M : ℕ, IsProjMeas (basisMeas M) ∧
    ∀ (φ : EuclideanSpace ℂ (Fin M)) (x : Fin M), prob (basisMeas M) φ x = ‖φ x‖ ^ 2

/-- **BHMT Definition 8.** For `M > 0` and `0 ≤ ω < 1`, `|S_M(ω)⟩` is a state (a unit vector),
and `F_M|x⟩ = |S_M(x/M)⟩` for every label `0 ≤ x ≤ M - 1`. -/
def Definition8 : Prop :=
  ∀ M : ℕ, 0 < M →
    (∀ ω : ℝ, 0 ≤ ω → ω < 1 → ‖fourierState M ω‖ = 1) ∧
    ∀ x : Fin M,
      toEuclideanCLM (𝕜 := ℂ) (DFT.dft M) (EuclideanSpace.single x 1) =
        fourierState M ((x : ℕ) / M)

/-- **BHMT Definition 9.** `d(ω₀, ω₁) = circleDist ω₀ ω₁` is the minimum of
`|z + ω₁ - ω₀|` over the integers `z`. -/
def Definition9 : Prop :=
  ∀ ω₀ ω₁ : ℝ,
    IsLeast (Set.range fun z : ℤ => |(z : ℝ) + ω₁ - ω₀|) (circleDist ω₀ ω₁)

/-- **BHMT Lemma 10.** For `M > 0`, `0 ≤ ω₀ < 1`, `0 ≤ ω₁ < 1` and `Δ = d(ω₀, ω₁)`: if `Δ = 0`
then `|⟨S_M(ω₀)|S_M(ω₁)⟩|² = 1`; otherwise
`|⟨S_M(ω₀)|S_M(ω₁)⟩|² = sin²(MΔπ)/(M² sin²(Δπ))`. -/
def Lemma10 : Prop :=
  ∀ (M : ℕ) (ω₀ ω₁ : ℝ), 0 < M → 0 ≤ ω₀ → ω₀ < 1 → 0 ≤ ω₁ → ω₁ < 1 →
    (circleDist ω₀ ω₁ = 0 → ‖⟪fourierState M ω₀, fourierState M ω₁⟫_ℂ‖ ^ 2 = 1) ∧
    (circleDist ω₀ ω₁ ≠ 0 →
      ‖⟪fourierState M ω₀, fourierState M ω₁⟫_ℂ‖ ^ 2 =
        Real.sin (M * circleDist ω₀ ω₁ * Real.pi) ^ 2 /
          (M ^ 2 * Real.sin (circleDist ω₀ ω₁ * Real.pi) ^ 2))

/-- **BHMT Theorem 11**, for `M > 0` and `0 ≤ ω < 1`, with `X` the outcome of measuring
`F_M^{-1}|S_M(ω)⟩` in the computational basis (`outcomeProb M ω x = Prob(X = x)`):
* (the proof's first display) `Prob(X = x) = |⟨S_M(x/M)|S_M(ω)⟩|²`;
* if `Mω` is an integer, then `Mω` is a label `x`, `F_M^{-1}|S_M(ω)⟩ = |x⟩` (the sentence before
  the theorem) and `Prob(X = Mω) = 1`;
* otherwise, for every label `x`, with `Δ = d(ω, x/M)`,
  `Prob(X = x) = sin²(MΔπ)/(M² sin²(Δπ)) ≤ 1/(2MΔ)²`;
* for every integer `k > 1`, `Prob(d(X/M, ω) ≤ k/M) ≥ 1 - 1/(2(k-1))`;
* for `M > 2`, `Prob(d(X/M, ω) ≤ 1/M) ≥ 8/π²`. -/
def Theorem11 : Prop :=
  ∀ (M : ℕ) (ω : ℝ), 0 < M → 0 ≤ ω → ω < 1 →
    (∀ x : Fin M,
      outcomeProb M ω x = ‖⟪fourierState M ((x : ℕ) / M), fourierState M ω⟫_ℂ‖ ^ 2) ∧
    (∀ n : ℤ, (M : ℝ) * ω = n →
      ∃ x : Fin M, ((x : ℕ) : ℝ) = M * ω ∧
        toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (fourierState M ω) =
          EuclideanSpace.single x 1 ∧
        outcomeProb M ω x = 1) ∧
    ((∀ n : ℤ, (M : ℝ) * ω ≠ n) → ∀ x : Fin M,
      outcomeProb M ω x =
          Real.sin (M * circleDist ω ((x : ℕ) / M) * Real.pi) ^ 2 /
            (M ^ 2 * Real.sin (circleDist ω ((x : ℕ) / M) * Real.pi) ^ 2) ∧
        outcomeProb M ω x ≤ 1 / (2 * M * circleDist ω ((x : ℕ) / M)) ^ 2) ∧
    (∀ k : ℕ, 1 < k →
      1 - 1 / (2 * ((k : ℝ) - 1)) ≤
        ∑ x ∈ Finset.univ.filter
            (fun x : Fin M => circleDist ((x : ℕ) / M) ω ≤ (k : ℝ) / M),
          outcomeProb M ω x) ∧
    (2 < M →
      8 / Real.pi ^ 2 ≤
        ∑ x ∈ Finset.univ.filter
            (fun x : Fin M => circleDist ((x : ℕ) / M) ω ≤ 1 / M),
          outcomeProb M ω x)

/-- **Library issue AE-2: the case `M = 2^m` on qubit registers.** For `0 ≤ ω < 1`, on CIRCUIT's
`m`-qubit register with QFT's `F_{2^m}` (`qftOp`, whose circuit and inverse circuit are item
`QFT`'s): `F_{2^m}|x⟩ = |S_{2^m}(x/2^m)⟩` (Definition 8); `F_{2^m}^{-1}|S_{2^m}(ω)⟩` is
`∑_x a_x(ω)|x⟩` with QPE's amplitudes `a_x(ω) = 2^{-m} ∑_y e^{2πi(ω - x/2^m)y}` (CEMM (5.2)); and
measuring the register (CIRCUIT's `measProj` on all wires) gives each outcome `x` with
Theorem 11's probability `Prob(X = x)` for `M = 2^m`, the label `x` read as the integer
`toNat x` (QFT's `labelEquiv`). -/
def RegisterForm : Prop :=
  ∀ (m : ℕ) (ω : ℝ), 0 ≤ ω → ω < 1 →
    (∀ x : Qubits m, act (QFT.qftOp m) (ket x) = fourierReg m (toNat x / 2 ^ m)) ∧
    act (QFT.qftOp m)⁻¹ (fourierReg m ω) = ∑ x : Qubits m, QPE.amp m ω (toNat x) • ket x ∧
    ∀ x : Qubits m,
      prob (measProj (Function.Embedding.refl (Fin m))) (act (QFT.qftOp m)⁻¹ (fourierReg m ω)) x =
        outcomeProb (2 ^ m) ω (QFT.labelEquiv m x)

/-- The statement of item `BHMTPHASE`. -/
def Statement : Prop :=
  BasisMeasurement ∧ Definition8 ∧ Definition9 ∧ Lemma10 ∧ Theorem11 ∧ RegisterForm

end

end QCertBench.BHMTPHASE
