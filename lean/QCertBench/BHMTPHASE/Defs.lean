import QCertBench.QPE.Defs

/-!
# BHMTPHASE: estimating a phase from an `M`-point Fourier state (definitions)

Item `BHMTPHASE` (`items/BHMTPHASE/ITEM.md`), library block `bhmtphase`. This file only defines;
it states and proves nothing. `QCertBench.BHMTPHASE.Statement` states the item's claims about
these definitions. Later items (amplitude estimation, counting) build on this file, so every
definition below is part of the frozen statement.

## Source

G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum amplitude amplification and estimation*,
arXiv:quant-ph/0005055v1 (library source `BHMT`), §4, pp. 15–18:
* Eq. (13): "`F_M : |x⟩ ↦ (1/√M) ∑_{y=0}^{M-1} e^{2πixy/M}|y⟩ (0 ≤ x < M)`", for "every integer
  `M ≥ 1`";
* Definition 8: "For any integer `M > 0` and real number `0 ≤ ω < 1`, let
  `|S_M(ω)⟩ = (1/√M) ∑_{y=0}^{M-1} e^{2πiωy}|y⟩`. We then have, for all `0 ≤ x ≤ M - 1`,
  `F_M|x⟩ = |S_M(x/M)⟩`";
* Definition 9: "For any two real numbers `ω₀, ω₁ ∈ ℝ`, let
  `d(ω₀, ω₁) = min_{z∈ℤ} {|z + ω₁ - ω₀|}`";
* Theorem 11: "Let `X` be the discrete random variable corresponding to the classical result of
  measuring `F_M^{-1}|S_M(ω)⟩` in the computational basis."

## Model (each point is a reading choice listed in `ITEM.md`)

* **`F_M` for every `M`** (library issue AE-2). `F_M` is DFT's matrix `DFT.dft M` (item `DFT`,
  accepted), whose entries `(1/√M) e^{2πijk/M}` are Eq. (13)'s, for every `M`, not only powers of
  two. `F_M^{-1}` is its matrix inverse. The labels are `Fin M`, label `y` the integer `y`, and
  the states are vectors of `EuclideanSpace ℂ (Fin M)`. No circuit for `F_M` is claimed: for
  `M = 2^m`, `QCertBench.BHMTPHASE.Statement` relates these states to CIRCUIT's `m`-qubit
  registers and QFT's `F_{2^m}` (`QFT.qftOp`), whose circuit is item `QFT`'s.
* **The measurement in the computational basis** of `EuclideanSpace ℂ (Fin M)` is the projective
  measurement `basisMeas M` with the projections `|x⟩⟨x|`, and outcome probabilities are
  CIRCUIT's Born rule `prob` (item `CIRCUIT`, accepted). `outcomeProb M ω x` is `Prob(X = x)`.
* **Definition 9** is QPE's `circDist` (item `QPE`, accepted): `d(ω₀, ω₁)` is the distance from
  `ω₁ - ω₀` to the nearest integer, `circDist (ω₁ - ω₀)`. The statement shows that it is the
  minimum of Definition 9.
* **`|S_M(ω)⟩` on `m` qubits.** For `M = 2^m`, `fourierReg m ω` is the same state on CIRCUIT's
  `m`-qubit register, label `y` read as the integer `toNat y` (first wire most significant).
-/

namespace QCertBench.BHMTPHASE

open QCertBench.CIRCUIT

noncomputable section

/-- `|S_M(ω)⟩ = (1/√M) ∑_{y=0}^{M-1} e^{2πiωy}|y⟩` (BHMT Definition 8), on the labels `Fin M`. -/
def fourierState (M : ℕ) (ω : ℝ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun y => ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I * ((ω * (y : ℕ) : ℝ) : ℂ))

/-- `d(ω₀, ω₁) = min_{z∈ℤ} |z + ω₁ - ω₀|` (BHMT Definition 9): the distance from `ω₁ - ω₀` to the
nearest integer, QPE's `circDist (ω₁ - ω₀)`. -/
def circleDist (ω₀ ω₁ : ℝ) : ℝ :=
  QPE.circDist (ω₁ - ω₀)

/-- The measurement of `EuclideanSpace ℂ (Fin M)` in the computational basis: outcome `x` has the
projection `|x⟩⟨x|`. -/
def basisMeas (M : ℕ) (x : Fin M) : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single x x 1)

/-- `Prob(X = x)` in BHMT Theorem 11: the probability of the outcome `x` when
`F_M^{-1}|S_M(ω)⟩` is measured in the computational basis (CIRCUIT's Born rule). -/
def outcomeProb (M : ℕ) (ω : ℝ) (x : Fin M) : ℝ :=
  prob (basisMeas M) (Matrix.toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (fourierState M ω)) x

/-- `|S_{2^m}(ω)⟩` on CIRCUIT's `m`-qubit register:
`(1/√(2^m)) ∑_y e^{2πiω toNat y}|y⟩`, the label `y` read as the integer `toNat y`. -/
def fourierReg (m : ℕ) (ω : ℝ) : State m :=
  WithLp.toLp 2 fun y => ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I * ((ω * toNat y : ℝ) : ℂ))

end

end QCertBench.BHMTPHASE
