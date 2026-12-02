import QCertBench.TRACEDIST.Model

/-!
# TRACEDIST: the trace norm and the trace distance (statement)

Item `TRACEDIST` (`items/TRACEDIST/ITEM.md`), library block `tracedist`. The definitions are in
`QCertBench.TRACEDIST.Model`, whose header records the model and quotes the sources. This file
states; it proves nothing. `QCertBench.TRACEDIST.Main` states `statement : Statement`, which
step 3 proves.

## What is stated

The block: "`D(ρ, σ) = ½‖ρ − σ‖₁`, where `‖X‖₁` is the sum of singular values (for Hermitian
`X`, of `|λ_j|`). For pure states `D = √(1 − |⟨ψ|φ⟩|²)`. Holevo–Helstrom: with equal priors the
best measurement tells `ρ` from `σ` with probability `½ + ½D(ρ, σ)`." The claims below are what
Watrous (`TQI`, 2018, author's PDF, §1.1.3) and Nielsen–Chuang (`NC`, 10th Anniversary Edition,
§9.2.1 and §9.2.3) state and prove or derive about the first two sentences, each with its
locator. Formulas were checked against rendered PDF pages (TQI printed p. 34; NC pp. 403, 415) on
2026-10-28.

* `TraceNorm`: `Tr √(A*A)` is real, and `‖A‖₁` is the sum of the singular values of `A` (TQI
  (1.181); the block), with Mathlib's `LinearMap.singularValues`.
* `Hermitian`: for Hermitian `X`, `‖X‖₁ = ∑_j |λ_j|` (the block; the library's edge to
  `spectral`); for density operators `ρ, σ`, `ρ − σ` is Hermitian and
  `D(ρ, σ) = ½ ∑_j |λ_j(ρ − σ)|`.
* `PureStates`: TQI (1.184) `‖αuu* − βvv*‖₁ = √((α + β)² − 4αβ|⟨u, v⟩|²)` for unit vectors
  `u, v` and `α, β ≥ 0`; TQI (1.186) `‖uu* − vv*‖₁ = 2√(1 − |⟨u, v⟩|²)`; and the block's (NC
  (9.97)–(9.99)) `D(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = √(1 − |⟨ψ|φ⟩|²)`.

Not stated (reading choices R2 and R3 in `ITEM.md`): the block's Holevo–Helstrom sentence, which
is TQI Theorem 3.4 and the separate block `helstrom` (item 33, the DIST family's target); TQI
(1.182)–(1.183) and the Schatten-norm properties (1.167)–(1.177); NC (9.12)–(9.14), (9.21),
(9.22), Theorem 9.1 and the metric property (9.31).
-/

namespace QCertBench.TRACEDIST

open Matrix QCertBench.DENSITY
open scoped InnerProductSpace

/-- **The trace norm** (TQI (1.181): "`‖A‖₁ = Tr(√(A*A))`, which is equal to the sum of the
singular values of `A`"; NC (9.11): `tr|A|` with `|A| = √(A†A)`). For every complex matrix `A`
with finite row and column indices:
* the trace of `√(A*A)` is the real number `‖A‖₁`;
* `‖A‖₁` is the sum of the singular values of `A` (Mathlib's `LinearMap.singularValues` of the
  map `x ↦ Ax` between Euclidean spaces: the square roots of the eigenvalues of `A*A`, with
  multiplicity, followed by zeros). -/
def TraceNorm : Prop :=
  ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ),
    trace (cfc Real.sqrt (Aᴴ * A)) = (traceNorm A : ℂ) ∧
    traceNorm A = (toEuclideanLin A).singularValues.sum fun _ s => s

/-- **Hermitian operators** (the block: "`‖X‖₁` is the sum of singular values (for Hermitian `X`,
of `|λ_j|`)"; the library's edge `tracedist` uses `spectral`, NC §9.2.1 and TQI §1.1.3: "For
Hermitian `ρ − σ`, `‖ρ − σ‖₁ = ∑_j |λ_j|`"). On `ℂ^ι`, any finite `ι`:
* a Hermitian `X` with eigenvalues `λ_j` (Mathlib's `Matrix.IsHermitian.eigenvalues`, with
  multiplicity) has `‖X‖₁ = ∑_j |λ_j|`;
* for density operators `ρ, σ`, the difference `ρ − σ` is Hermitian, and
  `D(ρ, σ) = ½ ∑_j |λ_j(ρ − σ)|`. -/
def Hermitian : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ (X : Matrix ι ι ℂ) (hX : X.IsHermitian), traceNorm X = ∑ j, |hX.eigenvalues j|) ∧
    (∀ ρ σ : Matrix ι ι ℂ, IsDensity ρ → IsDensity σ →
      (ρ - σ).IsHermitian ∧
      ∀ h : (ρ - σ).IsHermitian, traceDist ρ σ = (∑ j, |h.eigenvalues j|) / 2)

/-- **Pure states** (TQI §1.1.3, p. 34; NC §9.2.3, p. 415; the block). For unit vectors `u, v`
in `ℂ^ι`, any finite `ι`, with `|⟨u, v⟩|` the absolute value of their inner product:
* TQI (1.184): "`‖αuu* − βvv*‖₁ = √((α + β)² − 4αβ|⟨u, v⟩|²)`, which holds for all unit vectors
  `u, v` and nonnegative real numbers `α, β`";
* TQI (1.186): "for unit vectors `u` and `v`, one has `‖uu* − vv*‖₁ = 2√(1 − |⟨u, v⟩|²)`";
* the block and NC (9.97)–(9.99): `D(|u⟩⟨u|, |v⟩⟨v|) = √(1 − |⟨u|v⟩|²)`. -/
def PureStates : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u v : EuclideanSpace ℂ ι), ‖u‖ = 1 → ‖v‖ = 1 →
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      traceNorm ((α : ℂ) • ketbra u - (β : ℂ) • ketbra v) =
        √((α + β) ^ 2 - 4 * α * β * ‖⟪u, v⟫_ℂ‖ ^ 2)) ∧
    traceNorm (ketbra u - ketbra v) = 2 * √(1 - ‖⟪u, v⟫_ℂ‖ ^ 2) ∧
    traceDist (ketbra u) (ketbra v) = √(1 - ‖⟪u, v⟫_ℂ‖ ^ 2)

/-- The statement of item `TRACEDIST`: the trace norm, its eigenvalue form for Hermitian
operators, and the trace distance of pure states. -/
def Statement : Prop :=
  TraceNorm ∧ Hermitian ∧ PureStates

end QCertBench.TRACEDIST
