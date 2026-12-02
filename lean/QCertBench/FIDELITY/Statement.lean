import QCertBench.FIDELITY.Model

/-!
# FIDELITY: the fidelity function (statement)

Item `FIDELITY` (`items/FIDELITY/ITEM.md`), library block `fidelity`. The definition is in
`QCertBench.FIDELITY.Model`, whose header records the model and quotes the sources. This file
states; it proves nothing. `QCertBench.FIDELITY.Main` states `statement : Statement`, which
step 3 proves.

## What is stated

The block: "`F(ρ, σ) = tr √(√ρ σ √ρ)`; for pure states `F = |⟨ψ|φ⟩|`. `F` is symmetric, lies in
`[0, 1]` and is unitarily invariant. Some sources use `F²`; this graph uses the root fidelity of
Nielsen–Chuang and Watrous." The claims below are what Watrous (`TQI`, 2018, author's PDF, §3.2 and
§3.2.1) proves about these sentences, with Nielsen–Chuang's (`NC`, 10th Anniversary Edition,
§9.2.2) forms. Formulas were checked against rendered PDF pages (TQI printed pp. 139–142; NC
pp. 409–410) on 2026-11-01.

* `Forms`: NC (9.53) and the block `Tr √(√P Q √P) = F(P, Q)`, and TQI (3.65)
  `Tr √(√Q P √Q) = F(P, Q)`.
* `Symmetric`: TQI Proposition 3.12, statement 2.
* `Bounds`: TQI Proposition 3.12, statement 5 and the inequality of statement 6, and (3.79).
* `PureStates`: TQI Proposition 3.13, (3.80) and (3.81), and NC (9.60).
* `Invariance`: TQI Proposition 3.12, statement 7 (isometries), and NC (9.61) (unitaries).

Not stated (reading choice R2 in `ITEM.md`): TQI Proposition 3.12, statements 1, 3 and 4 and the
equality case of statement 6; Propositions 3.14 and 3.16, Corollary 3.15; §3.2.2 (Uhlmann's
theorem, the separate block `uhlmann`); NC (9.54)–(9.58), (9.62), (9.74), (9.82), Theorems 9.6
and 9.7, and (9.110) (the separate block `fvdg`).
-/

namespace QCertBench.FIDELITY

open Matrix QCertBench.DENSITY
open scoped InnerProductSpace ComplexOrder

/-- **The two printed forms** (NC (9.53) and the block: `F(ρ, σ) = tr √(ρ^{1/2} σ ρ^{1/2})`; TQI
(3.65): `F(P, Q) = Tr(√(√Q P √Q))`). For positive semidefinite `P`, `Q` on `ℂ^ι`, any finite `ι`,
the trace of each square root is the real number `F(P, Q)` of TQI's definition (3.64). -/
def Forms : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι ℂ), P.PosSemidef → Q.PosSemidef →
    trace (cfc Real.sqrt (cfc Real.sqrt P * Q * cfc Real.sqrt P)) = (fidelity P Q : ℂ) ∧
    trace (cfc Real.sqrt (cfc Real.sqrt Q * P * cfc Real.sqrt Q)) = (fidelity P Q : ℂ)

/-- **Symmetry** (TQI Proposition 3.12, statement 2: `F(P, Q) = F(Q, P)`; the block). -/
def Symmetric : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι ℂ), P.PosSemidef → Q.PosSemidef →
    fidelity P Q = fidelity Q P

/-- **The bounds** (TQI Proposition 3.12 and (3.79); the block's "lies in `[0, 1]`"):
* statement 5: "`F(P, Q) ≥ 0`, with equality if and only if `PQ = 0`";
* statement 6, the inequality: "`F(P, Q)² ≤ Tr(P) Tr(Q)`";
* (3.79): for density operators `ρ, σ`, `0 ≤ F(ρ, σ) ≤ 1`; "`F(ρ, σ) = 0` if and only if `ρ` and
  `σ` have orthogonal images", written as statement 5's `ρσ = 0`; "`F(ρ, σ) = 1` if and only if
  `ρ = σ`". -/
def Bounds : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ P Q : Matrix ι ι ℂ, P.PosSemidef → Q.PosSemidef →
      0 ≤ fidelity P Q ∧
      (fidelity P Q = 0 ↔ P * Q = 0) ∧
      fidelity P Q ^ 2 ≤ (trace P).re * (trace Q).re) ∧
    (∀ ρ σ : Matrix ι ι ℂ, IsDensity ρ → IsDensity σ →
      0 ≤ fidelity ρ σ ∧ fidelity ρ σ ≤ 1 ∧
      (fidelity ρ σ = 0 ↔ ρ * σ = 0) ∧
      (fidelity ρ σ = 1 ↔ ρ = σ))

/-- **Pure states** (the block's "for pure states `F = |⟨ψ|φ⟩|`"). On `ℂ^ι`, any finite `ι`:
* TQI (3.80): `F(P, vv*) = √(v* P v)` for positive semidefinite `P` and every vector `v`;
* TQI (3.81): "for every choice of vectors `u, v`", `F(uu*, vv*) = |⟨u, v⟩|`, so the vectors need
  not be unit vectors;
* NC (9.59)–(9.60): `F(|ψ⟩, ρ) = √⟨ψ|ρ|ψ⟩` for a unit vector `ψ` and a density operator `ρ`, with
  the pure state in the first argument.
The number `v* P v` is real and nonnegative for positive semidefinite `P` (Mathlib's
`Matrix.PosSemidef`); `.re` makes it a real number. -/
def PureStates : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ (P : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι), P.PosSemidef →
      fidelity P (ketbra v) = √(star v.ofLp ⬝ᵥ (P *ᵥ v.ofLp)).re) ∧
    (∀ u v : EuclideanSpace ℂ ι, fidelity (ketbra u) (ketbra v) = ‖⟪u, v⟫_ℂ‖) ∧
    (∀ (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ), ‖ψ‖ = 1 → IsDensity ρ →
      fidelity (ketbra ψ) ρ = √(star ψ.ofLp ⬝ᵥ (ρ *ᵥ ψ.ofLp)).re)

/-- **Invariance** (the block's "unitarily invariant"):
* TQI Proposition 3.12, statement 7: `F(P, Q) = F(VPV*, VQV*)` for positive semidefinite `P`, `Q`
  and every isometry `V` from `ℂ^n` to `ℂ^m` (`V*V = 1`);
* NC (9.61): `F(UρU†, UσU†) = F(ρ, σ)` for density operators `ρ, σ` and a unitary `U`. -/
def Invariance : Prop :=
  (∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      (V : Matrix m n ℂ) (P Q : Matrix n n ℂ), Vᴴ * V = 1 → P.PosSemidef → Q.PosSemidef →
      fidelity (V * P * Vᴴ) (V * Q * Vᴴ) = fidelity P Q) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U ρ σ : Matrix ι ι ℂ), U ∈ unitaryGroup ι ℂ →
      IsDensity ρ → IsDensity σ →
      fidelity (U * ρ * Uᴴ) (U * σ * Uᴴ) = fidelity ρ σ)

/-- The statement of item `FIDELITY`: the root fidelity's printed forms, symmetry, bounds, its
pure-state values and its invariance under isometries and unitaries. -/
def Statement : Prop :=
  Forms ∧ Symmetric ∧ Bounds ∧ PureStates ∧ Invariance

end QCertBench.FIDELITY
