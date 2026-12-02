import QCertBench.DUHAMEL.Basic
import QCertBench.DENSITY.Model
import QCertBench.SVD.Model
import QCertBench.SCHROD.Defs

/-!
# RANDDEPHASE: evolution for a uniformly random time dephases in the eigenbasis (statement)

Item `RANDDEPHASE` (`items/RANDDEPHASE/ITEM.md`), library block `randdephase` (library version
2026-11-22, wave 10): a target of family `RANDMETH`, used by family `SSOQLSP`. This file defines
the random-time map and the characteristic function of the uniform time, and states the block's
claims; it proves nothing. `QCertBench.RANDDEPHASE.Main` proves `statement`.

## Sources

* `BKS09`: Boixo, Knill, Somma, "Eigenpath traversal by phase randomization", arXiv:0903.1652v2:
  §II B, Theorem 1 and Eq. (4), p. 3 ("`R^T_l(|ψ̃(l)⟩⟨ψ̃_j(l)|) = Φ(ω_j)|ψ̃(l)⟩⟨ψ̃_j(l)|`", with `Φ`
  the characteristic function of the time `T`); its proof in the Appendix, Eq. (23), p. 10, which
  holds for any distribution of the time:
  `∫ e^{−iH̃t}(|ψ̃⟩⟨ψ̃_j|)e^{iH̃t} dμ(t) = ∫ e^{iω_j t} dμ(t) |ψ̃⟩⟨ψ̃_j|`.
* `CXS14`: Chiang, Xu, Somma, "Improved bounds for eigenpath traversal", arXiv:1311.7073v1:
  §III B, Eq. (12), `ρ_{j+1} = ∫ dt e^{−iH(s_{j+1})t} ρ_j e^{iH(s_{j+1})t}` (density `f(t)`), and the
  sentence before Eq. (13), "Since evolving with `H(s_{j+1})` leaves the eigenstate `|ψ(s_{j+1})⟩`
  invariant (up to a global phase), we have `Pr(j+1) = … = ⟨ψ(s_{j+1})|ρ_j|ψ(s_{j+1})⟩`", p. 5;
  Eq. (15), the coherence factor `ε' = ‖∫ dt f(t) e^{iΔt}‖`, p. 5; App. C, before Eq. (C1), p. 8:
  `‖∫ dt f(t) e^{−iH(s_{j+1})t}|ψ̄^⊥(s_{j+1})⟩‖ ≤ ε'` for every unit state orthogonal to
  `|ψ(s_{j+1})⟩`, giving `c_{j+1} ≤ ε' ‖P^⊥_{j+1} ρ_j |ψ(s_{j+1})⟩‖` (C1).
* `SSO19`: Subaşı, Somma, Orsucci, arXiv:1805.10549v2, p. 3: "The evolution time can be sampled from
  the uniform distribution `t^j ∈ [0, 2π/Δ*(s^j)]` [BKS09, CXS14] and satisfies
  `⟨t^j⟩ = π/(Δ*(s^j))`"; for the second algorithm, uniform in `[0, 2π/√Δ*(s^j)]`.

Formulas were checked against the TeX sources of the three papers and the layout text of their
PDFs on 2026-11-22.

## Model and representation choices (reading choices in `ITEM.md`)

* Vectors are `EuclideanSpace ℂ ι` for a finite type `ι` (the source's `ℂ^d`); a matrix acts on
  them by item SCHROD's `mv` (`Matrix.toEuclideanCLM`). `⟨ψ|ρ|ψ⟩` is `⟪ψ, mv ρ ψ⟫_ℂ`;
  `|u⟩⟨v|` is item SVD's `outer u v`; `|ψ⟩⟨ψ|` is item DENSITY's `ketbra ψ`; density operators
  are DENSITY's `IsDensity`. `P^⊥_ψ = 1 − |ψ⟩⟨ψ|`.
* `e^{−itH}` is item DUHAMEL's `evol H t`; `e^{itH}` is `evol H (−t)`.
* The random time is uniform on `[0, τ]`; the expectation over it is the interval integral
  `(1/τ) ∫₀^τ … dt` (block (D)). The matrix-valued integral is Mathlib's Bochner integral in the
  normed space of matrices with the L2 operator norm (scope `Matrix.Norms.L2Operator`, as in items
  DUHAMEL, TORDERED and LCHS); its value does not depend on that choice of norm.
* Eigenvalues of the Hermitian `H` are real numbers `E : ℝ` with `mv H u = (E : ℂ) • u`.
* The coherence factor `ε' = sup_{|ω| ≥ Δ} |Φ_τ(ω)|` of block (c) is written as: the bound holds for
  every `ε'` with `|Φ_τ(ω)| ≤ ε'` whenever `|ω| ≥ Δ`. The least such `ε'` is the supremum, so this
  is the same claim; it also gives SSO19's `1/π` directly through (d).
-/

namespace QCertBench.RANDDEPHASE

open Matrix QCertBench.DENSITY QCertBench.SCHROD
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-- **The random-time map** (block (D); CXS14 Eq. (12) for the uniform density `f = 1/τ` on
`[0, τ]`): `R_{H,τ}(ρ) = (1/τ) ∫₀^τ e^{−itH} ρ e^{itH} dt`. -/
def randEvol {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (τ : ℝ)
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  τ⁻¹ • ∫ t in (0 : ℝ)..τ, DUHAMEL.evol H t * ρ * DUHAMEL.evol H (-t)

/-- **The characteristic function of the uniform time on `[0, τ]`** (block (D); BKS09 Theorem 1's
`Φ`): `Φ_τ(ω) = (1/τ) ∫₀^τ e^{iωt} dt`. -/
def uniformCharFun (τ ω : ℝ) : ℂ :=
  (τ : ℂ)⁻¹ * ∫ t in (0 : ℝ)..τ, Complex.exp (Complex.I * ω * t)

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **(D), the closed form of `Φ_τ`**: for `τ > 0`, `Φ_τ(0) = 1` and
`Φ_τ(ω) = (e^{iωτ} − 1)/(iωτ)` for `ω ≠ 0`. -/
def CharFunForm : Prop :=
  ∀ τ : ℝ, 0 < τ →
    uniformCharFun τ 0 = 1 ∧
    ∀ ω : ℝ, ω ≠ 0 →
      uniformCharFun τ ω = (Complex.exp (Complex.I * ω * τ) - 1) / (Complex.I * ω * τ)

/-- **(a), dephasing in the eigenbasis** (BKS09 Theorem 1, Eq. (4), proved in Eq. (23)): for a
Hermitian `H` and `τ > 0`, `R_{H,τ}` is linear, maps density operators to density operators, and for
eigenvectors `H u = E u`, `H v = F v` it acts as `R_{H,τ}(|u⟩⟨v|) = Φ_τ(F − E) |u⟩⟨v|`. -/
def Dephasing : Prop :=
  ∀ (H : Matrix ι ι ℂ) (τ : ℝ), H.IsHermitian → 0 < τ →
    (∀ ρ σ : Matrix ι ι ℂ, randEvol H τ (ρ + σ) = randEvol H τ ρ + randEvol H τ σ) ∧
    (∀ (c : ℂ) (ρ : Matrix ι ι ℂ), randEvol H τ (c • ρ) = c • randEvol H τ ρ) ∧
    (∀ ρ : Matrix ι ι ℂ, IsDensity ρ → IsDensity (randEvol H τ ρ)) ∧
    (∀ (u v : EuclideanSpace ℂ ι) (E F : ℝ),
      mv H u = (E : ℂ) • u → mv H v = (F : ℂ) • v →
        randEvol H τ (SVD.outer u v) = uniformCharFun τ (F - E) • SVD.outer u v)

/-- **(b), the population of an eigenvector is kept** (CXS14 p. 5, before Eq. (13)): for a
Hermitian `H`, `τ > 0` and a unit eigenvector `H ψ = E ψ`,
`⟨ψ|R_{H,τ}(ρ)|ψ⟩ = ⟨ψ|ρ|ψ⟩` for every `ρ`. -/
def Population : Prop :=
  ∀ (H : Matrix ι ι ℂ) (τ : ℝ), H.IsHermitian → 0 < τ →
    ∀ (ψ : EuclideanSpace ℂ ι) (E : ℝ), ‖ψ‖ = 1 → mv H ψ = (E : ℂ) • ψ →
      ∀ ρ : Matrix ι ι ℂ, ⟪ψ, mv (randEvol H τ ρ) ψ⟫_ℂ = ⟪ψ, mv ρ ψ⟫_ℂ

/-- **(c), the coherence is contracted on the range of `Q`** (CXS14 App. C, Eq. (C1), with the
supremum form of its `ε'`, issue SSO-12; the invariant-subspace form of issue SSO-3). Let `H` be
Hermitian, `τ > 0`, `ψ` a unit eigenvector `H ψ = E ψ`, `Q` an orthogonal projector with `QH = HQ`
and `Qψ = ψ`, and `Δ > 0` such that every eigenvalue `E'` of `H` with an eigenvector `φ = Qφ`,
`φ ⊥ ψ`, has `|E' − E| ≥ Δ`. Then for every `ε'` with `|Φ_τ(ω)| ≤ ε'` whenever `|ω| ≥ Δ`, and every
density operator `ρ = QρQ`: `R_{H,τ}(ρ) = Q R_{H,τ}(ρ) Q` and
`‖P^⊥_ψ R_{H,τ}(ρ) ψ‖ ≤ ε' ‖P^⊥_ψ ρ ψ‖`, with `P^⊥_ψ = 1 − |ψ⟩⟨ψ|`. -/
def Coherence : Prop :=
  ∀ (H : Matrix ι ι ℂ) (τ : ℝ), H.IsHermitian → 0 < τ →
    ∀ (ψ : EuclideanSpace ℂ ι) (E : ℝ), ‖ψ‖ = 1 → mv H ψ = (E : ℂ) • ψ →
    ∀ Q : Matrix ι ι ℂ, Q.IsHermitian → Q * Q = Q → Q * H = H * Q → mv Q ψ = ψ →
    ∀ Δ : ℝ, 0 < Δ →
    (∀ (E' : ℝ) (φ : EuclideanSpace ℂ ι), φ ≠ 0 → mv H φ = (E' : ℂ) • φ → mv Q φ = φ →
      ⟪ψ, φ⟫_ℂ = 0 → Δ ≤ |E' - E|) →
    ∀ ε' : ℝ, (∀ ω : ℝ, Δ ≤ |ω| → ‖uniformCharFun τ ω‖ ≤ ε') →
    ∀ ρ : Matrix ι ι ℂ, IsDensity ρ → Q * ρ * Q = ρ →
      Q * randEvol H τ ρ * Q = randEvol H τ ρ ∧
      ‖mv (1 - ketbra ψ) (mv (randEvol H τ ρ) ψ)‖ ≤ ε' * ‖mv (1 - ketbra ψ) (mv ρ ψ)‖

/-- **(d), the uniform time of SSO19** (a local derivation; neither BKS09 nor CXS14 evaluates this
distribution, issue SSO-1): for `τ > 0` and `ω ≠ 0`, `|Φ_τ(ω)| ≤ 2/(|ω|τ)`, and the mean time is
`(1/τ) ∫₀^τ t dt = τ/2`. For `τ = 2π/Δ` with `Δ > 0`: `|Φ_τ(ω)| ≤ Δ/(π|ω|)` for `ω ≠ 0`, so
`|Φ_τ(ω)| ≤ 1/π` whenever `|ω| ≥ Δ` (the coherence factor of (c) is at most `1/π`), and the mean
time is `π/Δ`. -/
def UniformTime : Prop :=
  (∀ τ : ℝ, 0 < τ →
    (∀ ω : ℝ, ω ≠ 0 → ‖uniformCharFun τ ω‖ ≤ 2 / (|ω| * τ)) ∧
    τ⁻¹ * (∫ t in (0 : ℝ)..τ, t) = τ / 2) ∧
  ∀ Δ : ℝ, 0 < Δ →
    (∀ ω : ℝ, ω ≠ 0 → ‖uniformCharFun (2 * Real.pi / Δ) ω‖ ≤ Δ / (Real.pi * |ω|)) ∧
    (∀ ω : ℝ, Δ ≤ |ω| → ‖uniformCharFun (2 * Real.pi / Δ) ω‖ ≤ 1 / Real.pi) ∧
    (2 * Real.pi / Δ)⁻¹ * (∫ t in (0 : ℝ)..(2 * Real.pi / Δ), t) = Real.pi / Δ

/-- **The statement of item `RANDDEPHASE`**: block `randdephase` (D), (a)–(d). -/
def Statement : Prop :=
  CharFunForm ∧ Dephasing ι ∧ Population ι ∧ Coherence ι ∧ UniformTime

end

end QCertBench.RANDDEPHASE
