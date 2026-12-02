import QCertBench.TRACEDIST.Model

/-!
# RMWEAK: the randomization method with weak measurements (statement)

Item `RMWEAK` (`items/RMWEAK/ITEM.md`), library block `rmweak`, the first target of the family
`RANDMETH` (library version 2026-11-22, wave 10). This file defines the objects the block's claims
talk about and states the claims; it proves nothing. `QCertBench.RMWEAK.Main` proves
`statement : Statement`.

## The source

Y.-H. Chiang, D. Xu, R. D. Somma, *Improved bounds for eigenpath traversal*, arXiv:1311.7073v1
(library source `CXS14`). Checked against the rendered PDF pages 4, 5, 8 and 9 and the TeX source
on 2026-11-22.
* §III A, p. 4: `1 − F = 1 − ∏_{j=1}^q cos²(α_j) ≤ ∑_{j=1}^q sin²(α_j)`, with `α_j` determined
  by `cos α_j = |⟨ψ(s_{j−1})|ψ(s_j)⟩|`; Eq. (10): `∑_{j=1}^q sin²(α_j) ≤ ε`.
* §III B, pp. 4–5: `ρ_j` is the state at the `j`th step; `Pr(j) = ⟨ψ(s_j)|ρ_j|ψ(s_j)⟩`, "the
  probability of `|ψ(s_j)⟩` in `ρ_j` (i.e., the fidelity)"; the coherence factor
  `c_j = ‖|ξ_j⟩‖`; (12) `ρ_{j+1} = ∫dt e^{−iH(s_{j+1})t} ρ_j e^{iH(s_{j+1})t}`;
  (13) `Pr(j+1) ≥ cos²α_{j+1} Pr(j) − 2 sin α_{j+1} c_j`;
  (14) `c_j ≤ (1/(1−ε)) (ε' sin α_j + ε'² sin α_{j−1} + … + ε'^j sin α_1)`;
  (16) `Pr(q) ≥ ∏_{j=1}^q cos²(α_j) − 2 ∑_{j=1}^q sin α_j c_{j−1}`; (17); and
  (18) `Pr(q) ≥ 1 − ε − 2εε'/((1−ε)(1−ε'))`.
* App. B, p. 8: (B1) `sin α_j = ‖|ψ(s_{j−1})⟩ − cos α_j |ψ(s_j)⟩‖ ≤ ‖|ψ(s_{j−1})⟩ − e^{iφ}|ψ(s_j)⟩‖`
  and (B2) `sin α_j ≤ ∫_{s_{j−1}}^{s_j} ds ‖|ψ̇⟩‖`, "where the phase of `|ψ⟩` must be chosen so
  that `⟨ψ̇|ψ⟩ ∈ ℝ`, and thus `⟨ψ̇|ψ⟩ = 0`".
* App. C, pp. 8–9: `c_j = ‖|ξ_j⟩‖ = ‖P_j^⊥ ρ_j |ψ(s_j)⟩‖` with `P_j^⊥ = 1 − |ψ(s_j)⟩⟨ψ(s_j)|`;
  (C1) `c_{j+1} ≤ ε'‖P_{j+1}^⊥ ρ_j |ψ(s_{j+1})⟩‖`; (C2)
  `c_{j+1} ≤ ε'[sin α_{j+1} + (1 + sin²(α_{j+1})) c_j]`; (C3) = (14).

## The block (library version 2026-11-22)

"Let `ψ_0, …, ψ_q` be unit vectors in `ℂ^d`, `α_j ∈ [0, π/2]` with `cos α_j = |⟨ψ_{j−1}|ψ_j⟩|`,
`P_j^⊥ = 1 − |ψ_j⟩⟨ψ_j|`, and `0 ≤ ε' < 1`. Let `S` be a set of density operators containing
`|ψ_0⟩⟨ψ_0|`, and `R_1, …, R_q` maps with `R_j(S) ⊆ S` that, for every `ρ ∈ S`, preserve the
population, `⟨ψ_j|R_j(ρ)|ψ_j⟩ = ⟨ψ_j|ρ|ψ_j⟩`, and contract the coherence,
`‖P_j^⊥ R_j(ρ) ψ_j‖ ≤ ε'‖P_j^⊥ ρ ψ_j‖`. Put `ρ_0 = |ψ_0⟩⟨ψ_0|`, `ρ_j = R_j(ρ_{j−1})`,
`Pr(j) = ⟨ψ_j|ρ_j|ψ_j⟩`, `c_j = ‖P_j^⊥ ρ_j ψ_j‖`, and suppose `ε := ∑_{j=1}^q sin²α_j < 1`
(Eq. (10)). Then (i) `c_j ≤ (1/(1−ε)) ∑_{k=1}^{j} ε'^k sin α_{j+1−k}` for every `j`; (ii)
`Pr(q) ≥ 1 − ε − 2εε'/((1−ε)(1−ε'))`; (iii) `½‖ρ_q − |ψ_q⟩⟨ψ_q|‖₁ ≤ (1 − Pr(q)) + c_q` (a local
derivation, issue SSO-2). Angle bound (App. B): for a `C¹` path `s ↦ ψ(s)` of unit vectors on
`[a, b]` and `cos α = |⟨ψ(a)|ψ(b)⟩|`, `sin α ≤ ∫_a^b ‖(1 − |ψ(s)⟩⟨ψ(s)|) ∂_sψ(s)‖ ds`
(phase-free form, a local derivation, issue SSO-7)."

## What is stated

* `Coherence`: (i), CXS14 (14) = (C3).
* `Fidelity`: (ii), CXS14 (18).
* `TraceDistance`: (iii), the bridge to SSO19's trace distance (issue SSO-2).
* `AngleBound`: the angle bound, CXS14 (B2) in the phase-free form (issue SSO-7).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Space.** `ℂ^d` is `EuclideanSpace ℂ ι` for any finite index type `ι` (on CIRCUIT's registers,
  `ι = Qubits n`); operators are complex matrices `Matrix ι ι ℂ`; a matrix acts on a vector by
  Mathlib's `Matrix.toEuclideanCLM` (`app`; on registers this is CIRCUIT's `act`). `|ψ⟩⟨ψ|` is
  DENSITY's `ketbra`, density operators are DENSITY's `IsDensity`, and `½‖·‖₁` is TRACEDIST's
  `traceDist`.
* **Abstract weak measurements** (the block's design). The maps `R_j` are arbitrary functions on
  matrices; only the three properties on `S` are assumed (no linearity, no Hamiltonian). Block
  `randdephase` supplies them for SSO19's random-time evolutions.
* **The coherence factor `ε'`** is a constant bound that holds for every `ρ ∈ S` (the
  contraction hypothesis), as CXS14 App. C uses it, not CXS14 Eq. (15)'s value at one energy
  difference (issue SSO-12).
* **`ε`** is an upper bound on `∑_{j=1}^q sin² α_j` with `ε < 1`: CXS14 Eq. (10)'s form ("if
  Eq. (10) is satisfied"). The block names the sum itself `ε`; taking `ε` to be the sum gives the
  block's form. CXS14 uses `ε < 1` without stating it (issue SSO-12); it is a hypothesis here.
* **Angles.** `α_j` is given with `0 ≤ α_j ≤ π/2` and `cos α_j = |⟨ψ_{j−1}|ψ_j⟩|`, as in the block
  (so `α_j = arccos |⟨ψ_{j−1}|ψ_j⟩|`); CXS14's "without loss of generality, `sin α_j ≥ 0`".
* **Population and coherence.** `Pr(j)` is the real part of `⟨ψ_j, ρ_j ψ_j⟩` (`pop`; the value is
  real for the density operators `ρ_j`); `c_j = ‖P_j^⊥ ρ_j ψ_j‖` (`coh`), CXS14 App. C's form.
  The population hypothesis is the block's equality of complex numbers.
* **Indices.** Vectors, angles and maps are sequences indexed by `ℕ`; only `ψ_0, …, ψ_q`,
  `α_1, …, α_q` and `R_1, …, R_q` enter the hypotheses and the claims. `state R ψ₀ j` is `ρ_j`.
* **The `C¹` path** of the angle bound: `ψ` is continuous on `[a, b]`, has the derivative `ψ' s` at
  every `s ∈ (a, b)`, and `ψ'` is continuous on `[a, b]`; `‖ψ(s)‖ = 1` on `[a, b]`; `a ≤ b`. The
  integral is the interval integral `∫ s in a..b`.
* **Not stated** (not used by SSO19): CXS14 Eqs. (9), (11), (19), the cost discussion of §III C,
  and App. B's last display (issue SSO-13).
-/

namespace QCertBench.RMWEAK

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST
open scoped InnerProductSpace

noncomputable section

section Defs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `M` acting on the vector `v`: `M v`, by Mathlib's `Matrix.toEuclideanCLM` (on
CIRCUIT's registers, CIRCUIT's `act`). -/
def app (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) M v

/-- `P^⊥_ψ = 1 − |ψ⟩⟨ψ|` (CXS14 App. C, p. 8), with DENSITY's `ketbra`. -/
def perp (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  1 - ketbra ψ

/-- The population `Pr = ⟨ψ|ρ|ψ⟩` of `ψ` in `ρ` (CXS14 §III B, p. 5): the real part of
`⟨ψ, ρψ⟩`, which is real when `ρ` is Hermitian. -/
def pop (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) : ℝ :=
  (⟪ψ, app ρ ψ⟫_ℂ).re

/-- The coherence factor `c = ‖P^⊥_ψ ρ ψ‖` (CXS14 App. C, p. 8). -/
def coh (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) : ℝ :=
  ‖app (perp ψ) (app ρ ψ)‖

/-- The states of the method (CXS14 §III B): `ρ_0 = |ψ_0⟩⟨ψ_0|` and `ρ_j = R_j(ρ_{j−1})`. -/
def state (R : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ) (ψ₀ : EuclideanSpace ℂ ι) : ℕ → Matrix ι ι ℂ
  | 0 => ketbra ψ₀
  | j + 1 => R (j + 1) (state R ψ₀ j)

/-- **The hypotheses of block `rmweak`** (CXS14 §III A–B, App. C): unit vectors `ψ_0, …, ψ_q`;
angles `α_j ∈ [0, π/2]` with `cos α_j = |⟨ψ_{j−1}|ψ_j⟩|`; `0 ≤ ε' < 1`; Eq. (10),
`∑_{j=1}^q sin² α_j ≤ ε`, with `ε < 1`; a set `S` of density operators containing
`|ψ_0⟩⟨ψ_0|`; and maps `R_1, …, R_q` that map `S` into `S` and, on `S`, keep the population of
`ψ_j` and contract its coherence by `ε'` (the weak measurement of CXS14 §III B). -/
structure Setting (q : ℕ) (ψ : ℕ → EuclideanSpace ℂ ι) (α : ℕ → ℝ) (ε ε' : ℝ)
    (S : Set (Matrix ι ι ℂ)) (R : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ) : Prop where
  /-- `ψ_0, …, ψ_q` are unit vectors. -/
  unit : ∀ j ≤ q, ‖ψ j‖ = 1
  /-- `0 ≤ α_j ≤ π/2` and `cos α_j = |⟨ψ_{j−1}|ψ_j⟩|` for `1 ≤ j ≤ q`. -/
  angle : ∀ j, 1 ≤ j → j ≤ q →
    0 ≤ α j ∧ α j ≤ Real.pi / 2 ∧ Real.cos (α j) = ‖⟪ψ (j - 1), ψ j⟫_ℂ‖
  /-- `0 ≤ ε' < 1`. -/
  factor : 0 ≤ ε' ∧ ε' < 1
  /-- CXS14 Eq. (10), `∑_{j=1}^q sin² α_j ≤ ε`, and `ε < 1`. -/
  small : ∑ j ∈ Finset.Icc 1 q, Real.sin (α j) ^ 2 ≤ ε ∧ ε < 1
  /-- `S` is a set of density operators. -/
  density : ∀ ρ ∈ S, IsDensity ρ
  /-- `|ψ_0⟩⟨ψ_0| ∈ S`. -/
  start : ketbra (ψ 0) ∈ S
  /-- `R_j(S) ⊆ S` for `1 ≤ j ≤ q`. -/
  maps : ∀ j, 1 ≤ j → j ≤ q → ∀ ρ ∈ S, R j ρ ∈ S
  /-- `⟨ψ_j|R_j(ρ)|ψ_j⟩ = ⟨ψ_j|ρ|ψ_j⟩` for `ρ ∈ S` and `1 ≤ j ≤ q`. -/
  population : ∀ j, 1 ≤ j → j ≤ q → ∀ ρ ∈ S,
    ⟪ψ j, app (R j ρ) (ψ j)⟫_ℂ = ⟪ψ j, app ρ (ψ j)⟫_ℂ
  /-- `‖P_j^⊥ R_j(ρ) ψ_j‖ ≤ ε'‖P_j^⊥ ρ ψ_j‖` for `ρ ∈ S` and `1 ≤ j ≤ q`. -/
  contraction : ∀ j, 1 ≤ j → j ≤ q → ∀ ρ ∈ S, coh (ψ j) (R j ρ) ≤ ε' * coh (ψ j) ρ

end Defs

/-- **(i) The coherence bound** (CXS14 Eqs. (14) and (C3), through (C1)–(C2)): for every
`j ≤ q`, `c_j ≤ (1/(1−ε)) ∑_{k=1}^{j} ε'^k sin α_{j+1−k}`. -/
def Coherence : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) (ψ : ℕ → EuclideanSpace ℂ ι) (α : ℕ → ℝ)
    (ε ε' : ℝ) (S : Set (Matrix ι ι ℂ)) (R : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ),
    Setting q ψ α ε ε' S R → ∀ j ≤ q,
      coh (ψ j) (state R (ψ 0) j) ≤
        1 / (1 - ε) * ∑ k ∈ Finset.Icc 1 j, ε' ^ k * Real.sin (α (j + 1 - k))

/-- **(ii) The fidelity bound** (CXS14 Eq. (18), through Eqs. (13), (16), (17), Cauchy–Schwarz and
the union bound): `Pr(q) ≥ 1 − ε − 2εε'/((1−ε)(1−ε'))`. -/
def Fidelity : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) (ψ : ℕ → EuclideanSpace ℂ ι) (α : ℕ → ℝ)
    (ε ε' : ℝ) (S : Set (Matrix ι ι ℂ)) (R : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ),
    Setting q ψ α ε ε' S R →
      1 - ε - 2 * ε * ε' / ((1 - ε) * (1 - ε')) ≤ pop (ψ q) (state R (ψ 0) q)

/-- **(iii) The trace distance of the final state** (the block; a local derivation, issue SSO-2):
`½‖ρ_q − |ψ_q⟩⟨ψ_q|‖₁ ≤ (1 − Pr(q)) + c_q`. -/
def TraceDistance : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) (ψ : ℕ → EuclideanSpace ℂ ι) (α : ℕ → ℝ)
    (ε ε' : ℝ) (S : Set (Matrix ι ι ℂ)) (R : ℕ → Matrix ι ι ℂ → Matrix ι ι ℂ),
    Setting q ψ α ε ε' S R →
      traceDist (state R (ψ 0) q) (ketbra (ψ q)) ≤
        (1 - pop (ψ q) (state R (ψ 0) q)) + coh (ψ q) (state R (ψ 0) q)

/-- **The angle bound** (CXS14 App. B, Eqs. (B1)–(B2), in the phase-free form of the block, issue
SSO-7): for a `C¹` path `ψ` of unit vectors on `[a, b]` with derivative `ψ'`, and
`α ∈ [0, π/2]` with `cos α = |⟨ψ(a)|ψ(b)⟩|`,
`sin α ≤ ∫_a^b ‖(1 − |ψ(s)⟩⟨ψ(s)|) ψ'(s)‖ ds`. -/
def AngleBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ψ ψ' : ℝ → EuclideanSpace ℂ ι) (a b α : ℝ), a ≤ b →
    (∀ s ∈ Set.Icc a b, ‖ψ s‖ = 1) → ContinuousOn ψ (Set.Icc a b) →
    (∀ s ∈ Set.Ioo a b, HasDerivAt ψ (ψ' s) s) → ContinuousOn ψ' (Set.Icc a b) →
    0 ≤ α → α ≤ Real.pi / 2 → Real.cos α = ‖⟪ψ a, ψ b⟫_ℂ‖ →
      Real.sin α ≤ ∫ s in a..b, ‖app (perp (ψ s)) (ψ' s)‖

/-- The statement of item `RMWEAK`: block `rmweak`'s claims (i)–(iii) and its angle bound. -/
def Statement : Prop :=
  Coherence ∧ Fidelity ∧ TraceDistance ∧ AngleBound

end

end QCertBench.RMWEAK
