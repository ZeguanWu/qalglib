import Mathlib

/-!
# CENTRALPATH: definitions (the dual logarithmic barrier method for LO)

Item `CENTRALPATH` (`items/CENTRALPATH/ITEM.md`), library block `centralpath`. Frozen together with
`QCertBench.CENTRALPATH.Statement`. Only Mathlib is used; nothing from other items.

**Setting** (ITEM.md, R2). Linear optimization in standard form, as in QDLBM24 (Wu, Sampourmahani,
Mohammadisiahroudi, Terlaky, arXiv:2412.15977v1) §2.2, Definition 1, and RTV (Roos, Terlaky, Vial,
*Interior Point Methods for Linear Optimization*, revised edition, Springer 2006; revised edition
of *Theory and Algorithms for Linear Optimization*, Wiley 1997) Part II, Ch. 5–6:

* `A : Matrix (Fin m) (Fin n) ℝ` with `rank A = m` (a hypothesis of each claim), `b : Fin m → ℝ`,
  `c : Fin n → ℝ`;
* primal `(P)`: `min cᵀx` s.t. `Ax = b`, `x ≥ 0`; dual `(D)`: `max bᵀy` s.t. `Aᵀy + s = c`, `s ≥ 0`.

Vectors are functions `Fin n → ℝ`. Products, quotients and inverses of vectors are entrywise
(QDLBM24 §2.1: "`v₁v₂` for their entry-wise product"; RTV writes `s⁻¹`, `sx`, `xs`); `e` is the
all-one vector. `0 ≤ v` on `Fin n → ℝ` is Mathlib's entrywise order. Mathlib's `0 < v` on a function
type is *not* entrywise, so strict positivity is the explicit `EntrywisePos`.

**The Newton step** (R4). QDLBM24 §2.3 defines it by Newton's method on the system
`−b + μAS⁻¹e = 0`, `c − Aᵀy − s = 0`, which reduces to the normal equation system (NES)
`AS⁻²Aᵀ Δy = (1/μ) r_p` with `r_p = b − μAS⁻¹e`, and its Eq. (1): `Δy = (1/μ)(AS⁻²Aᵀ)⁻¹ r_p`,
`Δs = −AᵀΔy`. `newtonDy` and `newtonDs` are these formulas, with Mathlib's matrix inverse; under
`rank A = m` and `s > 0` the matrix `AS⁻²Aᵀ` is invertible. RTV §6.3 defines the Newton step instead
as the minimizer of the second-order model `t(Δs)` (`quadModel`) of the dual barrier over the
dual-feasible directions. `Statement.NewtonStep` states that the two agree.

**The proximity** (R5). `proximity` is `δ(s, μ) := ‖s⁻¹Δs‖` (RTV (6.7); QDLBM24 `‖s⁻¹Δs‖₂`), for
`s > 0`. `proximityInf` is RTV's second form (6.8), `(1/μ) min {‖μe − sx‖ : Ax = b}`, written as an
infimum so that it is defined at every `s`. RTV's proofs of Theorem II.21 and Lemma II.26 use (6.8)
at the new point `s⁺ = s + Δs`, which can lie on the boundary of the dual feasible set when
`δ(s, μ) = 1`.

**`x(s, μ)`.** `xOf` is RTV (6.5), `x(s, μ) = μs⁻¹(e − s⁻¹Δs)`; `Statement.NewtonStep` states that it
is the unique minimizer of `‖μe − sx‖` over `Ax = b`, which is RTV's definition (6.3) and QDLBM24's.

**The algorithm** (R9). RTV §6.7, *Dual Logarithmic Barrier Algorithm with full Newton steps*, and
QDLBM24 Algorithm 1: from `(s⁰, μ⁰)`, each iteration sets `s := s + Δs(s, μ)` and then
`μ := (1 − θ)μ`, while `nμ ≥ (1 − θ)ε`. `dlbIter A b θ s⁰ μ⁰ k` is the pair `(s, μ)` after `k`
iterations; the loop test is stated in `Statement.FullNewtonAlgorithm`. The `y`-iterate is not
tracked: dual feasibility is stated with an existential `y`.
-/

namespace QCertBench.CENTRALPATH

open Matrix

noncomputable section

variable {m n : ℕ}

/-- The Euclidean norm `‖v‖ = √(∑ⱼ vⱼ²)` (RTV `‖·‖`, QDLBM24 `‖·‖₂`). -/
def norm2 (v : Fin n → ℝ) : ℝ := Real.sqrt (∑ j, v j ^ 2)

/-- Entrywise strict positivity, `v > 0` in RTV and QDLBM24. -/
def EntrywisePos (v : Fin n → ℝ) : Prop := ∀ j, 0 < v j

/-- Primal feasibility, `x ∈ P` (QDLBM24 Def. 1): `Ax = b`, `x ≥ 0`. -/
def PrimalFeasible (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  A *ᵥ x = b ∧ 0 ≤ x

/-- Dual feasibility of a slack vector: there is `y` with `(y, s) ∈ D`, i.e. `Aᵀy + s = c`,
`s ≥ 0`. -/
def DualFeasible (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (s : Fin n → ℝ) : Prop :=
  (∃ y : Fin m → ℝ, Aᵀ *ᵥ y + s = c) ∧ 0 ≤ s

/-- Strict dual feasibility, `(y, s) ∈ D°` for some `y`: `Aᵀy + s = c`, `s > 0`. -/
def StrictDualFeasible (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (s : Fin n → ℝ) : Prop :=
  (∃ y : Fin m → ℝ, Aᵀ *ᵥ y + s = c) ∧ EntrywisePos s

/-- The interior point condition: QDLBM24 Assumption 1, RTV Theorem II.4 (i) ("both `P` and `D`
contain a positive vector"). -/
def IPC (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) : Prop :=
  ∃ (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ),
    A *ᵥ x = b ∧ EntrywisePos x ∧ Aᵀ *ᵥ y + s = c ∧ EntrywisePos s

/-- The KKT system with respect to `μ`, RTV (5.3) (QDLBM24 §2.2): `Ax = b`, `x > 0`, `Aᵀy + s = c`,
`s > 0`, `xs = μe`. Its solution is the `μ`-center. -/
def KKT (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (μ : ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ) : Prop :=
  A *ᵥ x = b ∧ EntrywisePos x ∧ Aᵀ *ᵥ y + s = c ∧ EntrywisePos s ∧ x * s = fun _ => μ

/-- The primal logarithmic barrier function, RTV (5.2): `g̃_μ(x) = cᵀx − μ ∑ⱼ log xⱼ`. -/
def primalBarrier (c : Fin n → ℝ) (μ : ℝ) (x : Fin n → ℝ) : ℝ :=
  c ⬝ᵥ x - μ * ∑ j, Real.log (x j)

/-- The dual logarithmic barrier function, RTV §5.9 and §6.3: `k_μ(y, s) = −bᵀy − μ ∑ⱼ log sⱼ`. With
`s = c − Aᵀy` it is QDLBM24's `L(y) = −bᵀy − μ ∑ᵢ log (c − Aᵀy)ᵢ` (§2.3). -/
def dualBarrier (b : Fin m → ℝ) (μ : ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ) : ℝ :=
  -(b ⬝ᵥ y) - μ * ∑ j, Real.log (s j)

/-- The matrix `AS⁻²Aᵀ` of the normal equation system (QDLBM24 (NES)), `S = diag(s)`. -/
def nesMatrix (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A * diagonal (fun j => (s j ^ 2)⁻¹) * Aᵀ

/-- `r_p = b − μAS⁻¹e` (QDLBM24 §2.3). -/
def rp (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ) : Fin m → ℝ :=
  b - μ • (A *ᵥ fun j => (s j)⁻¹)

/-- The Newton step in `y`, QDLBM24 (1): `Δy = (1/μ)(AS⁻²Aᵀ)⁻¹ r_p`. -/
def newtonDy (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ) :
    Fin m → ℝ :=
  (1 / μ) • ((nesMatrix A s)⁻¹ *ᵥ rp A b μ s)

/-- The Newton step in `s`, QDLBM24 (1): `Δs = −AᵀΔy` (RTV's `p(s, μ)` in §6.7). -/
def newtonDs (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ) :
    Fin n → ℝ :=
  -(Aᵀ *ᵥ newtonDy A b μ s)

/-- The scaled Newton step `s⁻¹Δs` (RTV §6.5). -/
def scaledStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ) :
    Fin n → ℝ :=
  fun j => newtonDs A b μ s j / s j

/-- The proximity `δ(s, μ) := ‖s⁻¹Δs‖`, RTV (6.7), QDLBM24 §2.3. Meaningful for `s > 0`. -/
def proximity (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ) : ℝ :=
  norm2 (scaledStep A b μ s)

/-- RTV's second form (6.8) of the proximity, `(1/μ) min {‖μe − sx‖ : Ax = b}`, as an infimum. -/
def proximityInf (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ) : ℝ :=
  (1 / μ) * sInf ((fun x : Fin n → ℝ => norm2 (fun j => μ - s j * x j)) '' {x | A *ᵥ x = b})

/-- `x(s, μ)` by RTV (6.5): `x(s, μ) = μs⁻¹(e − s⁻¹Δs)`. -/
def xOf (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ) : Fin n → ℝ :=
  fun j => μ / s j * (1 - scaledStep A b μ s j)

/-- RTV §6.3's second-order model of the dual barrier `h_μ` at `s`, without its constant term
`h_μ(s)`: `t(Δs) − h_μ(s) = (x̄ − μs⁻¹)ᵀΔs + ½ Δsᵀ(μS⁻²)Δs`, where `x̄` is any vector with
`Ax̄ = b` (RTV: `∇h_μ(s) = x̄ − μs⁻¹`, `∇²h_μ(s) = μS⁻²`). -/
def quadModel (μ : ℝ) (s xbar ds : Fin n → ℝ) : ℝ :=
  ∑ j, (xbar j - μ / s j) * ds j + (1 / 2) * μ * ∑ j, (ds j / s j) ^ 2

/-- One iteration of the full-Newton-step algorithm (RTV §6.7, QDLBM24 Algorithm 1):
`(s, μ) ↦ (s + Δs(s, μ), (1 − θ)μ)`. -/
def dlbStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (θ : ℝ)
    (p : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  (p.1 + newtonDs A b p.2 p.1, (1 - θ) * p.2)

/-- The pair `(s, μ)` after `k` iterations from `(s⁰, μ⁰)`. -/
def dlbIter (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (θ : ℝ) (s0 : Fin n → ℝ) (μ0 : ℝ)
    (k : ℕ) : (Fin n → ℝ) × ℝ :=
  (dlbStep A b θ)^[k] (s0, μ0)

end

end QCertBench.CENTRALPATH
