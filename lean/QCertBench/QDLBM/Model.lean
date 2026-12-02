import QCertBench.DLBMINEXACT.Model

/-!
# QDLBM: the quantum dual logarithmic barrier method, its classical outer loop (model)

Item `QDLBM` (`items/QDLBM/ITEM.md`), library block `qdlbm` (family QDLBM). This file only defines;
`QCertBench.QDLBM.Statement` states the claims. Both files are frozen.

## Source

Z. Wu et al., arXiv:2412.15977**v1** (library source `QDLBM24`), §3.2 (pp. 12–15): Eq. (3),
Proposition 3.4, Lemma 3.5, Algorithm 2 and Theorem 3.8. The setting, `Δy`, `Δs`, `r_p`, `AS⁻²Aᵀ`,
`δ(s, μ)` and `x(s, μ)` are item CENTRALPATH's; the inexact step `s⁺ = s + Δs + E^C_{Δs}` with
`E^C_{Δs} = −AᵀE^C_{Δy}` is item DLBMINEXACT's (`errS`, `inexStep`, `relErr`).

## Model (each point is a reading choice in `ITEM.md`)

* `sAt A s v = S⁻¹Aᵀv`, `S = diag(s)`.
* **The rescaling factor** `λ*` of Eq. (3) is `lamStar`, in its last printed form
  `r_pᵀΔȳ/(μ‖S⁻¹AᵀΔȳ‖₂²)`, the one Algorithm 2 can compute without the exact `Δy`.
* **The angle** `∠(u, v) ∈ [0, π]` is Mathlib's `InnerProductGeometry.angle` in
  `EuclideanSpace ℝ (Fin n)`; it is `π/2` when one of the vectors is zero.
* **The condition number** `κ(M) = σ₁(M)/σ₀(M)` (§2.1: the largest singular value over the least
  nonzero one) of a symmetric matrix is `condNum`, its largest eigenvalue over its least. For a
  symmetric positive definite matrix, such as `AS⁻²Aᵀ` when `rank A = m` and `s > 0`, the singular
  values are the eigenvalues and all of them are positive.
* **The quantum solver is not modeled** (Theorem 3.7 is excluded). `Solver m` is any function: in
  iteration `k` its output `Δȳ^k = solve k M^k v^k` may depend on `k` and on the system. The claims
  constrain it only by Proposition 3.4's accuracy `‖Δȳ − Δy/‖Δy‖₂‖₂ ≤ (0.005/1.995)/√κ(AS⁻²Aᵀ)`
  (`unitDy`, `qAcc`), assumed in each iteration the loop takes.
* **Algorithm 2** (`alg2Step`, `alg2Run`): from `(y, s, μ)`, build `M = AS⁻²Aᵀ` and `v = (1/μ)r_p`,
  take `Δȳ = solve k M v` and `λ* = lamStar`, set `(y, s) := (y, s) + λ*(Δȳ, −AᵀΔȳ)` and
  `μ := (1 − θ)μ`. The loop test `nμ > ζ` is stated in `Statement.Thm38Loop`. The printed line
  `Δs̄^k = −AᵀΔy^k` is read as `Δs̄^k = −AᵀΔȳ^k`: the exact `Δy^k` is never computed.
-/

namespace QCertBench.QDLBM

open Matrix QCertBench.CENTRALPATH QCertBench.DLBMINEXACT

noncomputable section

variable {m n d : ℕ}

/-- `S⁻¹Aᵀv`, with `S = diag(s)`. -/
def sAt (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ) (v : Fin m → ℝ) : Fin n → ℝ :=
  fun j => (Aᵀ *ᵥ v) j / s j

/-- The rescaling factor `λ*` of Eq. (3), in its last form `r_pᵀΔȳ/(μ‖S⁻¹AᵀΔȳ‖₂²)`. -/
def lamStar (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ)
    (dyb : Fin m → ℝ) : ℝ :=
  (rp A b μ s ⬝ᵥ dyb) / (μ * norm2 (sAt A s dyb) ^ 2)

/-- The angle `∠(u, v) ∈ [0, π]` between two vectors of `ℝⁿ` (Mathlib's
`InnerProductGeometry.angle`). -/
def angleV (u v : Fin n → ℝ) : ℝ :=
  InnerProductGeometry.angle (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 v)

/-- The condition number `κ(M) = σ₁(M)/σ₀(M)` (§2.1) of a symmetric matrix, by its eigenvalues: the
largest over the least. -/
def condNum {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) : ℝ :=
  (⨆ i, hM.eigenvalues i) / (⨅ i, hM.eigenvalues i)

/-- `AS⁻²Aᵀ` is symmetric. -/
theorem nesMatrix_isHermitian (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ) :
    (nesMatrix A s).IsHermitian := by
  unfold nesMatrix
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
    transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- `κ(AS⁻²Aᵀ)`. -/
def nesKappa (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ) : ℝ :=
  condNum (nesMatrix_isHermitian A s)

/-- `Δy/‖Δy‖₂`, the unit vector that the quantum subroutine estimates. -/
def unitDy (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ) :
    Fin m → ℝ :=
  (1 / norm2 (newtonDy A b μ s)) • newtonDy A b μ s

/-- Proposition 3.4's accuracy `(0.005/1.995)·(1/√κ(AS⁻²Aᵀ))`. -/
def qAcc (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ) : ℝ :=
  5 / 1995 * (1 / Real.sqrt (nesKappa A s))

/-- The solver's outputs: `solve k M v` is `Δȳ^k`, the output for the system `(M, v)` in
iteration `k`. Any function; the claims assume only its accuracy. -/
abbrev Solver (m : ℕ) : Type := ℕ → Matrix (Fin m) (Fin m) ℝ → (Fin m → ℝ) → (Fin m → ℝ)

/-- The state `(y, s, μ)` of Algorithm 2. -/
structure Alg2State (m n : ℕ) where
  /-- the dual variable `y` -/
  y : Fin m → ℝ
  /-- the slack `s` -/
  s : Fin n → ℝ
  /-- the barrier parameter `μ` -/
  μ : ℝ

/-- `Δȳ^k` at the state `p` in iteration `k`: the solver's output for `M^k = AS⁻²Aᵀ` and
`v^k = (1/μ^k)r_p^k`. -/
def dybOf (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (solve : Solver m) (k : ℕ)
    (p : Alg2State m n) : Fin m → ℝ :=
  solve k (nesMatrix A p.s) ((1 / p.μ) • rp A b p.μ p.s)

/-- One iteration of Algorithm 2: `(y, s) := (y, s) + λ*(Δȳ, −AᵀΔȳ)`, `μ := (1 − θ)μ`. -/
def alg2Step (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (θ : ℝ) (solve : Solver m) (k : ℕ)
    (p : Alg2State m n) : Alg2State m n where
  y := p.y + lamStar A b p.μ p.s (dybOf A b solve k p) • dybOf A b solve k p
  s := p.s + lamStar A b p.μ p.s (dybOf A b solve k p) • (-(Aᵀ *ᵥ dybOf A b solve k p))
  μ := (1 - θ) * p.μ

/-- The state after `k` iterations of Algorithm 2 from `(y⁰, s⁰, μ⁰)`. -/
def alg2Run (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (θ : ℝ) (solve : Solver m)
    (y0 : Fin m → ℝ) (s0 : Fin n → ℝ) (μ0 : ℝ) : ℕ → Alg2State m n
  | 0 => ⟨y0, s0, μ0⟩
  | k + 1 => alg2Step A b θ solve k (alg2Run A b θ solve y0 s0 μ0 k)

end

end QCertBench.QDLBM
