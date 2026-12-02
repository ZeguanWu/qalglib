import QCertBench.CENTRALPATH.Defs

/-!
# DLBMINEXACT: the inexact-feasible dual logarithmic barrier method (model)

Item `DLBMINEXACT` (`items/DLBMINEXACT/ITEM.md`), library block `dlbminexact` (family QDLBM). This file
only defines; `QCertBench.DLBMINEXACT.Statement` states the claims. Both files are frozen.

## Source

Z. Wu et al., arXiv:2412.15977**v1** (library source `QDLBM24`), §3.1 (pp. 8–11): the inexact step,
Theorem 3.1, Lemma 3.2, Theorem 3.3, and Algorithm 1 (p. 6). The setting, the Newton step `Δs`, the
proximity `δ(s, μ)`, `x(s, μ)` and the exact algorithm are item CENTRALPATH's (RTV Part II, revised
edition).

## Model (each point is a reading choice in `ITEM.md`)

* **The inexact step.** `Δỹ = Δy + E^C_{Δy}` with any error `E^C_{Δy} = ey : Fin m → ℝ`; `Δs̃` is computed
  from `Δỹ` by (1), so `E^C_{Δs} = −AᵀE^C_{Δy}` (`errS`), and `s⁺ = s + Δs + E^C_{Δs}` (`inexStep`). Dual
  equality is kept: `Aᵀ(y + Δy + ey) + s⁺ = c`.
* `‖s⁻¹E^C_{Δs}‖₂` is `relErr`; `h = (s⁻¹Δs)² + (s⁻¹Δs − e)s⁻¹E^C_{Δs}` (proof of Lemma 3.2) is `hVec`.
* **The algorithm** is Algorithm 1 with the inexact step: each iteration sets `s := s + Δs + E_k` with
  `E_k = −Aᵀ ey k`, then `μ := (1 − θ)μ`, while `nμ ≥ (1 − θ)ε` (`inexIter`; the loop test is stated in
  `Statement.Thm33`). The errors `ey k` are any sequence; the theorem assumes the bound on the steps the
  loop takes.
-/

namespace QCertBench.DLBMINEXACT

open Matrix QCertBench.CENTRALPATH

noncomputable section

variable {m n : ℕ}

/-- `E^C_{Δs} = −AᵀE^C_{Δy}`: the error of `Δs̃` computed from `Δỹ = Δy + E^C_{Δy}` by (1). -/
def errS (A : Matrix (Fin m) (Fin n) ℝ) (ey : Fin m → ℝ) : Fin n → ℝ :=
  -(Aᵀ *ᵥ ey)

/-- The inexact full Newton step `s⁺ = s + Δs + E^C_{Δs}`. -/
def inexStep (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ)
    (ey : Fin m → ℝ) : Fin n → ℝ :=
  s + newtonDs A b μ s + errS A ey

/-- `‖s⁻¹E^C_{Δs}‖₂`. -/
def relErr (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ) (ey : Fin m → ℝ) : ℝ :=
  norm2 (fun j => errS A ey j / s j)

/-- `h = (s⁻¹Δs)² + (s⁻¹Δs − e)s⁻¹E^C_{Δs}` (proof of Lemma 3.2). -/
def hVec (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (μ : ℝ) (s : Fin n → ℝ)
    (ey : Fin m → ℝ) : Fin n → ℝ :=
  fun j => scaledStep A b μ s j ^ 2 + (scaledStep A b μ s j - 1) * (errS A ey j / s j)

/-- The pair `(s, μ)` after `k` iterations of the inexact algorithm from `(s⁰, μ⁰)`, with the error
`ey k` in iteration `k`. -/
def inexIter (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (θ : ℝ) (s0 : Fin n → ℝ) (μ0 : ℝ)
    (ey : ℕ → Fin m → ℝ) : ℕ → (Fin n → ℝ) × ℝ
  | 0 => (s0, μ0)
  | k + 1 => (inexStep A b (inexIter A b θ s0 μ0 ey k).2 (inexIter A b θ s0 μ0 ey k).1 (ey k),
      (1 - θ) * (inexIter A b θ s0 μ0 ey k).2)

end

end QCertBench.DLBMINEXACT
