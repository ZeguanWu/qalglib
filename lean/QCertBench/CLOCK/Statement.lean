import QCertBench.CLOCK.Model

/-!
# CLOCK: the statement (HHL App. A3)

Frozen statement of item `CLOCK` (`items/CLOCK/ITEM.md`), library block `clock`. The definitions
are in `QCertBench.CLOCK.Model`, also frozen.

**Source.** HHL (arXiv:0811.3171v3), (A1) and App. A3, (A23)–(A32) (pp. 5, 10–11).

**Claims.**
* `Normalized`: `|Ψ₀⟩` is a unit vector for `T ≥ 2`.
* `Amplitude`: **(A23)**, `α_{k|λ} = (√2/T) ∑_τ e^{iτ(λt₀ − 2πk)/T} sin(π(τ + ½)/T)`.
* `ClosedForm`: **(A24)–(A31) as the derivation gives them**: when `sin((δ ± π)/2T) ≠ 0`,
  `α = −e^{i(δ/2)(1 − 1/T)} (cos(δ/2)/(√2 T)) · 2cos(δ/2T) sin(π/2T) / (sin((δ+π)/2T) sin((δ−π)/2T))`.
  The printed (A29)–(A31) are `−2` times the derivation's: from (A28), `1 + e^{iδ} = 2e^{iδ/2}cos(δ/2)`
  and `i · (−2i) = 2` give the prefactor `+e^{i(δ/2)(1−1/T)} cos(δ/2)/(√2 T)` of (A29), printed
  `−e^{i(δ/2)(1−1/T)} √2 cos(δ/2)/T`; (A31) prints `+ … √2 cos(δ/2)/T` (CLOCK-1; DHM (78) repeats it;
  refuted in `Sanity.lean`).
* `Tail`: **(A32)** under HHL's assumption `2π ≤ δ ≤ T/10`:
  `|α| ≤ 4π√2/((δ² − π²)(1 − (δ² + π²)/(3T²))) ≤ 8π/δ²`, hence `|α|² ≤ 64π²/δ⁴`.

**Not claimed** (see `ITEM.md`): "`|α|² ≤ 64π²/δ²` whenever `|k − λt₀/2π| ≥ 1`" (false as printed,
HI9; refuted in `Sanity.lean`); the range `δ ≤ −2π` (asserted only through that sentence); the
preparation of `|Ψ₀⟩` by Grover–Rudolph (cited); the optimality of the coefficients (cited); the
comparison with the uniform register.
-/

namespace QCertBench.CLOCK

open Matrix

noncomputable section

/-- **(A1) is a state**: `‖|Ψ₀⟩‖ = 1` for `T ≥ 2` (for `T = 1` the norm is `√2`). -/
def Normalized : Prop :=
  ∀ T : ℕ, 2 ≤ T → ‖clockState T‖ = 1

/-- **(A23).** -/
def Amplitude : Prop :=
  ∀ (T : ℕ) (θ : ℝ) (k : Fin T),
    amp T θ k = ((Real.sqrt 2 / T : ℝ) : ℂ) *
      ∑ τ : Fin T, Complex.exp (Complex.I * (((τ : ℝ) * delta θ k / T : ℝ) : ℂ)) *
        ((Real.sin (Real.pi * ((τ : ℝ) + 1 / 2) / T) : ℝ) : ℂ)

/-- **(A24)–(A31)**, the closed form the derivation gives, away from the poles of (A26). -/
def ClosedForm : Prop :=
  ∀ (T : ℕ) (θ : ℝ) (k : Fin T),
    Real.sin ((delta θ k + Real.pi) / (2 * T)) ≠ 0 →
    Real.sin ((delta θ k - Real.pi) / (2 * T)) ≠ 0 →
    amp T θ k =
      -(Complex.exp (Complex.I * ((delta θ k / 2 * (1 - 1 / (T : ℝ)) : ℝ) : ℂ)) *
        ((Real.cos (delta θ k / 2) / (Real.sqrt 2 * T) *
          (2 * Real.cos (delta θ k / (2 * T)) * Real.sin (Real.pi / (2 * T))) /
          (Real.sin ((delta θ k + Real.pi) / (2 * T)) *
            Real.sin ((delta θ k - Real.pi) / (2 * T))) : ℝ) : ℂ))

/-- **(A32)**, under HHL's assumption `2π ≤ δ ≤ T/10` ("Following [5, 7], we make the assumption
that `2π ≤ δ ≤ T/10`"): `|α| ≤ 4π√2/((δ² − π²)(1 − (δ² + π²)/(3T²))) ≤ 8π/δ²`, and its square
`|α|² ≤ 64π²/δ⁴`. -/
def Tail : Prop :=
  ∀ (T : ℕ) (θ : ℝ) (k : Fin T),
    2 * Real.pi ≤ delta θ k → delta θ k ≤ T / 10 →
      ‖amp T θ k‖ ≤ 4 * Real.pi * Real.sqrt 2 /
          ((delta θ k ^ 2 - Real.pi ^ 2) * (1 - (delta θ k ^ 2 + Real.pi ^ 2) / (3 * T ^ 2))) ∧
        4 * Real.pi * Real.sqrt 2 /
            ((delta θ k ^ 2 - Real.pi ^ 2) * (1 - (delta θ k ^ 2 + Real.pi ^ 2) / (3 * T ^ 2))) ≤
          8 * Real.pi / delta θ k ^ 2 ∧
        ‖amp T θ k‖ ^ 2 ≤ 64 * Real.pi ^ 2 / delta θ k ^ 4

/-- The statement of item `CLOCK`. -/
def Statement : Prop :=
  Normalized ∧ Amplitude ∧ ClosedForm ∧ Tail

end

end QCertBench.CLOCK
