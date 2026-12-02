import QCertBench.DFT.Defs

/-!
# CLOCK: the optimal clock state of HHL (model)

Item `CLOCK` (`items/CLOCK/ITEM.md`), library block `clock` (families HHL and QPE). This file only
defines; `QCertBench.CLOCK.Statement` states the claims. Both files are frozen.

## Source

A. W. Harrow, A. Hassidim, S. Lloyd, *Quantum algorithm for linear systems of equations*,
arXiv:0811.3171**v3** (library source `HHL`): Eq. (2) = (A1) (pp. 2, 5); App. A1 steps 1–3 (p. 6);
App. A3, the state `|Ψ_{λ_j t₀}⟩` (p. 10), (A23)–(A31) and the text before and after (A32)
(p. 11). D. Dervovic et al., arXiv:1802.08227**v1** (`DHM`), §3.2.2, (74)–(79) (p. 32), is a second
reading.

## Model (each point is a reading choice in `ITEM.md`)

* **The clock register** has `T` basis states `|τ⟩`, `τ = 0, …, T − 1` (labels `Fin T`).
  `|Ψ₀⟩ = √(2/T) ∑_τ sin(π(τ + ½)/T)|τ⟩` (A1) is `clockState T`, with real amplitudes `clockAmp T τ`.
* **The conditional evolution** on an eigenvector `|u_j⟩` of `A` with eigenvalue `λ_j` is "simply the
  conditional phase `∑_τ |τ⟩⟨τ| e^{iλ_j t₀ τ/T}`" (p. 10). With `θ = λ_j t₀` (a real number), the
  clock register becomes `|Ψ_θ⟩ = √(2/T) ∑_τ e^{iθτ/T} sin(π(τ + ½)/T)|τ⟩` (`evolved T θ`).
* **The outcome amplitude.** HHL "measure in the Fourier basis", taking "the inner product with
  `(1/√T) ∑_τ e^{2πikτ/T}|τ⟩`" (p. 11). That vector is item DFT's `F_T|k⟩`, so the amplitude of
  outcome `k` is `⟨F_T k|Ψ_θ⟩ = (F_T† Ψ_θ)_k` in item DFT's convention (`amp T θ k`).
* `δ = λ_j t₀ − 2πk` is `delta θ k = θ − 2πk`.
-/

namespace QCertBench.CLOCK

open Matrix

noncomputable section

/-- The amplitude `√(2/T) sin(π(τ + ½)/T)` of `|τ⟩` in `|Ψ₀⟩`. -/
def clockAmp (T : ℕ) (τ : Fin T) : ℝ :=
  Real.sqrt (2 / T) * Real.sin (Real.pi * ((τ : ℝ) + 1 / 2) / T)

/-- **(A1)**, the clock state `|Ψ₀⟩ = √(2/T) ∑_τ sin(π(τ + ½)/T)|τ⟩`. -/
def clockState (T : ℕ) : EuclideanSpace ℂ (Fin T) :=
  WithLp.toLp 2 fun τ => ((clockAmp T τ : ℝ) : ℂ)

/-- The clock register after the conditional phase `∑_τ |τ⟩⟨τ| e^{iθτ/T}`, `θ = λ_j t₀`:
`|Ψ_θ⟩ = √(2/T) ∑_τ e^{iθτ/T} sin(π(τ + ½)/T)|τ⟩`. -/
def evolved (T : ℕ) (θ : ℝ) : Fin T → ℂ :=
  fun τ => Complex.exp (Complex.I * ((θ * (τ : ℝ) / T : ℝ) : ℂ)) * ((clockAmp T τ : ℝ) : ℂ)

/-- The amplitude of outcome `k`: the inner product of `F_T|k⟩ = (1/√T) ∑_τ e^{2πikτ/T}|τ⟩` with
`|Ψ_θ⟩`, that is `(F_T† Ψ_θ)_k` with item DFT's `F_T`. -/
def amp (T : ℕ) (θ : ℝ) (k : Fin T) : ℂ :=
  ((DFT.dft T)ᴴ *ᵥ evolved T θ) k

/-- `δ = λ_j t₀ − 2πk`, with `θ = λ_j t₀`. -/
def delta (θ : ℝ) (k : ℕ) : ℝ :=
  θ - 2 * Real.pi * k

end

end QCertBench.CLOCK
