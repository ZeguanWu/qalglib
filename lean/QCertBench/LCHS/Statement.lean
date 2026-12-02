import QCertBench.TORDERED.Statement

/-!
# LCHS: linear combination of Hamiltonian simulation (statement)

Item `LCHS` (`items/LCHS/ITEM.md`), library block `lchs`, the target of family `LCHS`. It uses
blocks `tordered` (item `TORDERED`: `texp`, the time-ordered exponential) and `cauchy` (item
`CAUCHY`: the half-disc form of Cauchy's theorem, used in the proof only). This file states; it
proves nothing. `QCertBench.LCHS.Main` proves `statement : Statement ι`.

## Source

D. An, J.-P. Liu, L. Lin, *Linear combination of Hamiltonian simulation for nonunitary dynamics
with optimal state preparation cost*, arXiv:2303.01029v2 (library source `ALL23`): main text p. 2,
Theorem 1, Eq. (2) and Eq. (4); supplement (PDF pp. 7–9), Lemma 4 (S1), Lemma 5 (S8) and the proof
of Theorem 1, (S9)–(S14). As printed (checked on renders of PDF pp. 2, 7, 8, 9):
* **Theorem 1.** "Let `A(t) ∈ ℂ^{N×N}`, `t ∈ 𝓘 = [0, T]` be decomposed into a Hermitian and an
  anti-Hermitian part, `A(t) = L(t) + iH(t)`, where `L(t) = (A(t) + A†(t))/2` and
  `H(t) = (A(t) − A†(t))/(2i)`. Assume `L(t) ⪰ 0` for all `t ∈ 𝓘`. Then (`𝒯` is the time ordering
  operator) (2) `𝒯e^{−∫₀ᵗ A(s)ds} = ∫_ℝ 1/(π(1 + k²)) 𝒯e^{−i∫₀ᵗ(H(s)+kL(s))ds} dk`."
* **Eq. (4)** (p. 2): "The condition that the Hermitian part `L(t)` is positive semidefinite can
  always be satisfied without loss of generality. Indeed, by redefining `u(t) = e^{ct}v(t)`, the
  equation for `v(t)` is `∂ₜv(t) = −(L(t) + cI + iH(t))v(t) + e^{−ct}b(t)`, `v(0) = u₀`. By choosing
  `−c` to be the minimum of the smallest eigenvalues of `L(t)` on `t ∈ 𝓘`, `L(t) + cI` is a positive
  semidefinite matrix." (`u` solves Eq. (1), `∂ₜu = −A(t)u + b(t)`; Theorem 1 is the case `b = 0`.)
* **Lemma 4.** "Let `H, L ∈ ℂ^{N×N}` be Hermitian matrices, and `L ≻ 0`. Then
  (S1) `𝒫∫_ℝ 1/(1 + ik) e^{−i(H+kL)} dk := lim_{R→∞} ∫_{−R}^{R} 1/(1 + ik) e^{−i(H+kL)} dk = 0`.
  Here `𝒫` stands for the Cauchy principal value of the integral."
* **Lemma 5.** "Let `H(t), L(t) ∈ ℂ^{N×N}` be Hermitian matrices on `t ∈ 𝓘 = (0, T]`. Assume
  `L(t) ⪰ λ₀ > 0` for all `t ∈ 𝓘`. Then for any `0 < t ≤ T`,
  (S8) `𝒫∫_ℝ 1/(1 + ik) 𝒯e^{−i∫₀ᵗ(H(s)+kL(s))ds} dk = 0`."

## What is stated (each point is a reading choice in `ITEM.md`)

* `Decomposition`: `A = L + iH` with `L`, `H` Hermitian, for the source's `L` and `H`.
* `Shift`: Eq. (4) with `b = 0`, in operator form, and a `c` that makes `L + cI ⪰ 0` on `[0, T]`.
* `Lemma4`: (S1), with the principal value as the source defines it.
* `Lemma5`: (S8), likewise.
* `Theorem1`: Eq. (2), with the integral over `ℝ` absolutely convergent (the integrand is
  integrable), for every `t ∈ [0, T]`.

## Model

* Matrices are `Matrix ι ι ℂ` over a finite index type `ι` (the source's `ℂ^{N×N}`), with Mathlib's
  `L²` operator norm (`open scoped Matrix.Norms.L2Operator`), as in item `TORDERED`. Integrals are
  Bochner integrals in this normed space; its topology is the entrywise one.
* `𝒯e^{−∫₀ᵗ G(s)ds}` is `TORDERED.texp (fun s => −G s) 0 t`: the value at `t` of the solution of
  `U' = −G U`, `U(0) = I` (item `TORDERED`, accepted). `texp` needs a generator continuous on `ℝ`, so
  `A`, `H`, `L` are continuous on `ℝ`. The identities at `t ∈ [0, T]` involve only the values on
  `[0, t]`, so any `A` continuous on `[0, T]` is covered by extending it continuously to `ℝ`.
* `L ≻ 0` is `Matrix.PosDef`; `L ⪰ 0` is `Matrix.PosSemidef`; `L ⪰ λ₀` is
  `(L − λ₀ I).PosSemidef`, all over Mathlib's `ComplexOrder`.
* The principal value `𝒫∫_ℝ f = 0` is the source's definition, `∫_{−R}^{R} f → 0` as `R → ∞`
  (`R` real), together with the existence of each `∫_{−R}^{R} f`, so that the limit is not taken
  over a default value.
* The matrix exponential in Lemma 4 is Mathlib's `NormedSpace.exp`.
-/

namespace QCertBench.LCHS

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The source's `L = (A + A†)/2`, the Hermitian part. -/
noncomputable def lPart (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 : ℂ)⁻¹ • (M + Mᴴ)

/-- The source's `H = (A − A†)/(2i)`, so that `iH` is the anti-Hermitian part. -/
noncomputable def hPart (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 * Complex.I)⁻¹ • (M - Mᴴ)

/-- `𝒯e^{−∫₀ᵗ A(s)ds}`, the solution operator of `u' = −A(t)u` (ALL23 Eq. (1) with `b = 0`). -/
noncomputable def evol (A : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  TORDERED.texp (fun s => -A s) 0 t

/-- `𝒯e^{−i∫₀ᵗ(H(s)+kL(s))ds}`, the Hamiltonian simulation with Hamiltonian `H + kL`. -/
noncomputable def hamSim (H L : ℝ → Matrix ι ι ℂ) (k t : ℝ) : Matrix ι ι ℂ :=
  TORDERED.texp (fun s => -(Complex.I • (H s + (k : ℂ) • L s))) 0 t

/-- The Cauchy–Lorentz density `1/(π(1 + k²))` of ALL23 Eqs. (2)–(3). -/
noncomputable def cauchyWeight (k : ℝ) : ℝ :=
  (Real.pi * (1 + k ^ 2))⁻¹

/-- The principal value `𝒫∫_ℝ f(k) dk` vanishes, in the source's sense
`lim_{R→∞} ∫_{−R}^{R} f(k) dk = 0`, each `∫_{−R}^{R} f` existing. -/
def PVZero (f : ℝ → Matrix ι ι ℂ) : Prop :=
  (∀ R : ℝ, IntervalIntegrable f volume (-R) R) ∧
    Tendsto (fun R : ℝ => ∫ k in (-R)..R, f k) atTop (𝓝 0)

variable (ι)

/-- **The decomposition** of Theorem 1: `A = L + iH`, with `L = (A + A†)/2` and
`H = (A − A†)/(2i)` both Hermitian. -/
def Decomposition : Prop :=
  ∀ M : Matrix ι ι ℂ,
    M = lPart M + Complex.I • hPart M ∧ (lPart M).IsHermitian ∧ (hPart M).IsHermitian

/-- **ALL23 Eq. (4) with `b = 0`** ("without loss of generality"): for every real `c`, the parts of
`A + cI` are `L + cI` and `H`, and `𝒯e^{−∫₀ᵗ A} = e^{ct} 𝒯e^{−∫₀ᵗ (A + cI)}` (that is,
`u(t) = e^{ct} v(t)`); and on `[0, T]` some `c` makes `L(t) + cI ⪰ 0`. -/
def Shift : Prop :=
  ∀ A : ℝ → Matrix ι ι ℂ, Continuous A →
    (∀ c : ℝ,
      (∀ s, lPart (A s + (c : ℂ) • 1) = lPart (A s) + (c : ℂ) • 1 ∧
        hPart (A s + (c : ℂ) • 1) = hPart (A s)) ∧
      ∀ t, evol A t = Real.exp (c * t) • evol (fun s => A s + (c : ℂ) • 1) t) ∧
    ∀ T : ℝ, ∃ c : ℝ, ∀ t ∈ Icc 0 T, (lPart (A t) + (c : ℂ) • 1).PosSemidef

/-- **ALL23 Lemma 4** (S1): for Hermitian `H` and `L ≻ 0`,
`𝒫∫_ℝ 1/(1 + ik) e^{−i(H+kL)} dk = 0`. -/
def Lemma4 : Prop :=
  ∀ H L : Matrix ι ι ℂ, H.IsHermitian → L.PosDef →
    PVZero fun k : ℝ =>
      (1 + Complex.I * k)⁻¹ • NormedSpace.exp (-(Complex.I • (H + (k : ℂ) • L)))

/-- **ALL23 Lemma 5** (S8): for `H(t)`, `L(t)` Hermitian on `(0, T]` with `L(t) ⪰ λ₀ > 0` there,
`𝒫∫_ℝ 1/(1 + ik) 𝒯e^{−i∫₀ᵗ(H(s)+kL(s))ds} dk = 0` for every `0 < t ≤ T`. -/
def Lemma5 : Prop :=
  ∀ (T : ℝ) (H L : ℝ → Matrix ι ι ℂ), Continuous H → Continuous L →
    (∀ t ∈ Ioc 0 T, (H t).IsHermitian ∧ (L t).IsHermitian) →
    ∀ lam0 : ℝ, 0 < lam0 → (∀ t ∈ Ioc 0 T, (L t - (lam0 : ℂ) • 1).PosSemidef) →
    ∀ t ∈ Ioc 0 T, PVZero fun k : ℝ => (1 + Complex.I * k)⁻¹ • hamSim H L k t

/-- **ALL23 Theorem 1**, Eq. (2): if `L(t) ⪰ 0` on `[0, T]`, then for every `t ∈ [0, T]` the
integrand `k ↦ 1/(π(1 + k²)) 𝒯e^{−i∫₀ᵗ(H+kL)}` is integrable on `ℝ` and
`𝒯e^{−∫₀ᵗ A(s)ds} = ∫_ℝ 1/(π(1 + k²)) 𝒯e^{−i∫₀ᵗ(H(s)+kL(s))ds} dk`. -/
def Theorem1 : Prop :=
  ∀ (T : ℝ) (A : ℝ → Matrix ι ι ℂ), Continuous A →
    (∀ t ∈ Icc 0 T, (lPart (A t)).PosSemidef) →
    ∀ t ∈ Icc 0 T,
      Integrable (fun k : ℝ =>
        cauchyWeight k • hamSim (fun s => hPart (A s)) (fun s => lPart (A s)) k t) ∧
      evol A t = ∫ k : ℝ,
        cauchyWeight k • hamSim (fun s => hPart (A s)) (fun s => lPart (A s)) k t

/-- The statement of item `LCHS`. -/
def Statement : Prop :=
  Decomposition ι ∧ Shift ι ∧ Lemma4 ι ∧ Lemma5 ι ∧ Theorem1 ι

end QCertBench.LCHS
