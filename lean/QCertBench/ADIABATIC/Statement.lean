import QCertBench.RIESZ.Statement
import QCertBench.TORDERED.Statement

/-!
# ADIABATIC: the adiabatic theorem with explicit gap dependence (statement)

Item `ADIABATIC` (`items/ADIABATIC/ITEM.md`), library block `adiabatic`, the target of the `ADIA`
family, which uses `riesz` and `tordered` (accepted) and `opnorm` (Mathlib). This file states; it
proves nothing. `QCertBench.ADIABATIC.Main` proves `statement : Statement ι`.

## Source

**JRS07** (Jansen–Ruskai–Seiler, arXiv:quant-ph/0603175v3), §II, PDF pp. 3–5, checked on renders:
* Conditions (i)–(iii): `H(s)`, `s ∈ I`, self-adjoint; `k ≥ 2` times continuously differentiable;
  "there are two real-valued, continuous functions `b₊` and `b₋`, and a number `g > 0` such that
  `dist({b₊(s), b₋(s)}, σ(H(s))) > g` (`s ∈ I`), and `P(s)` is associated with the nonempty band
  `σ(H(s)) ∩ [b₋(s), b₊(s)]`".
* **Theorem 1**: "For `ψ ∈ P(0)` the transition probability is of order `O(1/τ²)`, i.e.
  `⟨U_τ(s)ψ, [1 - P(s)]U_τ(s)ψ⟩ = O(1/τ²)` and `‖P_τ(s) - P(s)‖ = O(1/τ)`. Both estimates hold
  uniformly on compact subsets of `I`." Here `P_τ(s) := U_τ(s)P(0)U_τ(s)†`.
* **Theorem 3**: "Suppose that the spectrum of `H(s)` restricted to `P(s)` consists of `m(s)`
  eigenvalues (each possibly degenerate, crossing permitted) separated by a gap `g(s)` from the rest
  of the spectrum of `H(s)`, and `H, H', H''` are bounded operators. (This assumption is always
  fulfilled in finite-dimensional spaces.) Then for `ψ ∈ P(0)` and any `s ∈ I`,
  `⟨U_τ(s)ψ, [1 - P(s)]U_τ(s)ψ⟩ ≤ A(s)²`, `‖P_τ(s) - P(s)‖ ≤ A(s)`, (6) where
  `A(s) = (1/τ) √m‖P'‖/g |_u.b. + (1/τ) ∫₀ˢ (√m (‖QP''P‖ + ‖P'‖²)/g + 2m ‖H'‖‖P'‖/g²)`
  `≤ (1/τ) m‖H'‖/g² |_u.b. + (1/τ) ∫₀ˢ (m‖H''‖/g² + 7m√m ‖H'‖²/g³)`, and `f|_u.b.` is a shorthand
  for `f(0) + f(s)`."
* §V: `m(s)` counts the eigenvalues `λ₁(s), …, λ_{m(s)}(s)` in the band, "each eigenvalue might be
  degenerate and the eigenvalues are allowed to cross", and
  `g(s) := dist({λ₁(s), …, λ_m(s)}, σ(H(s)) \ {λ₁(s), …, λ_m(s)})`.

## What is stated (each point is a reading choice in `ITEM.md`)

* `Theorem3`: both displayed forms of `A(s)`, with `P ∈ C²` as part of the conclusion (JRS07 §III
  claims it; `P'`, `P''` are its derivatives, unique since `T > 0`), and the integrands integrable.
* `Theorem1`: the qualitative form, with `∃ C` chosen before `τ`, `U`, `s` and `ψ`.

**Not stated:** Theorem 2 (not in the block), Theorem 4 (not in the block; `ADIA-2`), Lemma 8's
general estimate (20) (`ADIA-3`), and `s < 0` (R4).

## Modeling choices

* `H` is a family of Hermitian matrices on `ℂ^ι`, `ι` finite (R1): a finite-dimensional reading of
  JRS07's Hilbert space, **not** the general operator theorem. Norms are the `L²` operator norm.
* `I = [0, T]` with `T > 0` (R4), `s ∈ [0, T]`; derivatives are taken within `[0, T]` (one-sided at
  the ends); `H` is exactly `C²` there, JRS07's weakest case `k = 2` (R3).
* `P(s)` is not a hypothesis: it is `bandProjection`, the orthogonal projection onto the spectral
  subspace of the band of `H(s)` (R5).
* `m(s) = bandCount`: **distinct** eigenvalues in the band, not counted with multiplicity (R6).
* `g(s) = bandGap`: JRS07's §V distance, an infimum over pairs (R7). If the band or the rest of the
  spectrum is empty, the infimum is over nothing and Lean's value is `0`, so the terms `f/g`, which
  read `f/0 = 0`, vanish. That is JRS07's `dist(·, ∅) = +∞` when the rest is empty.
* The propagator is any solution of `i∂ₛU = τH(s)U`, `U(0) = 1`, on `[0, T]` (`TORDERED.SolvesOn`);
  unitarity and existence are not assumed (R8).
* `ψ ∈ P(0)` is a unit vector of the spectral subspace, as in JRS07 (8) (R9).
-/

namespace QCertBench.ADIABATIC

open Set Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real points of the spectrum of `H`. For a Hermitian matrix these are its eigenvalues. -/
def realSpectrum (H : Matrix ι ι ℂ) : Set ℝ :=
  {μ | (μ : ℂ) ∈ spectrum ℂ H}

/-- JRS07's `m` at one `s`: the number of **distinct** eigenvalues of `H` in the band `[lo, hi]`. -/
noncomputable def bandCount (H : Matrix ι ι ℂ) (lo hi : ℝ) : ℕ :=
  (realSpectrum H ∩ Icc lo hi).ncard

/-- JRS07's `g` at one `s`: the distance from the eigenvalues in the band `[lo, hi]` to the rest of
the spectrum. It is `0` in Lean if either set is empty (`ITEM.md`, R7). -/
noncomputable def bandGap (H : Matrix ι ι ℂ) (lo hi : ℝ) : ℝ :=
  sInf {d | ∃ x ∈ realSpectrum H ∩ Icc lo hi, ∃ y ∈ realSpectrum H \ Icc lo hi, d = |x - y|}

/-- JRS07's `P` at one `s`: the orthogonal projection onto the spectral subspace of the band. -/
noncomputable def bandProjection (H : Matrix ι ι ℂ) (lo hi : ℝ) : Matrix ι ι ℂ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm (RIESZ.spectralSubspace H (Icc lo hi)).starProjection

/-- `f` is twice continuously differentiable on `[0, T]`, with derivatives `f'` and `f''` taken
within `[0, T]` (one-sided at the ends). -/
structure IsC2On (T : ℝ) (f f' f'' : ℝ → Matrix ι ι ℂ) : Prop where
  hasDeriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Icc 0 T) s
  hasDeriv' : ∀ s ∈ Icc 0 T, HasDerivWithinAt f' (f'' s) (Icc 0 T) s
  continuousOn'' : ContinuousOn f'' (Icc 0 T)

/-- JRS07's conditions (i)–(iii), for matrices, on `I = [0, T]`, with `H ∈ C²`. -/
structure GeneralConditions (T g₀ : ℝ) (H H' H'' : ℝ → Matrix ι ι ℂ) (bm bp : ℝ → ℝ) : Prop where
  T_pos : 0 < T
  g₀_pos : 0 < g₀
  /-- (i) -/
  isHermitian : ∀ s ∈ Icc 0 T, (H s).IsHermitian
  /-- (ii), with `k = 2` -/
  isC2 : IsC2On T H H' H''
  /-- (iii): `b₋` and `b₊` are continuous … -/
  continuousOn_bm : ContinuousOn bm (Icc 0 T)
  continuousOn_bp : ContinuousOn bp (Icc 0 T)
  /-- … in order; JRS07's nonempty band implies this (`ITEM.md`, R5) … -/
  bm_lt_bp : ∀ s ∈ Icc 0 T, bm s < bp s
  /-- … and `dist({b₊(s), b₋(s)}, σ(H(s))) > g`. -/
  gap : ∀ s ∈ Icc 0 T, ∀ μ ∈ realSpectrum (H s), g₀ < |bp s - μ| ∧ g₀ < |bm s - μ|

/-- `U` is the propagator of `i∂ₛU = τH(s)U` on `[0, T]`, JRS07's (2): `U(0) = 1` and
`U'(s) = -iτH(s)U(s)`, in `TORDERED`'s form. -/
def IsPropagator (τ T : ℝ) (H U : ℝ → Matrix ι ι ℂ) : Prop :=
  U 0 = 1 ∧ TORDERED.SolvesOn 0 T (fun s => (-(Complex.I * (τ : ℂ))) • H s) 0 U

/-- JRS07's transition probability `⟨Uψ, (1 - P)Uψ⟩`. The inner product is real, since `1 - P` is
self-adjoint; this is its real part (`ITEM.md`, R9). -/
noncomputable def transition (U P : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  (inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U ψ)
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((1 - P) * U) ψ)).re

section Bound

variable (H' H'' P P' P'' : ℝ → Matrix ι ι ℂ) (m g : ℝ → ℝ)

/-- The integrand of the first form of `A(s)`:
`√m (‖QP''P‖ + ‖P'‖²)/g + 2m ‖H'‖‖P'‖/g²`, with `Q = 1 - P`. -/
noncomputable def integrandP (s : ℝ) : ℝ :=
  √(m s) * (‖(1 - P s) * P'' s * P s‖ + ‖P' s‖ ^ 2) / g s + 2 * m s * (‖H' s‖ * ‖P' s‖) / g s ^ 2

/-- The integrand of the second form of `A(s)`: `m‖H''‖/g² + 7m√m ‖H'‖²/g³`. -/
noncomputable def integrandH (s : ℝ) : ℝ :=
  m s * ‖H'' s‖ / g s ^ 2 + 7 * m s * √(m s) * ‖H' s‖ ^ 2 / g s ^ 3

/-- The first form of `A(s)`: `(1/τ) √m‖P'‖/g |_u.b. + (1/τ) ∫₀ˢ integrandP`, and `f|_u.b.` is
`f(0) + f(s)`. -/
noncomputable def formP (τ s : ℝ) : ℝ :=
  (1 / τ) * (√(m 0) * ‖P' 0‖ / g 0 + √(m s) * ‖P' s‖ / g s) +
    (1 / τ) * ∫ u in (0 : ℝ)..s, integrandP H' P P' P'' m g u

/-- The second form of `A(s)`: `(1/τ) m‖H'‖/g² |_u.b. + (1/τ) ∫₀ˢ integrandH`. -/
noncomputable def formH (τ s : ℝ) : ℝ :=
  (1 / τ) * (m 0 * ‖H' 0‖ / g 0 ^ 2 + m s * ‖H' s‖ / g s ^ 2) +
    (1 / τ) * ∫ u in (0 : ℝ)..s, integrandH H' H'' m g u

end Bound

/-- JRS07's `m(s)`. -/
noncomputable def count (H : ℝ → Matrix ι ι ℂ) (bm bp : ℝ → ℝ) (s : ℝ) : ℝ :=
  bandCount (H s) (bm s) (bp s)

/-- JRS07's `g(s)`. -/
noncomputable def gapAt (H : ℝ → Matrix ι ι ℂ) (bm bp : ℝ → ℝ) (s : ℝ) : ℝ :=
  bandGap (H s) (bm s) (bp s)

/-- JRS07's `P(s)`. -/
noncomputable def projAt (H : ℝ → Matrix ι ι ℂ) (bm bp : ℝ → ℝ) (s : ℝ) : Matrix ι ι ℂ :=
  bandProjection (H s) (bm s) (bp s)

variable (ι)

/-- **JRS07 Theorem 3**, for matrices. Under conditions (i)–(iii) with `H ∈ C²` on `[0, T]`:
`P` is `C²` on `[0, T]`, with derivatives `P'`, `P''`; both integrands are integrable; and for every
`τ > 0`, every propagator `U`, every `s ∈ [0, T]`:
* for each unit vector `ψ` in the spectral subspace of the band of `H(0)`,
  `⟨U(s)ψ, (1 - P(s))U(s)ψ⟩ ≤ A(s)²`;
* `‖U(s)P(0)U(s)† - P(s)‖ ≤ A(s)`;
* `A(s) ≤ A'(s)`.
Here `A` is the first form of the source, in `P'` and `P''`, and `A'` the second, in `H'` and `H''`,
with the constant `7m√m`. -/
def Theorem3 : Prop :=
  ∀ (H H' H'' : ℝ → Matrix ι ι ℂ) (bm bp : ℝ → ℝ) (T g₀ : ℝ),
    GeneralConditions T g₀ H H' H'' bm bp →
    ∃ P' P'' : ℝ → Matrix ι ι ℂ, IsC2On T (projAt H bm bp) P' P'' ∧
      (∀ s ∈ Icc 0 T,
        IntervalIntegrable (integrandP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp))
          volume 0 s ∧
        IntervalIntegrable (integrandH H' H'' (count H bm bp) (gapAt H bm bp)) volume 0 s) ∧
      ∀ τ : ℝ, 0 < τ → ∀ U : ℝ → Matrix ι ι ℂ, IsPropagator τ T H U → ∀ s ∈ Icc 0 T,
        (∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
          ψ ∈ RIESZ.spectralSubspace (H 0) (Icc (bm 0) (bp 0)) →
          transition (U s) (projAt H bm bp s) ψ ≤
            formP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) τ s ^ 2) ∧
        ‖U s * projAt H bm bp 0 * (U s)ᴴ - projAt H bm bp s‖ ≤
          formP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) τ s ∧
        formP H' (projAt H bm bp) P' P'' (count H bm bp) (gapAt H bm bp) τ s ≤
          formH H' H'' (count H bm bp) (gapAt H bm bp) τ s

/-- **JRS07 Theorem 1**, for matrices, with `I = [0, T]` compact: under conditions (i)–(iii) with
`H ∈ C²`, there is a constant `C`, chosen before `τ`, `U`, `s` and `ψ`, with
`⟨U(s)ψ, (1 - P(s))U(s)ψ⟩ ≤ C²/τ²` and `‖U(s)P(0)U(s)† - P(s)‖ ≤ C/τ`. -/
def Theorem1 : Prop :=
  ∀ (H H' H'' : ℝ → Matrix ι ι ℂ) (bm bp : ℝ → ℝ) (T g₀ : ℝ),
    GeneralConditions T g₀ H H' H'' bm bp →
    ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ U : ℝ → Matrix ι ι ℂ, IsPropagator τ T H U → ∀ s ∈ Icc 0 T,
      (∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
        ψ ∈ RIESZ.spectralSubspace (H 0) (Icc (bm 0) (bp 0)) →
        transition (U s) (projAt H bm bp s) ψ ≤ C ^ 2 / τ ^ 2) ∧
      ‖U s * projAt H bm bp 0 * (U s)ᴴ - projAt H bm bp s‖ ≤ C / τ

/-- Everything item `ADIABATIC` proves. -/
def Statement : Prop :=
  Theorem3 ι ∧ Theorem1 ι

end QCertBench.ADIABATIC
