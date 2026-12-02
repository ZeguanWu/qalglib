import Mathlib

/-!
# CAUCHY: Cauchy's integral theorem for matrix-valued functions (statement)

Item `CAUCHY` (`items/CAUCHY/ITEM.md`), library block `cauchy`, a leaf with no library inputs. This
file states; it proves nothing. `QCertBench.CAUCHY.Main` proves `statement : Statement m n ι`.

## Sources

The block's two sources use the theorem and prove none of it (`CAUCHY-3`):
* **ALL23** (An–Liu–Lin, arXiv:2303.01029v2, supplement, PDF p. 7), proof of Lemma 4: "`each entry`
  of the integrand ... is analytic with respect to ω in the region enclosed by `𝒞`. Therefore
  Cauchy's integral theorem applies", followed by (S3), which moves `∫_{-iR}^{iR}` to the half
  circle `γ_C` of radius `R` in the right half plane. `HalfDisc` below is that step.
* **JRS07** (Jansen–Ruskai–Seiler, arXiv:quant-ph/0603175v3, §II, PDF p. 3), among "well known
  facts": for a positively oriented loop `Γ` circling the spectrum associated with an orthogonal
  eigenprojection `P` of a self-adjoint `H`, `P = -(2πi)⁻¹ ∮_Γ (H - z)⁻¹ dz`.

The proving source is **Wedhorn**, *Complex Analysis*, lecture notes, summer semester 2013: paths
and integrals (Def. 2.7(5), Def. 2.8, "we calculate the integral for every component of `W`"),
homotopies (Def. 3.1), star-shaped sets (Rem. 3.9), homotopy invariance for finite-dimensional
values (Thm 3.12, Cor. 3.14), Cauchy's theorem (Thm 4.11(1)), the local formula (Thm 4.14), the
winding number (Def. 8.6, Ex. 8.8) and the formula with a winding number (Thm 8.26, `n = 0`).

## What is stated (each point is a reading choice in `ITEM.md`)

* `HomotopyInvariance`, `LoopHomotopyInvariance`: "integrals along homotopic paths agree, so contours
  can be deformed" (Wedhorn Thm 4.11(1), Thm 3.12, Cor. 3.14).
* `NullHomotopicVanishes`, `StarShapedVanishes`: `∮ F = 0`, with the block's "a region containing a
  closed contour and its interior" read as null-homotopy in the region, or as the region containing
  the segments from one point to the contour (R3, `CAUCHY-1`).
* `Rectangle`, `Disc`, `HalfDisc`: the contours with a literal interior, among them the two contours
  later items use.
* `ScalarFormula`, `CircleWinding`: the scalar Cauchy formula with its winding number.
* `ResidueForm`, `ResolventFormula`, `CircleFormula`: `f(H) = (2πi)⁻¹ ∮ f(z)(z - H)⁻¹ dz` for
  Hermitian `H` (R6), and the form in which each eigenvalue contributes its winding number (R7).

## Modeling choices

* A contour is a path `γ : ℝ → ℂ` on `[a, b]`, piecewise `C¹` in Wedhorn's sense (`IsPiecewiseC1`).
* The integral of a matrix function is taken entry by entry (`matrixPathIntegral`), as Wedhorn
  defines it and as ALL23 argue. `deriv γ` at a corner is Lean's junk value, on a null set.
* "Analytic (entrywise)" is `EntrywiseAnalyticOn`: Mathlib's `AnalyticOnNhd` for each entry.
* `U` is an open set, not necessarily connected: "region" adds nothing the proof needs (R2).
* `f(H)` for Hermitian `H` is `hermFun`: `f` applied to the eigenvalues in Mathlib's eigenbasis.
-/

namespace QCertBench.CAUCHY

open MeasureTheory Set

/-- A piecewise `C¹` path on `[a, b]`: finitely many `C¹` arcs on closed intervals, end to end
(Wedhorn Def. 2.7(5)). -/
inductive IsPiecewiseC1 (γ : ℝ → ℂ) : ℝ → ℝ → Prop
  | piece {a b : ℝ} (hab : a ≤ b) (h : ContDiffOn ℝ 1 γ (Icc a b)) : IsPiecewiseC1 γ a b
  | trans {a b c : ℝ} (h₁ : IsPiecewiseC1 γ a b) (h₂ : IsPiecewiseC1 γ b c) : IsPiecewiseC1 γ a c

/-- `∫_γ f dz = ∫_a^b f(γ t) γ'(t) dt` (Wedhorn (4.8.1)). -/
noncomputable def pathIntegral (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) : ℂ :=
  ∫ t in a..b, f (γ t) * deriv γ t

/-- The path integral of a matrix function, entry by entry (Wedhorn Def. 2.8). -/
noncomputable def matrixPathIntegral {m n : Type*} (γ : ℝ → ℂ) (a b : ℝ) (F : ℂ → Matrix m n ℂ) :
    Matrix m n ℂ :=
  Matrix.of fun i j => pathIntegral γ a b fun z => F z i j

/-- `F` is analytic entrywise on `U`, the block's and ALL23's hypothesis. -/
def EntrywiseAnalyticOn {m n : Type*} (F : ℂ → Matrix m n ℂ) (U : Set ℂ) : Prop :=
  ∀ i j, AnalyticOnNhd ℂ (fun z => F z i j) U

/-- `H` is a continuous family in `U` from `γ₀` to `γ₁`, parts (a) of Wedhorn Def. 3.1. -/
def IsFamily (U : Set ℂ) (a b : ℝ) (γ₀ γ₁ : ℝ → ℂ) (H : ℝ → ℝ → ℂ) : Prop :=
  ContinuousOn (Function.uncurry H) (Icc a b ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1, H t s ∈ U) ∧
    ∀ t ∈ Icc a b, H t 0 = γ₀ t ∧ H t 1 = γ₁ t

/-- Homotopic in `U` with fixed endpoints (Wedhorn Def. 3.1(1)). -/
def Homotopic (U : Set ℂ) (a b : ℝ) (γ₀ γ₁ : ℝ → ℂ) : Prop :=
  γ₀ a = γ₁ a ∧ γ₀ b = γ₁ b ∧
    ∃ H, IsFamily U a b γ₀ γ₁ H ∧ ∀ s ∈ Icc (0 : ℝ) 1, H a s = γ₀ a ∧ H b s = γ₀ b

/-- Loop-homotopic in `U`: every stage is a loop, and the base point may move (Wedhorn Def. 3.1(2)). -/
def LoopHomotopic (U : Set ℂ) (a b : ℝ) (γ₀ γ₁ : ℝ → ℂ) : Prop :=
  γ₀ a = γ₀ b ∧ γ₁ a = γ₁ b ∧
    ∃ H, IsFamily U a b γ₀ γ₁ H ∧ ∀ s ∈ Icc (0 : ℝ) 1, H a s = H b s

/-- A loop that contracts to a point inside `U`, through loops (Wedhorn Def. 3.1(3), with the base
point allowed to move; a contraction with a fixed base point is a special case). -/
def NullHomotopic (U : Set ℂ) (a b : ℝ) (γ : ℝ → ℂ) : Prop :=
  ∃ c : ℂ, LoopHomotopic U a b γ fun _ => c

/-- The winding number `W(γ; u) = (2πi)⁻¹ ∫_γ dz / (z - u)` (Wedhorn Def. 8.6). -/
noncomputable def windingNumber (γ : ℝ → ℂ) (a b : ℝ) (u : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * pathIntegral γ a b fun z => (z - u)⁻¹

/-- `g(H)` for Hermitian `H`: apply `g` to the eigenvalues, in Mathlib's eigenbasis. -/
noncomputable def hermFun {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (g : ℂ → ℂ) : Matrix ι ι ℂ :=
  (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun j => g (hH.eigenvalues j : ℂ)) *
    star (hH.eigenvectorUnitary : Matrix ι ι ℂ)

/-- The resolvent integral `(2πi)⁻¹ ∮_γ f(z) (z - H)⁻¹ dz`. -/
noncomputable def resolventIntegral {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) : Matrix ι ι ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ •
    matrixPathIntegral γ a b fun z => f z • (z • (1 : Matrix ι ι ℂ) - H)⁻¹

/-- Integrals along homotopic paths agree (Wedhorn Thm 4.11(1), Cor. 3.14). -/
def HomotopyInvariance (m n : Type*) : Prop :=
  ∀ (U : Set ℂ) (_ : IsOpen U) (F : ℂ → Matrix m n ℂ) (_ : EntrywiseAnalyticOn F U)
    (a b : ℝ) (γ₀ γ₁ : ℝ → ℂ) (_ : IsPiecewiseC1 γ₀ a b) (_ : IsPiecewiseC1 γ₁ a b)
    (_ : Homotopic U a b γ₀ γ₁),
    matrixPathIntegral γ₀ a b F = matrixPathIntegral γ₁ a b F

/-- Contours can be deformed: integrals along loop-homotopic loops agree (Wedhorn Thm 4.11(1),
Thm 3.12). -/
def LoopHomotopyInvariance (m n : Type*) : Prop :=
  ∀ (U : Set ℂ) (_ : IsOpen U) (F : ℂ → Matrix m n ℂ) (_ : EntrywiseAnalyticOn F U)
    (a b : ℝ) (γ₀ γ₁ : ℝ → ℂ) (_ : IsPiecewiseC1 γ₀ a b) (_ : IsPiecewiseC1 γ₁ a b)
    (_ : LoopHomotopic U a b γ₀ γ₁),
    matrixPathIntegral γ₀ a b F = matrixPathIntegral γ₁ a b F

/-- `∮ F = 0` on a contour that is null-homotopic in the region (reading R3 of the block's "a region
containing a closed contour and its interior"). -/
def NullHomotopicVanishes (m n : Type*) : Prop :=
  ∀ (U : Set ℂ) (_ : IsOpen U) (F : ℂ → Matrix m n ℂ) (_ : EntrywiseAnalyticOn F U)
    (a b : ℝ) (γ : ℝ → ℂ) (_ : IsPiecewiseC1 γ a b) (_ : NullHomotopic U a b γ),
    matrixPathIntegral γ a b F = 0

/-- `∮ F = 0` on a closed contour when the region contains every segment from one point `c` to the
contour (Wedhorn Rem. 3.9); a convex region, and the convex hull of the contour, are special cases. -/
def StarShapedVanishes (m n : Type*) : Prop :=
  ∀ (U : Set ℂ) (_ : IsOpen U) (F : ℂ → Matrix m n ℂ) (_ : EntrywiseAnalyticOn F U)
    (a b : ℝ) (γ : ℝ → ℂ) (_ : IsPiecewiseC1 γ a b) (_ : γ a = γ b)
    (c : ℂ) (_ : ∀ t ∈ Icc a b, segment ℝ c (γ t) ⊆ U),
    matrixPathIntegral γ a b F = 0

/-- `∮ F = 0` around a rectangle: the region contains the closed rectangle with opposite corners
`z`, `w`. The four sides are written as Mathlib's `integral_boundary_rect_eq_zero_of_differentiableOn`
writes them. -/
def Rectangle (m n : Type*) : Prop :=
  ∀ (U : Set ℂ) (_ : IsOpen U) (F : ℂ → Matrix m n ℂ) (_ : EntrywiseAnalyticOn F U) (z w : ℂ)
    (_ : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ U) (i : m) (j : n),
    (∫ x : ℝ in z.re..w.re, F (x + z.im * Complex.I) i j) -
        (∫ x : ℝ in z.re..w.re, F (x + w.im * Complex.I) i j) +
        Complex.I * (∫ y : ℝ in z.im..w.im, F (w.re + y * Complex.I) i j) -
        Complex.I * (∫ y : ℝ in z.im..w.im, F (z.re + y * Complex.I) i j) = 0

/-- `∮ F = 0` around a circle: the region contains the closed disc. -/
def Disc (m n : Type*) : Prop :=
  ∀ (U : Set ℂ) (_ : IsOpen U) (F : ℂ → Matrix m n ℂ) (_ : EntrywiseAnalyticOn F U)
    (c : ℂ) (R : ℝ) (_ : 0 ≤ R) (_ : Metric.closedBall c R ⊆ U),
    matrixPathIntegral (circleMap c R) 0 (2 * Real.pi) F = 0

/-- ALL23 (S3), for one `R`, and Fig. S1: when the region contains the closed half disc in the right
half plane, the integral along the imaginary axis from `-iR` to `iR` equals the integral along the
half circle `γ_C(θ) = R e^{iθ}`, `θ ∈ [-π/2, π/2]`. -/
def HalfDisc (m n : Type*) : Prop :=
  ∀ (U : Set ℂ) (_ : IsOpen U) (F : ℂ → Matrix m n ℂ) (_ : EntrywiseAnalyticOn F U)
    (R : ℝ) (_ : 0 < R) (_ : {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} ⊆ U),
    matrixPathIntegral (fun t : ℝ => (t : ℂ) * Complex.I) (-R) R F =
      matrixPathIntegral (circleMap 0 R) (-(Real.pi / 2)) (Real.pi / 2) F

/-- The scalar Cauchy formula: `(2πi)⁻¹ ∮ f(z)/(z - w) dz = W(γ; w) f(w)` for a null-homotopic
contour (Wedhorn Thm 8.26 at `n = 0`, for the null-homologous cycles a null-homotopic loop gives). -/
def ScalarFormula : Prop :=
  ∀ (U : Set ℂ) (_ : IsOpen U) (f : ℂ → ℂ) (_ : AnalyticOnNhd ℂ f U)
    (a b : ℝ) (γ : ℝ → ℂ) (_ : IsPiecewiseC1 γ a b) (_ : NullHomotopic U a b γ)
    (w : ℂ) (_ : w ∈ U) (_ : ∀ t ∈ Icc a b, γ t ≠ w),
    (2 * Real.pi * Complex.I)⁻¹ * pathIntegral γ a b (fun z => f z * (z - w)⁻¹) =
      windingNumber γ a b w * f w

/-- A circle winds once around every point of its open disc (Wedhorn Ex. 8.8). -/
def CircleWinding : Prop :=
  ∀ (c : ℂ) (R : ℝ) (w : ℂ) (_ : w ∈ Metric.ball c R),
    windingNumber (circleMap c R) 0 (2 * Real.pi) w = 1

/-- Each eigenvalue contributes its winding number: for Hermitian `H`, `f` analytic on `U` and a
contour null-homotopic in `U` that avoids the spectrum,
`(2πi)⁻¹ ∮ f(z) (z - H)⁻¹ dz = g(H)`, with `g(u) = W(γ; u) f(u)`. No eigenvalue need lie in `U`:
one outside `U` has winding number `0`. -/
def ResidueForm (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (U : Set ℂ) (_ : IsOpen U) (f : ℂ → ℂ)
    (_ : AnalyticOnNhd ℂ f U) (a b : ℝ) (γ : ℝ → ℂ) (_ : IsPiecewiseC1 γ a b)
    (_ : NullHomotopic U a b γ) (_ : ∀ t ∈ Icc a b, ∀ j, γ t ≠ (hH.eigenvalues j : ℂ)),
    resolventIntegral H γ a b f = hermFun hH fun u => windingNumber γ a b u * f u

/-- The block's formula: `f(H) = (2πi)⁻¹ ∮ f(z) (z - H)⁻¹ dz` when the contour avoids the spectrum and
encloses it, once, positively (`W(γ; λ) = 1` for every eigenvalue `λ`). -/
def ResolventFormula (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (U : Set ℂ) (_ : IsOpen U) (f : ℂ → ℂ)
    (_ : AnalyticOnNhd ℂ f U) (a b : ℝ) (γ : ℝ → ℂ) (_ : IsPiecewiseC1 γ a b)
    (_ : NullHomotopic U a b γ) (_ : ∀ t ∈ Icc a b, ∀ j, γ t ≠ (hH.eigenvalues j : ℂ))
    (_ : ∀ j, windingNumber γ a b (hH.eigenvalues j : ℂ) = 1),
    hermFun hH f = resolventIntegral H γ a b f

/-- The block's formula on a circle: the region contains the closed disc, and the open disc contains
the spectrum. -/
def CircleFormula (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (U : Set ℂ) (_ : IsOpen U) (f : ℂ → ℂ)
    (_ : AnalyticOnNhd ℂ f U) (c : ℂ) (R : ℝ) (_ : 0 < R) (_ : Metric.closedBall c R ⊆ U)
    (_ : ∀ j, (hH.eigenvalues j : ℂ) ∈ Metric.ball c R),
    hermFun hH f = resolventIntegral H (circleMap c R) 0 (2 * Real.pi) f

/-- Everything item `CAUCHY` proves. `m × n` is the shape of the matrix functions; `ι` indexes `H`. -/
def Statement (m n ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  HomotopyInvariance m n ∧ LoopHomotopyInvariance m n ∧ NullHomotopicVanishes m n ∧
    StarShapedVanishes m n ∧ Rectangle m n ∧ Disc m n ∧ HalfDisc m n ∧
    ScalarFormula ∧ CircleWinding ∧ ResidueForm ι ∧ ResolventFormula ι ∧ CircleFormula ι

end QCertBench.CAUCHY
