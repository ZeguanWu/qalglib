import QCertBench.QSPSYM.Defs

/-!
# QSPSYM: symmetric quantum signal processing (statement)

Item `QSPSYM` (`items/QSPSYM/ITEM.md`), library block `qspsym`. This file states; it proves
nothing. `QCertBench.QSPSYM.Main` proves `statement : Statement`.

## Source

Y. Dong, L. Lin, Y. Tong, arXiv:2204.05955v2 (library source `DLT22`), Appendix B, PDF pp. 26–27,
checked on rendered pages (2026-11-10).

* **Theorem 15** (Symmetric quantum signal processing, `W`-convention). "Given a real polynomial
  `F(x) ∈ ℝ[x]`, and `deg F = d`, satisfying 1. `F` has parity `d mod 2`, 2. `|F(x)| ≤ 1`,
  `∀x ∈ [−1, 1]`, then there exists polynomials `G(x), Q(x) ∈ ℝ[x]` and a set of symmetric phase
  factors `Φ := (φ₀, φ₁, ⋯, φ₁, φ₀) ∈ ℝ^{d+1}` such that the following QSP representation holds:
  `e^{iφ₀Z} ∏_{j=1}^d [W(x)e^{iφⱼZ}] = [[F(x) + iG(x), iQ(x)√(1−x²)], [iQ(x)√(1−x²), F(x) − iG(x)]]`
  (B2)." DLT22 quotes it from Gilyén et al. [24, Corollary 10] and Wang–Dong–Lin
  [81, Theorem 10]; the symmetric phases are proved here (rule 4; `ITEM.md`, R9).
* **Theorem 16** (`W_z`-convention). "Given a real, even polynomial `F(x) ∈ ℝ[x]`, and
  `deg F = d`, satisfying `|F(x)| ≤ 1`, `∀x ∈ [−1, 1]`, then there exists polynomials
  `G(x), Q(x) ∈ ℝ[x]` and a symmetric phase factors `Φ_z := (φ₀, φ₁, ⋯, φ₁, φ₀) ∈ ℝ^{d+1}` such
  that `U_{Φ_z}(x) = e^{iφ₀X} W_z^*(x) e^{iφ₁X} W_z(x) e^{iφ₂X} ⋯ e^{iφ₂X} W_z^*(x) e^{iφ₁X}
  W_z(x) e^{iφ₀X} = [[F(x), −Q(x)√(1−x²) + iG(x)], [Q(x)√(1−x²) + iG(x), F(x)]]` (B4)."
* **Proof of Theorem 16:** (B5) `e^{iφX} = He^{iφZ}H`; (B6) `HW_z(x)H = W(x)`,
  `HW_z^*(x)H = −e^{−iπ/2 Z}W(x)e^{−iπ/2 Z}`; (B7) `U_{Φ_z}(x) = (−1)^{d/2} He^{−iπ/4 Z}
  {e^{i(φ₀−π/4)Z}W(x)e^{i(φ₁−π/2)Z}W(x)e^{i(φ₂−π/2)Z} ⋯ e^{i(φ₂−π/2)Z}W(x)e^{i(φ₁−π/2)Z}W(x)
  e^{i(φ₀−π/4)Z}} e^{iπ/4 Z}H`; (B8) a symmetric `(ϕ₀, ϕ₁, …, ϕ₁, ϕ₀)` with the braced product
  equal to `(−1)^{d/2}` times the matrix of (B2); (B9) "Then define `φ_j = ϕ_j + (2 − δ_{j0})π/4`
  for `j = 0, …, d/2`, direct computation shows" `U_{Φ_z}(x)` equals the matrix of (B4).

## Model (each point is a reading choice in `ITEM.md`)

* `2 × 2` complex matrices; `W`, `phase` (`e^{iφZ}`) and `qspProd` (the left side of (B2)) are item
  QSPCHAR's, for `x ∈ [−1, 1]`; `Wz`, `WzConj`, `xRot` (`e^{iφX}`), `uzProd` (the left side of
  (B4)), `hadamard` are explicit matrices (`Defs.lean`; `Sanity.lean` checks them).
* `deg F = d` is `F.degree = d` (so `F ≠ 0`); parity is QSPCHAR's `HasParity` (GSLW's §2
  definition); "even" is QSPCHAR's `IsEvenPoly`; `|F(x)|` is the real absolute value.
* `G, Q` are only claimed to be real polynomials, as printed.
* Symmetric: `φ_{d−j} = φ_j` for every `j` (`IsSymmetric`).
* (B7) and (B9) are stated for even `d ≥ 2` (`d = 2m + 2`); at `d = 0` the printed shift fails
  (`ITEM.md`, R8), and Theorem 16 at `d = 0` is proved directly. The shift `shiftAmt` is `π/4` at
  `j = 0, d` and `π/2` inside, DLT22's `(2 − δ_{j0})π/4` extended symmetrically.

Auto-approved 2026-11-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.QSPSYM

open Polynomial Complex Set QCertBench.QSPCHAR

noncomputable section

/-- **DLT22 Theorem 15** (`W`-convention). -/
def Theorem15 : Prop :=
  ∀ (d : ℕ) (F : ℝ[X]), F.degree = d → HasParity F d →
    (∀ x ∈ Icc (-1 : ℝ) 1, |F.eval x| ≤ 1) →
    ∃ (G Q : ℝ[X]) (Φ : Fin (d + 1) → ℝ), IsSymmetric Φ ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, qspProd Φ x = symMat F G Q x

/-- **DLT22 Theorem 16** (`W_z`-convention). -/
def Theorem16 : Prop :=
  ∀ (d : ℕ) (F : ℝ[X]), F.degree = d → IsEvenPoly F →
    (∀ x ∈ Icc (-1 : ℝ) 1, |F.eval x| ≤ 1) →
    ∃ (G Q : ℝ[X]) (Φ : Fin (d + 1) → ℝ), IsSymmetric Φ ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, uzProd Φ x = zMat F G Q x

/-- **(B5)**: `e^{iφX} = He^{iφZ}H`. -/
def EqB5 : Prop :=
  ∀ φ : ℝ, xRot φ = hadamard * phase φ * hadamard

/-- **(B6)**: `HW_z(x)H = W(x)` and `HW_z^*(x)H = −e^{−iπ/2 Z}W(x)e^{−iπ/2 Z}`. -/
def EqB6 : Prop :=
  ∀ x ∈ Icc (-1 : ℝ) 1, hadamard * Wz x * hadamard = W x ∧
    hadamard * WzConj x * hadamard = -(phase (-(Real.pi / 2)) * W x * phase (-(Real.pi / 2)))

/-- **(B7)**, second line, for even `d = 2m + 2`: `U_{Φ_z}(x) = (−1)^{d/2} He^{−iπ/4 Z}
{QSP product with phases φ_j − shiftAmt_j} e^{iπ/4 Z}H`. -/
def EqB7 : Prop :=
  ∀ (m : ℕ) (Φ : Fin (2 * m + 2 + 1) → ℝ), ∀ x ∈ Icc (-1 : ℝ) 1,
    uzProd Φ x = (-1 : ℂ) ^ (m + 1) •
      (hadamard * phase (-(Real.pi / 4)) *
        qspProd (fun j => Φ j - shiftAmt (2 * m + 2) j) x * phase (Real.pi / 4) * hadamard)

/-- **(B8)–(B9)**, for even `d = 2m + 2`: if symmetric `ϕ` gives `(−1)^{d/2}` times the matrix of
(B2), then `φ_j = ϕ_j + shiftAmt_j` gives the matrix of (B4). -/
def EqB9 : Prop :=
  ∀ (m : ℕ) (ϕ : Fin (2 * m + 2 + 1) → ℝ) (F G Q : ℝ[X]), IsSymmetric ϕ →
    (∀ x ∈ Icc (-1 : ℝ) 1, qspProd ϕ x = (-1 : ℂ) ^ (m + 1) • symMat F G Q x) →
    ∀ x ∈ Icc (-1 : ℝ) 1, uzProd (fun j => ϕ j + shiftAmt (2 * m + 2) j) x = zMat F G Q x

/-- The statement of item `QSPSYM`. -/
def Statement : Prop :=
  Theorem15 ∧ Theorem16 ∧ EqB5 ∧ EqB6 ∧ EqB7 ∧ EqB9

end

end QCertBench.QSPSYM
