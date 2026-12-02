import Mathlib

/-!
# DUHAMEL: Duhamel's principle (statement)

Item `DUHAMEL` (`items/DUHAMEL/ITEM.md`), library block `duhamel`, which uses blocks `matexp`
and `opnorm` (Mathlib's matrix exponential and matrix L2 operator norm). This file states; it
proves nothing. `QCertBench.DUHAMEL.Main` proves `statement : Statement ι`.

## Source

L. Lin, *Lecture notes on quantum algorithms for scientific computation*, arXiv:2201.08309v1
(library source `LL`, registry key `arxiv:2201.08309`), §1.6, pp. 19–20:
* **Proposition 1.13 (Duhamel's principle for Hamiltonian simulation).** Let
  `U(t), Ũ(t) ∈ ℂ^{N×N}` satisfy
  (1.69) `i∂ₜU(t) = HU(t)`, `i∂ₜŨ(t) = HŨ(t) + B(t)`, `U(0) = Ũ(0) = I`,
  where `H ∈ ℂ^{N×N}` is a Hermitian matrix, and `B(t) ∈ ℂ^{N×N}` is an arbitrary matrix. Then
  (1.70) `Ũ(t) = U(t) − i ∫₀ᵗ U(t − s) B(s) ds`, and
  (1.71) `‖Ũ(t) − U(t)‖ ≤ ∫₀ᵗ ‖B(s)‖ ds`.
* Proof: "Directly verify that Eq. (1.70) is the solution to the differential equation."
* After the proof, LL's special case `B(t) = E(t)Ũ(t)`, Eqs. (1.72)–(1.73), is **not** part of
  this statement: it is printed without a derivation, and (1.73) is false unless `E(t)` is
  Hermitian (issue DUH-1 in `ITEM.md`).
* `‖A‖ = sup_{⟨ψ|ψ⟩=1} ‖A|ψ⟩‖` is the operator norm (p. 20, after Eq. (1.74)).

Formulas checked against rendered PDF pages on 2026-10-28 (LL pp. 19–20).

## Model (each point is a reading choice listed in `ITEM.md`)

* Matrices over `ℂ` indexed by a finite type `ι`, as in item `HYBRID`: LL's `ℂ^{N×N}` is
  `ι = Fin N`.
* `‖·‖` is Mathlib's L2 operator norm on matrices (`Matrix.instL2OpNormedAddCommGroup`, opened by
  `open scoped Matrix.Norms.L2Operator`), the only norm on `Matrix` in scope here. Derivatives
  and integrals of matrix-valued functions use the same normed space; its topology is the
  entrywise one.
* Time runs over an interval `[0, T]`. The equations (1.69) hold at every `t ∈ [0, T]`, with
  derivatives taken within `[0, T]` (one-sided at the endpoints), and the conclusions hold at
  every `t ∈ [0, T]`.
* `H` does not depend on time; `B` does. `U` is any solution of `i∂ₜU = HU`, `U(0) = I`, as in
  LL; it is not defined as `e^{−iHt}`.
* `B` is integrable on `[0, T]` (LL: "an arbitrary matrix").
* `V` is the source's `Ũ` (a Lean name cannot carry the tilde), as in item `HYBRID`.
-/

namespace QCertBench.DUHAMEL

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- `SolvesOn T H F X`: on `[0, T]`, `X` solves `i ∂ₜX(t) = H X(t) + F(t)`. That is, at every
`t ∈ [0, T]`, `X` has derivative `−i (H X(t) + F(t))` within `[0, T]` (one-sided at the
endpoints). LL's (1.69) is `SolvesOn T H 0 U` and `SolvesOn T H B Ũ`. -/
def SolvesOn {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ℝ) (H : Matrix ι ι ℂ)
    (F X : ℝ → Matrix ι ι ℂ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt X (-(Complex.I • (H * X t + F t))) (Set.Icc 0 T) t

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **LL Proposition 1.13** (Eqs. (1.69)–(1.71)): if `i∂ₜU = HU` and `i∂ₜŨ = HŨ + B(t)` on
`[0, T]`, with `U(0) = Ũ(0) = I`, `H` Hermitian and `B` integrable on `[0, T]`, then for every
`t ∈ [0, T]`, `Ũ(t) = U(t) − i ∫₀ᵗ U(t − s) B(s) ds` and `‖Ũ(t) − U(t)‖ ≤ ∫₀ᵗ ‖B(s)‖ ds`. -/
def Prop113 : Prop :=
  ∀ (H : Matrix ι ι ℂ) (U V B : ℝ → Matrix ι ι ℂ) (T : ℝ),
    H.IsHermitian →
    SolvesOn T H 0 U → SolvesOn T H B V → U 0 = 1 → V 0 = 1 →
    IntervalIntegrable B volume 0 T →
    ∀ t ∈ Set.Icc 0 T,
      V t = U t - Complex.I • ∫ s in 0..t, U (t - s) * B s ∧
      ‖V t - U t‖ ≤ ∫ s in 0..t, ‖B s‖

/-- The statement of item `DUHAMEL`: LL Proposition 1.13, Eqs. (1.69)–(1.71). -/
def Statement : Prop :=
  Prop113 ι

end QCertBench.DUHAMEL
