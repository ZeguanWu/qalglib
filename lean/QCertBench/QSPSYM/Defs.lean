import QCertBench.QSPCHAR.Statement

/-!
# QSPSYM: definitions (symmetric quantum signal processing)

Item `QSPSYM` (`items/QSPSYM/ITEM.md`), library block `qspsym`. Definitions only; the claims are in
`QCertBench.QSPSYM.Statement`.

Source: Y. Dong, L. Lin, Y. Tong, *Ground state preparation and energy estimation on early
fault-tolerant quantum computers via quantum eigenvalue transformation of unitary matrices*,
arXiv:2204.05955v2 (library source `DLT22`), Appendix B, PDF pp. 26–27.

* (B1) `W(x) = e^{i arccos(x) X} = [[x, i√(1−x²)], [i√(1−x²), x]]`: item QSPCHAR's `W`.
* (B2) `e^{iφ₀Z} ∏_{j=1}^d [W(x) e^{iφⱼZ}]`: item QSPCHAR's `qspProd` (the product of GSLW's (3),
  with `j = 1` on the left), with `e^{iφZ}` QSPCHAR's `phase φ`.
* (B3) `W_z(x) = e^{i arccos(x) Z} = diag(e^{i arccos(x)}, e^{−i arccos(x)})`: `Wz`.
* (B4) `U_{Φ_z}(x) = e^{iφ₀X} W_z^*(x) e^{iφ₁X} W_z(x) e^{iφ₂X} ⋯ e^{iφ₂X} W_z^*(x) e^{iφ₁X} W_z(x)
  e^{iφ₀X}`: `uzProd`, with the `j`-th signal factor `W_z^*` for odd `j` and `W_z` for even `j`
  (`W_z^*` is the entrywise complex conjugate, `WzConj`).
* (B5)–(B6): the Hadamard matrix `H = [[1, 1], [1, −1]]/√2` (`hadamard`).
-/

namespace QCertBench.QSPSYM

open Polynomial Complex Set QCertBench.QSPCHAR

noncomputable section

/-- Symmetric phase factors `Φ = (φ₀, φ₁, …, φ₁, φ₀)`: `φ_{d−j} = φ_j` for every `j`. -/
def IsSymmetric {d : ℕ} (Φ : Fin (d + 1) → ℝ) : Prop :=
  ∀ j : Fin (d + 1), Φ (Fin.rev j) = Φ j

/-- The right-hand side of (B2):
`[[F(x) + iG(x), iQ(x)√(1−x²)], [iQ(x)√(1−x²), F(x) − iG(x)]]`. -/
def symMat (F G Q : ℝ[X]) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((F.eval x : ℝ) : ℂ) + I * ((G.eval x : ℝ) : ℂ), I * ((Q.eval x : ℝ) : ℂ) * (√(1 - x ^ 2) : ℝ);
    I * ((Q.eval x : ℝ) : ℂ) * (√(1 - x ^ 2) : ℝ), ((F.eval x : ℝ) : ℂ) - I * ((G.eval x : ℝ) : ℂ)]

/-- (B3): `W_z(x) = e^{i arccos(x) Z}`. -/
def Wz (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp ((Real.arccos x : ℂ) * I), 0; 0, exp (-((Real.arccos x : ℂ) * I))]

/-- `W_z^*(x)`: the entrywise complex conjugate of `W_z(x)`. -/
def WzConj (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Wz x).map (starRingEnd ℂ)

/-- `e^{iφX} = [[cos φ, i sin φ], [i sin φ, cos φ]]`. -/
def xRot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos φ : ℂ), I * (Real.sin φ : ℂ); I * (Real.sin φ : ℂ), (Real.cos φ : ℂ)]

/-- The `j`-th signal factor of (B4), `j = 1, …, d`: `W_z^*(x)` for odd `j`, `W_z(x)` for even `j`. -/
def uzFactor (j : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if Odd j then WzConj x else Wz x

/-- (B4): `U_{Φ_z}(x) = e^{iφ₀X} ∏_{j=1}^d [V_j(x) e^{iφⱼX}]`, with `V_j = W_z^*` for odd `j` and
`V_j = W_z` for even `j`, and `j = 1` on the left. -/
def uzProd {d : ℕ} (Φ : Fin (d + 1) → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  xRot (Φ 0) * (List.ofFn fun j : Fin d => uzFactor (j.val + 1) x * xRot (Φ j.succ)).prod

/-- The right-hand side of (B4) and (B9):
`[[F(x), −Q(x)√(1−x²) + iG(x)], [Q(x)√(1−x²) + iG(x), F(x)]]`. -/
def zMat (F G Q : ℝ[X]) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((F.eval x : ℝ) : ℂ), -(((Q.eval x : ℝ) : ℂ) * (√(1 - x ^ 2) : ℝ)) + I * ((G.eval x : ℝ) : ℂ);
    ((Q.eval x : ℝ) : ℂ) * (√(1 - x ^ 2) : ℝ) + I * ((G.eval x : ℝ) : ℂ), ((F.eval x : ℝ) : ℂ)]

/-- The Hadamard matrix `H = [[1, 1], [1, −1]]/√2` of (B5)–(B7). -/
def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ))⁻¹ • !![1, 1; 1, -1]

/-- The phase shift of (B7) and (B9): `φ_j − ϕ_j = π/4` at the two ends `j = 0, d` and `π/2`
inside (DLT22's `(2 − δ_{j0})π/4` for `j = 0, …, d/2`, extended symmetrically). -/
def shiftAmt (d : ℕ) (j : Fin (d + 1)) : ℝ :=
  if j.val = 0 ∨ j.val = d then Real.pi / 4 else Real.pi / 2

end

end QCertBench.QSPSYM
