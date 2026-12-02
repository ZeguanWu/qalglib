import QCertBench.CIRCUIT.Model

/-!
# EXACTUNIV: rotations, two-level matrices and the universal gate set (definitions)

Item `EXACTUNIV` (`items/EXACTUNIV/ITEM.md`), library block `exactuniv` (the first target of the
MCALC family). This file only defines. `QCertBench.EXACTUNIV.Statement` states the item's claims
about these definitions, and every definition below is part of the frozen statement.

## Source

M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
edition (library source `NC`): §4.2, Eqs. (4.4)–(4.6), book p. 174; Theorem 4.1 and Corollary 4.2,
pp. 175–176; §4.3, Figs. 4.5–4.6, pp. 180–181; §4.5.1–4.5.2, pp. 189–193. Book page + 28 = PDF
page. Formulas checked on rendered pages on 2026-11-12 (book pp. 174–176, 180–185, 189–193).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Rotations** (NC Eqs. (4.4)–(4.6)): `R_x(θ) = e^{-iθX/2}` and `R_z(θ) = e^{-iθZ/2}` as their
  printed `2 × 2` matrices (`rxMat`, `rzMat`); `R_y(θ)` is CIRCUIT's `ryMat`, which matches NC
  Eq. (4.5) on the rendered page.
* **Two-level matrices** (NC §4.5.1: "unitary matrices which act non-trivially only on two-or-fewer
  vector components"): `IsTwoLevel V` says that some indices `i, j` (possibly equal) carry all of
  `V`'s non-trivial action: every entry in a row or a column outside `{i, j}` is that of the
  identity.
* **The gate set** (NC §4.5.2: "single qubit and CNOT gates"): circuits in CIRCUIT's model over the
  alphabet `UnivGate`, whose one-qubit symbols are CIRCUIT's phase gate `R_φ = diag(1, e^{iφ})` and
  rotation `R_y(θ)`, and whose two-qubit symbol is CIRCUIT's `CNOT`; each symbol means its CIRCUIT
  gate (`univMat`). Every symbol is a one-qubit gate or `CNOT`, so a circuit over `UnivGate` is a
  circuit of single qubit and CNOT gates.
-/

namespace QCertBench.EXACTUNIV

open Matrix QCertBench.CIRCUIT

noncomputable section

/-! ## Rotations (NC §4.2) -/

/-- **`R_x(θ) = e^{-iθX/2} = [[cos(θ/2), -i sin(θ/2)], [-i sin(θ/2), cos(θ/2)]]`** (NC Eq. (4.4),
book p. 174). -/
def rxMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -Complex.I * (Real.sin (θ / 2) : ℂ);
    -Complex.I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- **`R_z(θ) = e^{-iθZ/2} = diag(e^{-iθ/2}, e^{iθ/2})`** (NC Eq. (4.6), book p. 174). -/
def rzMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I), 0;
    0, Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)]

/-! ## Two-level matrices (NC §4.5.1) -/

/-- **A two-level matrix** (NC §4.5.1, book p. 189): `V` "acts non-trivially only on two-or-fewer
vector components": for some indices `i, j` (possibly equal), every entry `V k l` with `k` or `l`
outside `{i, j}` equals the identity's. -/
def IsTwoLevel {ι : Type*} [DecidableEq ι] (V : Matrix ι ι ℂ) : Prop :=
  ∃ i j : ι, ∀ k l : ι, (k ≠ i ∧ k ≠ j) ∨ (l ≠ i ∧ l ≠ j) → V k l = (1 : Matrix ι ι ℂ) k l

/-! ## Single qubit and CNOT gates (NC §4.5.2) -/

/-- The gate symbols of the universality construction: CIRCUIT's phase gate `R_φ` and rotation
`R_y(θ)` (one-qubit), and `CNOT` (two-qubit, control on its first wire). -/
inductive UnivGate : ℕ → Type
  /-- The phase gate `R_φ = diag(1, e^{iφ})`. -/
  | phase (φ : ℝ) : UnivGate 1
  /-- The rotation `R_y(θ)`. -/
  | Ry (θ : ℝ) : UnivGate 1
  /-- `CNOT`. -/
  | CNOT : UnivGate 2

/-- Each symbol as CIRCUIT's gate. -/
def UnivGate.toGate : {k : ℕ} → UnivGate k → Gate k
  | _, .phase φ => Gate.phase φ
  | _, .Ry θ => Gate.Ry θ
  | _, .CNOT => Gate.CNOT

/-- The matrix of a symbol: CIRCUIT's `Gate.mat` of its gate. -/
def univMat (k : ℕ) (g : UnivGate k) : Op k :=
  g.toGate.mat

end

end QCertBench.EXACTUNIV
