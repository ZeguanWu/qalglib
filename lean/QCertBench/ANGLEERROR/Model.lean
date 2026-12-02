import QCertBench.KITAEVMBQC.Model

/-!
# ANGLEERROR: measurement-angle errors in the `N = 2` Kitaev pattern (definitions)

Item `ANGLEERROR` (`items/ANGLEERROR/ITEM.md`), library block `angleerror` (family MBSIM, optional
target). This file only defines; `QCertBench.ANGLEERROR.Statement` states the claims.

## Source

S. Lee, J. Qin, R. Raussendorf, E. Sela, V. W. Scarola, *Measurement-based time evolution for
quantum simulation of fermionic systems*, arXiv:2110.14642v2 (library source `LQRSS22`):
Supplemental Material §VI, Eqs. (S98)–(S105) (SM pp. 15–16, PDF pp. 22–23; SM page `k` is PDF page
`k + 7`); main text §V, Eq. (8) (p. 4) for the context. Formulas checked against 300-dpi renders of
PDF pp. 22 and 14 (Fig. S3(a)) on 2026-11-16.

## Model (each point is a reading choice listed in `ITEM.md`)

* **The pattern** is item KITAEVMBQC's: Fig. S3(a) (`kSites`, `kGate`), its `M`-step ladder
  (`ladder`, `ladderGate`), the outcome sums (S39)–(S43) with the incoming byproduct, and the
  byproducts `uSigma`, `stepOut`, `kExps`. Only the measured angles change.
* **The errors** (S98)–(S99): an error `ε_θ` is added inside each Euler-decomposed leg angle and each
  `φ̄_j`, `ψ̄_j^{−1} = −P(α + ε)`, `ψ̄_j^{−2} = −P(β + ε)`, `φ̄_j = −P(2g_μφ_M + γ + ε)`,
  `ψ̄_j^1 = P(α + ε)`, `ψ̄_j^2 = P(β + ε)`, `ψ̄_j^3 = P(γ + ε)`, with the signs `P` of item KITAEVMBQC
  (the sums do not change). The `R_zz` centre `φ̄_{1,2}`, the `σ_x` measurements and the inputs and
  outputs are exact ("no error is invoked by Pauli-`x` measurements … and quantum state tomography of
  input and output qubits"). The errors are twelve real numbers (`Errs`), one per symbol and qubit
  `j`, the same in every Trotter step (the `M`-th power of (S100)).
* **The error unitaries** (S101)–(S102): `U_ε` and `Ũ_ε` with item CIRCUIT's `ryMat` and item
  EXACTUNIV's `rxMat`, `rzMat` on the wires of the logical qubits (item JORDANWIGNER's `onWire`),
  qubit `j` the wire `j − 1`, in the printed order.
* **The realized step** of (S100) is `Ũ_ε† U_g U_ε` (`errStep`), with item KITAEVMBQC's `trotterStep`
  for `U_g` (equal to (S32) by its claim `MBQCForm`).
* **Eigenbases** (S104): an orthonormal basis `u` of the two-qubit register with
  `U|u_j⟩ = e^{−iϑ_j}|u_j⟩` (`IsPhaseBasis`); the eigenbasis of the realized Trotter step `U_g`, not of
  `H_K` (issue MBS-7 (ii)).
* **The symmetric protocol** (SM p. 15): the errors of the three unfilled symbols `ψ̄_j^3, ψ̄_j^2, ψ̄_j^1`
  equal those of the three filled symbols `φ̄_j, ψ̄_j^{−2}, ψ̄_j^{−1}` of the same qubit `j`
  (`SymmetricProtocol`).
-/

namespace QCertBench.ANGLEERROR

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN
  QCertBench.KITAEVMBQC
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

/-! ## The errors (S98)–(S99) -/

/-- **The measurement-angle errors** `ε_θ` of Eqs. (S98)–(S99), for each logical qubit `j = q + 1`:
on the first leg `ε_{ψ̄_j^{−1}}`, `ε_{ψ̄_j^{−2}}`, `ε_{φ̄_j}` (the filled symbols of Fig. S3(a)), on the
second leg `ε_{ψ̄_j^3}`, `ε_{ψ̄_j^2}`, `ε_{ψ̄_j^1}` (the unfilled symbols). -/
@[ext]
structure Errs where
  /-- `ε_{ψ̄_j^{−1}}`. -/
  psiM1 : Fin 2 → ℝ
  /-- `ε_{ψ̄_j^{−2}}`. -/
  psiM2 : Fin 2 → ℝ
  /-- `ε_{φ̄_j}`. -/
  phi : Fin 2 → ℝ
  /-- `ε_{ψ̄_j^3}`. -/
  psi3 : Fin 2 → ℝ
  /-- `ε_{ψ̄_j^2}`. -/
  psi2 : Fin 2 → ℝ
  /-- `ε_{ψ̄_j^1}`. -/
  psi1 : Fin 2 → ℝ

/-- No error. -/
instance : Zero Errs :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- **The error-prone measurement angles** (Eqs. (S98)–(S99)) at the boxes with symbols of Fig. S3(a),
in the step's coordinates, with `φ = φ_M`, `g = g_μ`: item KITAEVMBQC's `kAngle` with the error added
inside each leg angle, `ψ̄^{−1} = −P(α + ε)`, `ψ̄^{−2} = −P(β + ε)`, `φ̄_j = −P(2gφ + γ + ε)` on the first
legs, `ψ̄^3 = P(γ + ε)`, `ψ̄^2 = P(β + ε)`, `ψ̄^1 = P(α + ε)` on the second legs, each `P` the sign of its
sum (S39)–(S43); `φ̄_{1,2} = 2Pφ` at `(6,2)` without error. (`0` at the other sites, which are measured
along `x̂`.) -/
def eAngle (φ g : ℝ) (ε : Errs) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) : ℝ :=
  -- qubit 1: first leg on row 1, second leg on row 3
  if p = sq 2 1 then -(psign (sPsiM1 e s 0) * (αE + ε.psiM1 0))
  else if p = sq 3 1 then -(psign (sPsiM2 e s 0) * (βE + ε.psiM2 0))
  else if p = sq 4 1 then -(psign (sPhi e s 0) * (2 * g * φ + γE + ε.phi 0))
  else if p = sq 10 3 then psign (sPsi3 e s 0) * (γE + ε.psi3 0)
  else if p = sq 11 3 then psign (sPsi2 e s 0) * (βE + ε.psi2 0)
  else if p = sq 12 3 then psign (sPsi1 e s 0) * (αE + ε.psi1 0)
  -- qubit 2: first leg on row 3, second leg on row 1
  else if p = sq 2 3 then -(psign (sPsiM1 e s 1) * (αE + ε.psiM1 1))
  else if p = sq 3 3 then -(psign (sPsiM2 e s 1) * (βE + ε.psiM2 1))
  else if p = sq 4 3 then -(psign (sPhi e s 1) * (2 * g * φ + γE + ε.phi 1))
  else if p = sq 10 1 then psign (sPsi3 e s 1) * (γE + ε.psi3 1)
  else if p = sq 11 1 then psign (sPsi2 e s 1) * (βE + ε.psi2 1)
  else if p = sq 12 1 then psign (sPsi1 e s 1) * (αE + ε.psi1 1)
  -- the R_zz centre, exact
  else if p = sq 6 2 then 2 * psign (sPhi12 e s) * φ
  else 0

/-- **The error-prone measurement directions of Fig. S3(a)**: `𝓑(eAngle …)` (item CLUSTERGATES'
`xyDir`) at the boxes with symbols, `x̂` elsewhere (exact `σ_x` measurements). -/
def eDir (φ g : ℝ) (ε : Errs) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) :
    EuclideanSpace ℝ (Fin 3) :=
  if p ∈ kSymbols then xyDir (eAngle φ g ε e s p) else xDir

/-- **The error-prone directions of the `M`-step pattern** on the branch `s`: item KITAEVMBQC's
`ladderDir` with `eDir` in place of `kDir`, the same errors in every step. -/
def eLadderDir (φ g : ℝ) (ε : Errs) (s : Site 2 → Fin 2) (a : Site 2) :
    EuclideanSpace ℝ (Fin 3) :=
  eDir φ g ε (kExps s (stepIdx a)) (fun p => s (stepMap (stepIdx a) p)) (stepUnmap (stepIdx a) a)

/-! ## The error unitaries (S101)–(S102) and the realized step (S100) -/

/-- **Eq. (S101)**: `U_ε = R_z^{(1)}(−ε_{φ̄_1}) R_y^{(1)}(−ε_{ψ̄_1^{−2}}) R_x^{(1)}(ε_{ψ̄_1^{−1}})
R_z^{(2)}(−ε_{φ̄_2}) R_y^{(2)}(−ε_{ψ̄_2^{−2}}) R_x^{(2)}(ε_{ψ̄_2^{−1}})`. -/
def uEps (ε : Errs) : Op 2 :=
  onWire 0 (rzMat (-ε.phi 0)) * onWire 0 (ryMat (-ε.psiM2 0)) * onWire 0 (rxMat (ε.psiM1 0)) *
    onWire 1 (rzMat (-ε.phi 1)) * onWire 1 (ryMat (-ε.psiM2 1)) * onWire 1 (rxMat (ε.psiM1 1))

/-- **Eq. (S102)**: `Ũ_ε = R_z^{(1)}(−ε_{ψ̄_1^3}) R_y^{(1)}(−ε_{ψ̄_1^2}) R_x^{(1)}(ε_{ψ̄_1^1})
R_z^{(2)}(−ε_{ψ̄_2^3}) R_y^{(2)}(−ε_{ψ̄_2^2}) R_x^{(2)}(ε_{ψ̄_2^1})`. -/
def uTilde (ε : Errs) : Op 2 :=
  onWire 0 (rzMat (-ε.psi3 0)) * onWire 0 (ryMat (-ε.psi2 0)) * onWire 0 (rxMat (ε.psi1 0)) *
    onWire 1 (rzMat (-ε.psi3 1)) * onWire 1 (ryMat (-ε.psi2 1)) * onWire 1 (rxMat (ε.psi1 1))

/-- **The error-prone Trotter step** of Eq. (S100): `Ũ_ε† U_g U_ε`, with `U_g` item KITAEVMBQC's
`trotterStep 2 w μ t M` (Eq. (S32) by its claim `MBQCForm`). -/
def errStep (w μ t : ℝ) (M : ℕ) (ε : Errs) : Op 2 :=
  (uTilde ε)ᴴ * trotterStep 2 w μ t M * uEps ε

/-! ## Eigenbases and the symmetric protocol -/

/-- **An orthonormal eigenbasis with eigenphases**: `U|u_j⟩ = e^{−iϑ_j}|u_j⟩` for every `j` (the
spectral representation of (S104), for the operator `U`). -/
def IsPhaseBasis (U : Op 2) (u : OrthonormalBasis (Qubits 2) ℂ (State 2)) (ϑ : Qubits 2 → ℝ) :
    Prop :=
  ∀ j, act U (u j) = Complex.exp (-((ϑ j : ℂ) * Complex.I)) • u j

/-- **The symmetric measurement protocol** (SM p. 15): "errors in any of the first three filled
symbols in Figure S3(a) should match the errors in the next three unfilled symbols in the reverse
order", read for each qubit `j` as in (S101)–(S102): `ε_{ψ̄_j^1} = ε_{ψ̄_j^{−1}}`,
`ε_{ψ̄_j^2} = ε_{ψ̄_j^{−2}}`, `ε_{ψ̄_j^3} = ε_{φ̄_j}`. -/
def SymmetricProtocol (ε : Errs) : Prop :=
  ε.psi1 = ε.psiM1 ∧ ε.psi2 = ε.psiM2 ∧ ε.psi3 = ε.phi

end

end QCertBench.ANGLEERROR
