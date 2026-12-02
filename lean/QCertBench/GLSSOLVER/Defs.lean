import QCertBench.PINVSTATE.Defs
import QCertBench.BLOCKENC.Model

/-!
# GLSSOLVER: generalized least squares (definitions, frozen)

Item `GLSSOLVER` (`items/GLSSOLVER/ITEM.md`), library block `glssolver` (family LSQ). This file only
defines; the item claims no theorem (scope option B, decided by the coordinating session on
2026-11-15).
* Theorem 36's proof rests on Corollary 31, which items VTQLSA (option A) and PINVSTATE (option B+)
  do not claim, and on the cited Lemma 47 (issues GLSSOLVER-1 to -10 in `ITEM.md`).
* Corollary 37 has no proof; Corollary 38's proof is Lemma 9 (item MATPOWER) and Theorem 36.

`QCertBench.GLSSOLVER.Sanity` checks the definitions; its lemmas are not claims of the item.

## Source

S. Chakraborty, A. Gilyén, S. Jeffery, arXiv:1804.01973v2 (`CGJ`; SHA-256 `027b35ba…b634f2`):
* p. 40, §5.1: the least-squares problems. "`β⃗ = (XᵀX)⁻¹Xᵀy⃗`" (assuming `XᵀX` is invertible);
  (20)–(21), "`β⃗ = (XᵀWX)⁻¹XᵀWy⃗`" for the diagonal `W` with the positive weights `wᵢ`; (22) and
  "`β⃗ = (XᵀΩ⁻¹X)⁻¹XᵀΩ⁻¹y⃗`" ("As long as `XᵀΩ⁻¹X` is invertible"). A quantum WLS (GLS) solver
  "outputs a quantum state `(XᵀWX)⁻¹XᵀW|y⟩/‖(XᵀWX)⁻¹XᵀW|y⟩‖`" (with `Ω⁻¹` for `W`) "up to some
  specified error `ε`".
* p. 41, §5.1.1: "`SS^W_res = ‖(I − Π_col(A))√W y⃗‖²`" with `A = √W X`, and its normalized form
  "`\bar{SS}^W_res = ‖(I − Π_col(A))√W y⃗‖²/‖√W y⃗‖² = … = 1 − ‖Π_col(A)|b⟩‖²`".
* p. 42, Theorem 36: "Suppose that we have a unitary `U_y` preparing a quantum state proportional
  to `y⃗` in complexity `T_y`. Suppose `X ∈ ℝ^{M×N}`, `Ω ∈ ℝ^{M×M}` are such that `‖X‖ ≤ 1`,
  `‖Ω‖ ≤ 1` and `Ω ≻ 0` is positive definite. Suppose that we have access to `U_X` that is an
  `(α_X, a_X, 0)`-block-encoding of `X` which has complexity `T_X ≥ a_X`, and similarly we have
  access `U_Ω` that is an `(α_Ω, a_Ω, 0)`-block-encoding of `Ω^{−1/2}` which has complexity
  `T_Ω ≥ a_Ω`. Let `A := Ω^{−1/2}X`, and suppose we have the following upper bounds: `‖A⁺‖ ≤ κ_A`,
  `‖Ω⁻¹‖ ≤ κ_Ω`, and `\bar{SS}^Ω_res ≤ η`." Its proof's target: "`(XᵀΩ⁻¹X)⁻¹XᵀΩ⁻¹|y⟩ =
  (Ω^{−1/2}X)⁺Ω^{−1/2}|y⟩`" and "`|ψ⟩ := Ω^{−1/2}|y⃗⟩/‖Ω^{−1/2}y⃗‖`", "a quantum state
  proportional to `A⁺|ψ⟩`".
* p. 15: a block-encoding of an `M × N` matrix pads it with zero entries to `2^s × 2^s`.

## Representation (reading choices R2–R8 in `ITEM.md`)

* **Real data in `ℂ` (R3, owner look).** `X`, `Ω` and `y⃗` are real, as printed. Their images
  `cplx X`, `cplx Ω` and `cvec y` in `ℂ` carry the operator norms (the L2 operator norm), `Ω⁻¹`,
  `Ω^{−1/2}`, the pseudoinverse (item PINVSTATE's `pinv`), the column projector (`colProj`) and the
  states. `Ω ≻ 0` is stated for the real `Ω`, as printed.
* **The pseudoinverse in the solutions (R2, owner look).** p. 40 writes `(XᵀΩ⁻¹X)⁻¹` under the
  assumption that `XᵀΩ⁻¹X` is invertible; Theorem 36 does not assume it. The solutions use `⁺`
  (`pinv`), which is the inverse when it exists (`Sanity.glsSol_eq_inv`).
* **`Ω^{−1/2}`** is the continuous functional calculus of `x ↦ x^{−1/2}`, as item MATPOWER's `hpow`.
* **`\bar{SS}^Ω_res` (R5, owner look)** is p. 41's normalized `\bar{SS}^W_res` with `√W` read as
  `Ω^{−1/2}` and `A = Ω^{−1/2}X`.
* **Theorem 36's hypotheses** are `GLSData` (the matrices and the bounds) and `GLSAccess` (the
  unitaries, with the padding of p. 15). The complexities `T_y`, `T_X ≥ a_X`, `T_Ω ≥ a_Ω` are costs
  of implementations; no algorithm is defined here, so they are not modelled (R7).
-/

namespace QCertBench.GLSSOLVER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.PINVSTATE
open scoped Matrix.Norms.L2Operator

variable {M N : ℕ}

/-- A real matrix as a complex matrix (R3). -/
def cplx {m n : Type*} (X : Matrix m n ℝ) : Matrix m n ℂ :=
  X.map fun r : ℝ => (r : ℂ)

/-- A real vector `y⃗ ∈ ℝ^M` as a vector of `ℂ^M` (R3). -/
def cvec (y : Fin M → ℝ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun i => (y i : ℂ)

/-- `v/‖v‖`, in the form of item PINVSTATE's `pinvState`. -/
noncomputable def normalize {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  ((‖v‖ : ℂ))⁻¹ • v

/-- **`Ω^{−1/2}`** (CGJ p. 42), by the continuous functional calculus of `x ↦ x^{−1/2}`, as item
MATPOWER's `hpow`. -/
noncomputable def invSqrt (Ω : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) Ω

/-- **`A := Ω^{−1/2}X`** (CGJ p. 42, Theorem 36). -/
noncomputable def glsA (X : Matrix (Fin M) (Fin N) ℝ) (Ω : Matrix (Fin M) (Fin M) ℝ) :
    Matrix (Fin M) (Fin N) ℂ :=
  invSqrt (cplx Ω) * cplx X

/-- **The GLS solution** `β⃗ = (XᵀΩ⁻¹X)⁺XᵀΩ⁻¹y⃗` (CGJ p. 40, with `⁺` for p. 40's `⁻¹`, R2). -/
noncomputable def glsSol (X : Matrix (Fin M) (Fin N) ℝ) (Ω : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) : EuclideanSpace ℂ (Fin N) :=
  toEuclideanLin (pinv ((cplx X)ᵀ * (cplx Ω)⁻¹ * cplx X) * (cplx X)ᵀ * (cplx Ω)⁻¹) (cvec y)

/-- **The WLS solution** `β⃗ = (XᵀWX)⁺XᵀWy⃗` of (20)–(21) (CGJ p. 40, `⁺` for `⁻¹`, R2), for the
diagonal `W` with the weights `wᵢ`. -/
noncomputable def wlsSol (X : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ) (y : Fin M → ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  toEuclideanLin (pinv ((cplx X)ᵀ * cplx (diagonal w) * cplx X) * (cplx X)ᵀ * cplx (diagonal w))
    (cvec y)

/-- **The OLS solution** `β⃗ = (XᵀX)⁺Xᵀy⃗` (CGJ p. 40, `⁺` for `⁻¹`, R2). -/
noncomputable def olsSol (X : Matrix (Fin M) (Fin N) ℝ) (y : Fin M → ℝ) : EuclideanSpace ℂ (Fin N) :=
  toEuclideanLin (pinv ((cplx X)ᵀ * cplx X) * (cplx X)ᵀ) (cvec y)

/-- **A quantum GLS solver's target** `β⃗/‖β⃗‖` (CGJ p. 40, "`(XᵀΩ⁻¹X)⁻¹XᵀΩ⁻¹|y⟩/‖…‖`"). -/
noncomputable def glsState (X : Matrix (Fin M) (Fin N) ℝ) (Ω : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) : EuclideanSpace ℂ (Fin N) :=
  normalize (glsSol X Ω y)

/-- **A quantum WLS solver's target** `β⃗/‖β⃗‖` (CGJ p. 40, "`(XᵀWX)⁻¹XᵀW|y⟩/‖…‖`"). -/
noncomputable def wlsState (X : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ) (y : Fin M → ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  normalize (wlsSol X w y)

/-- **The proof's input state** `|ψ⟩ := Ω^{−1/2}|y⃗⟩/‖Ω^{−1/2}y⃗‖` (CGJ p. 42). -/
noncomputable def glsPsi (Ω : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) : EuclideanSpace ℂ (Fin M) :=
  normalize (toEuclideanLin (invSqrt (cplx Ω)) (cvec y))

/-- **The proof's target** `A⁺|ψ⟩/‖A⁺|ψ⟩‖` (CGJ p. 43, "a quantum state proportional to
`A⁺|ψ⟩`"), item PINVSTATE's `pinvState`. CGJ assert that it is `glsState` (issue GLSSOLVER-1); this
file does not. -/
noncomputable def proofTarget (X : Matrix (Fin M) (Fin N) ℝ) (Ω : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) : EuclideanSpace ℂ (Fin N) :=
  pinvState (glsA X Ω) (glsPsi Ω y)

/-- **The sum of squared residuals** `‖(I − Π_col(A))v‖²` (CGJ p. 41, `SS^W_res` with
`v = √W y⃗`). -/
noncomputable def ssRes {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ m) : ℝ :=
  ‖toEuclideanLin (1 - colProj A) v‖ ^ 2

/-- **Its normalized form** `‖(I − Π_col(A))v‖²/‖v‖²` (CGJ p. 41, `\bar{SS}^W_res`). -/
noncomputable def ssResNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ m) : ℝ :=
  ssRes A v / ‖v‖ ^ 2

/-- **`\bar{SS}^W_res`** (CGJ p. 41): `A = √W X` and `v = √W y⃗`, for the diagonal `W` with the
weights `wᵢ`. -/
noncomputable def ssResW (X : Matrix (Fin M) (Fin N) ℝ) (w : Fin M → ℝ) (y : Fin M → ℝ) : ℝ :=
  ssResNorm (cplx (diagonal fun i => √(w i)) * cplx X) (cvec fun i => √(w i) * y i)

/-- **`\bar{SS}^Ω_res`** (Theorem 36; R5): p. 41's `\bar{SS}^W_res` with `√W` read as `Ω^{−1/2}`,
so `A = Ω^{−1/2}X` and `v = Ω^{−1/2}y⃗`. -/
noncomputable def ssResΩ (X : Matrix (Fin M) (Fin N) ℝ) (Ω : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) : ℝ :=
  ssResNorm (glsA X Ω) (toEuclideanLin (invSqrt (cplx Ω)) (cvec y))

/-- A vector of `ℂ^M` padded with zero entries to an `s`-qubit state (CGJ p. 15), as item BLOCKENC's
`pad`: entry `x` is `v_{toNat x}` when `toNat x < M`, and `0` otherwise. -/
def padVec (s : ℕ) (v : EuclideanSpace ℂ (Fin M)) : State s :=
  WithLp.toLp 2 fun x => if h : toNat x < M then v ⟨toNat x, h⟩ else 0

/-- **Theorem 36's hypotheses on the data** (CGJ p. 42), as printed: `‖X‖ ≤ 1`, `‖Ω‖ ≤ 1`, `Ω ≻ 0`,
`‖A⁺‖ ≤ κ_A`, `‖Ω⁻¹‖ ≤ κ_Ω` and `\bar{SS}^Ω_res ≤ η`. Neither `rank X = N` nor a normalization of
`A` is assumed (R6). -/
def GLSData (κA κΩ η : ℝ) (X : Matrix (Fin M) (Fin N) ℝ) (Ω : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) : Prop :=
  ‖cplx X‖ ≤ 1 ∧ ‖cplx Ω‖ ≤ 1 ∧ Ω.PosDef ∧ ‖pinv (glsA X Ω)‖ ≤ κA ∧ ‖(cplx Ω)⁻¹‖ ≤ κΩ ∧
    ssResΩ X Ω y ≤ η

/-- **Theorem 36's access hypotheses** (CGJ p. 42), on `s` qubits with `M, N ≤ 2^s` (p. 15): `U_y`
is a unitary with `U_y|0⟩` proportional to `y⃗`; `U_X` is an `(α_X, a_X, 0)`-block-encoding of `X`
and `U_Ω` an `(α_Ω, a_Ω, 0)`-block-encoding of `Ω^{−1/2}` (item BLOCKENC's `IsBlockEncoding` of the
padded matrices). The complexities are not modelled (R7). -/
def GLSAccess (s aX aΩ : ℕ) (αX αΩ : ℝ) (X : Matrix (Fin M) (Fin N) ℝ)
    (Ω : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (Uy : Op s) (UX : Op (aX + s))
    (UΩ : Op (aΩ + s)) : Prop :=
  M ≤ 2 ^ s ∧ N ≤ 2 ^ s ∧ Uy ∈ unitaryGroup (Qubits s) ℂ ∧
    (∃ c : ℂ, act Uy (ket 0) = c • padVec s (cvec y)) ∧
    IsBlockEncoding αX aX 0 (pad s (cplx X)) UX ∧
    IsBlockEncoding αΩ aΩ 0 (pad s (invSqrt (cplx Ω))) UΩ

/-- **All of Theorem 36's hypotheses** (CGJ p. 42). -/
def Theorem36Hyp (s aX aΩ : ℕ) (αX αΩ κA κΩ η : ℝ) (X : Matrix (Fin M) (Fin N) ℝ)
    (Ω : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) (Uy : Op s) (UX : Op (aX + s))
    (UΩ : Op (aΩ + s)) : Prop :=
  GLSData κA κΩ η X Ω y ∧ GLSAccess s aX aΩ αX αΩ X Ω y Uy UX UΩ

end QCertBench.GLSSOLVER
