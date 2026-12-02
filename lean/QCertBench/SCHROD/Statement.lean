import QCertBench.SCHROD.Defs

/-!
# SCHROD: Schrödingerisation by the warped phase transformation (statement)

Item `SCHROD` (`items/SCHROD/ITEM.md`), library block `schrod`, the target of family `SCHR`. The
definitions are in `QCertBench.SCHROD.Defs`, whose header records the model. Reused, all accepted:
TROTTER's `expPath`, DUHAMEL's `evol`, DFT's `dft`, HAMSIM's `Sparse.IsRowSparse`, CIRCUIT's
`IsProjMeas`, `prob` and `post`. This file states; it proves nothing. `QCertBench.SCHROD.Main` proves
`statement : Statement`.

## Target

S. Jin, N. Liu, Y. Yu, arXiv:2212.13969v1 (`JLY22`), the Schrödingerisation approach of
Eqs. (3)–(6) and Appendices A–B, with Eq. (16). Formulas checked against rendered pages 3, 6 and 7
on 2026-11-09. `H` is any Hermitian matrix, as in Theorem 3 and Appendix B ("the results hold so
long as `H` is Hermitian").

* `Warped`: Eq. (3) and Eqs. (4), (11): `w = e^{−p}u` has `∂ₜw = H∂ₚw` for `p > 0`.
* `Recover`: Eqs. (12)–(13) for the warped `w`.
* `EvenExtension`: Eq. (14), the evenly extended solution, its initial value, continuity, and the
  equation off the lines `p = −λ_a t`. `BasisFree`: it does not depend on the eigenbasis.
* `Coincide`, `RecoveryRange`, `PSDRecovery`, `Counterexample` (library issue SCHR-3): "The solution
  coincides with the solution of Eq. (11) when `p > 0`" (Appendix A) holds exactly where
  `p + λ_a t ≥ 0` on the components of `u₀`; so for every `p ≥ max(0, −tλ_min)`, for every `p ≥ 0`
  when `H ⪰ 0`, and not for every `p > 0` in general.
* `Fourier`: Eqs. (5), (15): each Fourier mode in `p` obeys `i∂ₜw̃ = ηHw̃`, `w̃(t) = e^{−itηH}w̃(0)`.
* `Discrete`: Eq. (6) and the facts of Appendix B's first paragraph: `H ⊗ D` is Hermitian, the
  evolution is unitary, `‖H ⊗ D‖_max = ‖H‖_max‖D‖_max`, `‖D‖_max = πN/2`, the sparsity of `H` carries
  over, and `‖w(t)‖ = ‖w̃(t)‖`.
* `Projection`: Eq. (16) for the samples of the exact solution at any points `p_k`, projecting onto
  labels with `p_k ≥ max(0, −tλ_min)`: `P̂|w(t)⟩ = (‖u(t)‖‖exp(−p)‖/‖w(t)‖)|exp(−p)⟩|u(t)⟩`, with
  CIRCUIT's Born rule and post-measurement state.

## Not stated (see `ITEM.md`)

* **Theorem 3's complexity** `Õ((‖u(0)‖/‖u(t)‖)st‖H‖_max/ε)` (rule 5; library issue SCHR-1). Its proof
  (Appendix B) sets `N = O(1/ε)` without an error analysis of the discretisation in `p`, applies
  Eq. (16) to the discretised state as if it were exact, and uses approximate ("≈", "∼") quadrature
  steps; it also cites Lemma 2 (Berry–Childs–Kothari), which the library does not have.
* Lemma 2 itself, the amplitude-amplification sentence of Appendix B, and Appendices C–D.
-/

namespace QCertBench.SCHROD

open Matrix MeasureTheory Set
open scoped Kronecker InnerProductSpace ComplexOrder

noncomputable section

/-- **Eqs. (3), (4), (11).** `u(t) = e^{−tH}u₀` solves `∂ₜu = −Hu`, `u(0) = u₀`; for `p > 0` the
warped `w(t, p) = e^{−p}u(t)` has `∂ₚw = −w` and `∂ₜw = H∂ₚw` ("A simple calculation shows",
Appendix A). -/
def Warped (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι), H.IsHermitian →
    heatSol H u₀ 0 = u₀ ∧
    (∀ t : ℝ, HasDerivAt (heatSol H u₀) (-(mv H (heatSol H u₀ t))) t) ∧
    ∀ t p : ℝ, 0 < p →
      HasDerivAt (fun s => warp H u₀ s p) (mv H (-(warp H u₀ t p))) t ∧
      HasDerivAt (fun q => warp H u₀ t q) (-(warp H u₀ t p)) p

/-- **Eqs. (12)–(13).** `u(t) = ∫₀^∞ w(t, p) dp = ∫ χ(p)w(t, p) dp`, and `u(t) = e^{p_*}w(t, p_*)` for
any `p_* > 0`. -/
def Recover (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) (t : ℝ), H.IsHermitian →
    (∫ p in Ioi (0 : ℝ), warp H u₀ t p) = heatSol H u₀ t ∧
    (∫ p, (Ioi (0 : ℝ)).indicator (fun q => warp H u₀ t q) p) = heatSol H u₀ t ∧
    ∀ p : ℝ, 0 < p → ((Real.exp p : ℝ) : ℂ) • warp H u₀ t p = heatSol H u₀ t

/-- **Eq. (14).** The evenly extended solution starts at `e^{−|p|}u₀`, is continuous in `(t, p)`, and
satisfies `∂ₜw = H∂ₚw` at every `(t, p)` off the lines `p + λ_a t = 0`. -/
def EvenExtension (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (u₀ : EuclideanSpace ℂ ι), H.IsHermitian → IsEigenbasis H v lam →
    (∀ p : ℝ, evenSol v lam u₀ 0 p = ((Real.exp (-|p|) : ℝ) : ℂ) • u₀) ∧
    Continuous (fun q : ℝ × ℝ => evenSol v lam u₀ q.1 q.2) ∧
    ∀ t p : ℝ, (∀ a, p + lam a * t ≠ 0) →
      ∃ wp : EuclideanSpace ℂ ι,
        HasDerivAt (fun s => evenSol v lam u₀ s p) (mv H wp) t ∧
        HasDerivAt (fun q => evenSol v lam u₀ t q) wp p

/-- The evenly extended solution does not depend on the choice of eigenbasis. -/
def BasisFree (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (v v' : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam lam' : ι → ℝ)
    (u₀ : EuclideanSpace ℂ ι), IsEigenbasis H v lam → IsEigenbasis H v' lam' →
    evenSol v lam u₀ = evenSol v' lam' u₀

/-- **Appendix A, "The solution coincides with the solution of Eq. (11) when `p > 0`", as it
holds** (library issue SCHR-3): at `(t, p)` the evenly extended solution equals `e^{−p}u(t)` exactly
when `p + λ_a t ≥ 0` for every eigenvector `v_a` on which `u₀` has a component. -/
def Coincide (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (u₀ : EuclideanSpace ℂ ι), H.IsHermitian → IsEigenbasis H v lam → ∀ t p : ℝ,
    (evenSol v lam u₀ t p = warp H u₀ t p ↔ ∀ a, ⟪v a, u₀⟫_ℂ ≠ 0 → 0 ≤ p + lam a * t)

/-- **Eq. (13) for the evenly extended solution, corrected** (SCHR-3): for `t ≥ 0`, any lower
bound `λ_min` of the spectrum and every `p ≥ max(0, −tλ_min)`, `w(t, p) = e^{−p}u(t)`, so
`u(t) = e^{p}w(t, p)`. -/
def RecoveryRange (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (u₀ : EuclideanSpace ℂ ι) (lmin t p : ℝ), H.IsHermitian → IsEigenbasis H v lam →
    (∀ a, lmin ≤ lam a) → 0 ≤ t → max 0 (-(t * lmin)) ≤ p →
    evenSol v lam u₀ t p = warp H u₀ t p ∧
      ((Real.exp p : ℝ) : ℂ) • evenSol v lam u₀ t p = heatSol H u₀ t

/-- **Eq. (13) as printed, for `H ⪰ 0`**: then `u(t) = e^{p}w(t, p)` for every `p ≥ 0` and `t ≥ 0`. -/
def PSDRecovery (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (u₀ : EuclideanSpace ℂ ι) (t p : ℝ), H.PosSemidef → IsEigenbasis H v lam → 0 ≤ t → 0 ≤ p →
    ((Real.exp p : ℝ) : ℂ) • evenSol v lam u₀ t p = heatSol H u₀ t

/-- **Eqs. (5), (15).** Each Fourier mode `η` of the evenly extended solution evolves by the
Schrödinger equation `i∂ₜw̃ = ηHw̃`: `w̃(t, η) = e^{−itηH}w̃(0, η)`. The integrand is integrable, so
`w̃` is a genuine integral. -/
def Fourier (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (u₀ : EuclideanSpace ℂ ι), H.IsHermitian → IsEigenbasis H v lam → ∀ t η : ℝ,
    Integrable (evenSol v lam u₀ t) ∧
    fourierP (evenSol v lam u₀ t) η =
      mv (DUHAMEL.evol (((η : ℝ) : ℂ) • H) t) (fourierP (evenSol v lam u₀ 0) η) ∧
    HasDerivAt (fun s => fourierP (evenSol v lam u₀ s) η)
      (-(Complex.I • mv (((η : ℝ) : ℂ) • H) (fourierP (evenSol v lam u₀ t) η))) t

/-- **Eq. (6) and Appendix B.** `H_total = H ⊗ D` is Hermitian; `w̃(t) = e^{−iH_total t}w̃(0)` solves
`i dw̃/dt = H_total w̃` and keeps its norm; the inverse transform in `p` keeps it too
(`‖w(t)‖ = ‖w̃(t)‖`); `‖H_total‖_max = ‖H‖_max‖D‖_max` with `‖D‖_max = πN/2`; and `H_total` is as
sparse as `H`. -/
def Discrete (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (N : ℕ), H.IsHermitian →
    (Htot H N).IsHermitian ∧
    (∀ (w₀ : EuclideanSpace ℂ (ι × Fin N)) (t : ℝ),
      wTilde H N w₀ 0 = w₀ ∧
      HasDerivAt (wTilde H N w₀) (-(Complex.I • mv (Htot H N) (wTilde H N w₀ t))) t ∧
      ‖wTilde H N w₀ t‖ = ‖w₀‖ ∧
      ‖mv (backP ι N) (wTilde H N w₀ t)‖ = ‖wTilde H N w₀ t‖) ∧
    entryMax (Htot H N) = entryMax H * entryMax (Dmat N) ∧
    (1 ≤ N → entryMax (Dmat N) = Real.pi * N / 2) ∧
    ∀ s : ℕ, Sparse.IsRowSparse s H → Sparse.IsRowSparse s (Htot H N)

/-- **Eq. (16), for the samples of the exact solution** (SCHR-3 range). If every label in `R` has
`p_k ≥ max(0, −tλ_min)`, then `P̂ w = (∑_{k∈R} e^{−p_k}|k⟩) ⊗ u(t)`; `{P̂, 𝟏 − P̂}` is a projective
measurement; on the state `|w(t)⟩`, `P̂|w(t)⟩ = (‖u(t)‖‖exp(−p)‖/‖w(t)‖)|exp(−p)⟩|u(t)⟩`, so the outcome
"`p` in `R`" has probability `(‖u(t)‖‖exp(−p)‖/‖w(t)‖)²`, and after it the state is
`|exp(−p)⟩|u(t)⟩`: the `x` register holds `|u(t)⟩` exactly. -/
def Projection (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (H : Matrix ι ι ℂ)
    (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ) (u₀ : EuclideanSpace ℂ ι)
    (lmin t : ℝ) (pk : K → ℝ) (R : Finset K),
    H.IsHermitian → IsEigenbasis H v lam → (∀ a, lmin ≤ lam a) → 0 ≤ t →
    (∀ k ∈ R, max 0 (-(t * lmin)) ≤ pk k) →
    projP ι R (sampled v lam u₀ t pk) = prodState (expVec pk R) (heatSol H u₀ t) ∧
    CIRCUIT.IsProjMeas (recoverMeas ι R) ∧
    projP ι R (normalize (sampled v lam u₀ t pk)) =
      ((‖heatSol H u₀ t‖ * ‖expVec pk R‖ / ‖sampled v lam u₀ t pk‖ : ℝ) : ℂ) •
        prodState (normalize (expVec pk R)) (normalize (heatSol H u₀ t)) ∧
    CIRCUIT.prob (recoverMeas ι R) (normalize (sampled v lam u₀ t pk)) true =
      (‖heatSol H u₀ t‖ * ‖expVec pk R‖ / ‖sampled v lam u₀ t pk‖) ^ 2 ∧
    (u₀ ≠ 0 → R.Nonempty →
      CIRCUIT.post (recoverMeas ι R) (normalize (sampled v lam u₀ t pk)) true =
        prodState (normalize (expVec pk R)) (normalize (heatSol H u₀ t)))

/-! ## The counterexample of SCHR-3 -/

/-- `H = diag(−1, 1)`. -/
def Hex : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![-1, 1]

/-- `u₀ = (1, 1)/√2`. -/
def u₀ex : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹]

/-- **SCHR-3.** With `H = diag(−1, 1)` (standard eigenbasis, eigenvalues `−1, 1`), `u₀ = (1, 1)/√2`,
`t = 1` and `p = 1/2`: `u(1) = (e, e^{−1})/√2` but `e^{p}w(1, p) = (1, e^{−1})/√2`. So "for any
`p_* > 0`" in Eq. (13), applied to the evenly extended solution of Eq. (14), fails for a Hermitian `H`
that is not `⪰ 0`. -/
def Counterexample : Prop :=
  IsEigenbasis Hex (EuclideanSpace.basisFun (Fin 2) ℂ) ![-1, 1] ∧
  heatSol Hex u₀ex 1 =
    WithLp.toLp 2 ![((Real.exp 1 / Real.sqrt 2 : ℝ) : ℂ), ((Real.exp (-1) / Real.sqrt 2 : ℝ) : ℂ)] ∧
  ((Real.exp (1 / 2) : ℝ) : ℂ) • evenSol (EuclideanSpace.basisFun (Fin 2) ℂ) ![-1, 1] u₀ex 1 (1 / 2) =
    WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((Real.exp (-1) / Real.sqrt 2 : ℝ) : ℂ)] ∧
  ¬ ∀ (H : Matrix (Fin 2) (Fin 2) ℂ) (v : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
      (lam : Fin 2 → ℝ) (u₀ : EuclideanSpace ℂ (Fin 2)) (t p : ℝ),
      H.IsHermitian → IsEigenbasis H v lam → 0 ≤ t → 0 < p →
      ((Real.exp p : ℝ) : ℂ) • evenSol v lam u₀ t p = heatSol H u₀ t

/-- The statement of item `SCHROD`. -/
def Statement : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    Warped ι ∧ Recover ι ∧ EvenExtension ι ∧ BasisFree ι ∧ Coincide ι ∧ RecoveryRange ι ∧
      PSDRecovery ι ∧ Fourier ι ∧ Discrete ι ∧ Projection ι) ∧
  Counterexample

end

end QCertBench.SCHROD
