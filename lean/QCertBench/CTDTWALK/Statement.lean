import QCertBench.WALKCHEB.Model

/-!
# CTDTWALK: continuous-time walks from discrete-time walks (Childs 2010, Theorems 1–2)

Item `CTDTWALK` (`items/CTDTWALK/ITEM.md`), library block `ctdtwalk`, the target of family WALK.
Source: A. M. Childs, *On the relationship between continuous- and discrete-time quantum walk*,
Commun. Math. Phys. 294, 581 (2010), arXiv:0810.0312v3 (`Chi10`), checked against rendered pages on
2026-11-10:

* §2, p. 4: `abs(H)`, its principal eigenvector `|d⟩` (`d_j > 0`), the states `|ψ_j⟩` (4), the
  swap `S`, `T = ∑_j |ψ_j⟩⟨j|` (6) and `⟨ψ_j|S|ψ_k⟩ = H_{jk}/‖abs(H)‖` (5); `‖abs(H)‖ ≥ ‖H‖`;
* p. 5: Theorem 1, `U := iS(2TT† − 1)` (7) with eigenvectors (8), and its proof (9)–(13);
* p. 6: Theorem 2 (17) and its proof (18)–(23);
* p. 7: the lazy walk (24)–(25) and the bound (26).

Theorems 3–6 are not part of this statement (`ITEM.md`, R1).

## Two printed formulas are corrected (reading choices R6, R7; issues CTDTWALK-1, CTDTWALK-2)

* **Theorem 1's (8)** pairs the eigenvectors with the wrong eigenvalues: its own proof, (11)–(12),
  gives `|μ⟩ ∝ T|λ⟩ + iμST|λ⟩ = (1 − e^{∓i arccos λ}S)T|λ⟩` for `μ_± = ±e^{±i arcsin λ}`, while (8)
  prints `e^{±i arccos λ}`. `Theorem1` states the eigenvectors the proof gives; `PrintedEq8` shows
  that the printed `|μ_+⟩` has the eigenvalue `−1`, not `μ_+ = 1`, at `λ = 0`.
* **Theorem 2's (17)** is false as printed: (18) drops a factor `i` (the eigenvalues of `iU` are
  `±i e^{±i arcsin λ}`), so the printed operator `T†((1 − iS)/√2)(iU)^τ((1 + iS)/√2)T` approximates
  `i^τ e^{+iτH/‖abs(H)‖}`, not `e^{−iτH/‖abs(H)‖}`. `Theorem2` states the bound (17) for this
  target, which is what the proof's method gives for the printed operator; `PrintedEq17` shows that
  (17) fails for `H = (1)` and `τ = 1`.

## Model (each point is a reading choice listed in `ITEM.md`)

* `H` is a Hermitian matrix on a finite index type `ι` (Childs's `ℂ^N`, `N = |ι|`); `abs(H)` is the
  entrywise absolute value and `‖·‖` the spectral (L2 operator) norm. `‖abs(H)‖ > 0`.
* The principal eigenvector `|d⟩` is data: a vector with `d_j > 0` and `abs(H)|d⟩ = ‖abs(H)‖|d⟩`
  (for irreducible `abs(H)` it exists by the Perron–Frobenius theorem, which Childs cites).
* `√(H*_{jk} d_k/d_j)` in (4) is `r_{jk} √(d_k/d_j)` with `r` a consistent choice of square roots of
  `H*_{jk}` (item WALKCHEB's `IsConsistentRoot`): `r_{jk}² = H*_{jk}` and `r_{jk} r*_{kj} = H*_{jk}`, which
  (5) needs. Such a choice exists only when the diagonal of `H` is nonnegative (WALKCHEB-1).
* `ℂ^N ⊗ ℂ^N` has basis labels `ι × ι`; `S|j, k⟩ = |k, j⟩`. Operators are matrices; `mv` applies one
  to a vector of the Euclidean space.
* The lazy walk (24): `ℂ^{N+1} ⊗ ℂ^{N+1}` has labels `Option ι × Option ι` (`none` is Childs's
  `N + 1`), `|ψ_j⟩` sits on `some × some`, and `|⊥_j⟩ = |j, N + 1⟩` (Childs's "simplest choice").
* `e^{X}` is Mathlib's `NormedSpace.exp`.

Auto-approved 2026-11-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.CTDTWALK

open Matrix
open QCertBench.QUBITIZATION (mv)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The walk (Chi10 §2) -/

/-- `abs(H) = ∑_{j,k} |H_{jk}| |j⟩⟨k|`, the entrywise absolute value. -/
def absMat (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun j k => ((‖H j k‖ : ℝ) : ℂ)

/-- The setting of Chi10 §2: `H` Hermitian with `‖abs(H)‖ > 0`, `|d⟩ = ∑_j d_j|j⟩` a principal
eigenvector of `abs(H)` with `d_j > 0`, and `r` a consistent choice of square roots of `H*_{jk}`. -/
def IsInput (H : Matrix ι ι ℂ) (d : ι → ℝ) (r : ι → ι → ℂ) : Prop :=
  H.IsHermitian ∧ 0 < ‖absMat H‖ ∧ (∀ j, 0 < d j) ∧
    absMat H *ᵥ (fun j => (d j : ℂ)) = (‖absMat H‖ : ℂ) • (fun j => (d j : ℂ)) ∧
    WALKCHEB.IsConsistentRoot H r

/-- **Chi10 (4), (6)**: `T = ∑_j |ψ_j⟩⟨j|` with
`|ψ_j⟩ = ‖abs(H)‖^{−1/2} ∑_k √(H*_{jk} d_k/d_j) |j, k⟩`, the root being `r_{jk} √(d_k/d_j)`. -/
def isoT (H : Matrix ι ι ℂ) (d : ι → ℝ) (r : ι → ι → ℂ) : Matrix (ι × ι) ι ℂ :=
  Matrix.of fun x j =>
    if x.1 = j then (((Real.sqrt ‖absMat H‖)⁻¹ * Real.sqrt (d x.2 / d j) : ℝ) : ℂ) * r j x.2
    else 0

/-- The swap `S|j, k⟩ = |k, j⟩` on `ℂ^K ⊗ ℂ^K`. -/
def swapOp (κ : Type) [DecidableEq κ] : Matrix (κ × κ) (κ × κ) ℂ :=
  Matrix.of fun x y => if x = y.swap then 1 else 0

/-- **Chi10 (7)**: the discrete-time walk `U = iS(2TT† − 1)` of an isometry `T` into `ℂ^K ⊗ ℂ^K`. -/
def walkU {κ : Type} [Fintype κ] [DecidableEq κ] (T : Matrix (κ × κ) ι ℂ) :
    Matrix (κ × κ) (κ × κ) ℂ :=
  Complex.I • (swapOp κ * ((2 : ℂ) • (T * Tᴴ) - 1))

/-- `H/‖abs(H)‖`. -/
def hNorm (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((‖absMat H‖ : ℂ))⁻¹ • H

/-- `h = ‖H‖/‖abs(H)‖` (Theorem 2). -/
def hRatio (H : Matrix ι ι ℂ) : ℝ :=
  ‖H‖ / ‖absMat H‖

/-- `(1 + σ iS)/√2`, `σ = ±1`. -/
def rot {κ : Type} [Fintype κ] [DecidableEq κ] (σ : ℝ) : Matrix (κ × κ) (κ × κ) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 + ((σ : ℂ) * Complex.I) • swapOp κ)

/-- **Chi10 (16)–(17)**: the walk conjugated and restricted, `T†((1 − iS)/√2)(iU)^τ((1 + iS)/√2)T`. -/
def walkSim {κ : Type} [Fintype κ] [DecidableEq κ] (T : Matrix (κ × κ) ι ℂ) (τ : ℕ) :
    Matrix ι ι ℂ :=
  Tᴴ * (rot (-1) : Matrix (κ × κ) (κ × κ) ℂ) * (Complex.I • walkU T) ^ τ *
    (rot 1 : Matrix (κ × κ) (κ × κ) ℂ) * T

/-- The eigenvectors of Theorem 1 as its proof (11)–(12) gives them, unnormalized:
`(1 − e^{−σ i arccos λ} S) T|λ⟩` for the eigenvalue `μ_σ = σ e^{σ i arcsin λ}`, `σ = ±1`. -/
def eigVec {κ : Type} [Fintype κ] [DecidableEq κ] (T : Matrix (κ × κ) ι ℂ) (l σ : ℝ)
    (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (κ × κ) :=
  mv T x - Complex.exp (-((σ : ℂ) * Complex.I * (Real.arccos l : ℂ))) • mv (swapOp κ * T) x

/-- **Chi10 (24)**: the lazy walk's isometry `T_ε = ∑_j |ψ^ε_j⟩⟨j|` with
`|ψ^ε_j⟩ = √ε |ψ_j⟩ + √(1 − ε) |⊥_j⟩`, `|⊥_j⟩ = |j, N + 1⟩`, on `ℂ^{N+1} ⊗ ℂ^{N+1}`. -/
def lazyT (H : Matrix ι ι ℂ) (d : ι → ℝ) (r : ι → ι → ℂ) (ε : ℝ) :
    Matrix (Option ι × Option ι) ι ℂ :=
  Matrix.of fun x j =>
    match x with
    | (some a, some b) => ((Real.sqrt ε : ℝ) : ℂ) * isoT H d r (a, b) j
    | (some a, none) => if a = j then ((Real.sqrt (1 - ε) : ℝ) : ℂ) else 0
    | (none, _) => 0

end

/-! ## The claims -/

/-- **Chi10 (4)–(6), p. 4**: "these states are orthonormal" (`T†T = 1`), (5) `T†ST = H/‖abs(H)‖`,
and "`‖abs(H)‖ ≥ ‖H‖`". -/
def Construction : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (d : ι → ℝ) (r : ι → ι → ℂ),
    IsInput H d r →
    (isoT H d r)ᴴ * isoT H d r = 1 ∧ (isoT H d r)ᴴ * swapOp ι * isoT H d r = hNorm H ∧
      ‖H‖ ≤ ‖absMat H‖

/-- **Chi10 Theorem 1**, with the eigenvectors of its proof (12) (R6): for a unit eigenvector
`|λ⟩` of `H/‖abs(H)‖` with `|λ| < 1`, `U` has the normalized eigenvectors
`(1 − e^{∓i arccos λ}S)T|λ⟩/√(2(1 − λ²))` with eigenvalues `μ_± = ±e^{±i arcsin λ}`. -/
def Theorem1 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (d : ι → ℝ) (r : ι → ι → ℂ)
    (l : ℝ) (x : EuclideanSpace ℂ ι),
    IsInput H d r → |l| < 1 → ‖x‖ = 1 → mv (hNorm H) x = (l : ℂ) • x →
    (‖(((Real.sqrt (2 * (1 - l ^ 2)))⁻¹ : ℝ) : ℂ) • eigVec (isoT H d r) l 1 x‖ = 1 ∧
      mv (walkU (isoT H d r)) (eigVec (isoT H d r) l 1 x) =
        Complex.exp (Complex.I * (Real.arcsin l : ℂ)) • eigVec (isoT H d r) l 1 x) ∧
    (‖(((Real.sqrt (2 * (1 - l ^ 2)))⁻¹ : ℝ) : ℂ) • eigVec (isoT H d r) l (-1) x‖ = 1 ∧
      mv (walkU (isoT H d r)) (eigVec (isoT H d r) l (-1) x) =
        -Complex.exp (-(Complex.I * (Real.arcsin l : ℂ))) • eigVec (isoT H d r) l (-1) x)

/-- **Chi10 Theorem 2**, with the target its proof gives for the printed operator (R7):
`‖T†((1 − iS)/√2)(iU)^τ((1 + iS)/√2)T − i^τ e^{iτH/‖abs(H)‖}‖ ≤ h²(1 + (π/2 − 1)hτ)`,
`h = ‖H‖/‖abs(H)‖`. -/
def Theorem2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (d : ι → ℝ) (r : ι → ι → ℂ)
    (τ : ℕ), IsInput H d r →
    ‖walkSim (isoT H d r) τ -
        Complex.I ^ τ • NormedSpace.exp (((τ : ℂ) * Complex.I) • hNorm H)‖ ≤
      hRatio H ^ 2 * (1 + (Real.pi / 2 - 1) * hRatio H * τ)

/-- **Chi10 (24)–(25), p. 7**, the lazy walk: for `ε ∈ (0, 1]`, `T_ε` is an isometry with
`T_ε†ST_ε = εH/‖abs(H)‖`, so "Theorems 1 and 2 still hold, but with `H` replaced by `εH`, so that
`λ` is replaced by `ελ` and `h` is replaced by `εh`". -/
def LazyWalk : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (d : ι → ℝ) (r : ι → ι → ℂ)
    (ε : ℝ), IsInput H d r → 0 < ε → ε ≤ 1 →
    (lazyT H d r ε)ᴴ * lazyT H d r ε = 1 ∧
    (lazyT H d r ε)ᴴ * swapOp (Option ι) * lazyT H d r ε = (ε : ℂ) • hNorm H ∧
    (∀ (l : ℝ) (x : EuclideanSpace ℂ ι), |l| < 1 → ‖x‖ = 1 →
      mv ((ε : ℂ) • hNorm H) x = (l : ℂ) • x →
      (‖(((Real.sqrt (2 * (1 - l ^ 2)))⁻¹ : ℝ) : ℂ) • eigVec (lazyT H d r ε) l 1 x‖ = 1 ∧
        mv (walkU (lazyT H d r ε)) (eigVec (lazyT H d r ε) l 1 x) =
          Complex.exp (Complex.I * (Real.arcsin l : ℂ)) • eigVec (lazyT H d r ε) l 1 x) ∧
      (‖(((Real.sqrt (2 * (1 - l ^ 2)))⁻¹ : ℝ) : ℂ) • eigVec (lazyT H d r ε) l (-1) x‖ = 1 ∧
        mv (walkU (lazyT H d r ε)) (eigVec (lazyT H d r ε) l (-1) x) =
          -Complex.exp (-(Complex.I * (Real.arcsin l : ℂ))) • eigVec (lazyT H d r ε) l (-1) x)) ∧
    ∀ τ : ℕ,
      ‖walkSim (lazyT H d r ε) τ -
          Complex.I ^ τ • NormedSpace.exp (((τ : ℂ) * Complex.I) • ((ε : ℂ) • hNorm H))‖ ≤
        (ε * hRatio H) ^ 2 * (1 + (Real.pi / 2 - 1) * (ε * hRatio H) * τ)

/-- **Chi10 (26)**: with `ε = ‖abs(H)‖t/τ` and
`τ ≥ max{‖H‖t √((1 + (π/2 − 1)‖H‖t)/δ), ‖abs(H)‖t}`, the lazy walk simulates evolution for time
`t` within `δ` (with the target of R7: `i^τ e^{iHt}`). -/
def Eq26 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (d : ι → ℝ) (r : ι → ι → ℂ)
    (t δ : ℝ) (τ : ℕ), IsInput H d r → 0 < t → 0 < δ →
    ‖H‖ * t * Real.sqrt ((1 + (Real.pi / 2 - 1) * ‖H‖ * t) / δ) ≤ τ → ‖absMat H‖ * t ≤ τ →
    ‖walkSim (lazyT H d r (‖absMat H‖ * t / τ)) τ -
        Complex.I ^ τ • NormedSpace.exp (((t : ℂ) * Complex.I) • H)‖ ≤ δ

/-! ## The printed formulas (issues CTDTWALK-1, CTDTWALK-2) -/

/-- `H = [[1, −1], [−1, 1]]`: `abs(H)` is the all-ones matrix, `‖abs(H)‖ = 2`, and `H/2` has the
eigenvalue `0` with eigenvector `(1, 1)/√2`. -/
def exH : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -1; -1, 1]

/-- Its principal eigenvector `|d⟩ = (1, 1)`. -/
def exD : Fin 2 → ℝ :=
  fun _ => 1

/-- A consistent choice of roots for `exH`: `r_{01} = i`, `r_{10} = −i`, `r_{jj} = 1`. -/
def exR : Fin 2 → Fin 2 → ℂ :=
  !![1, Complex.I; -Complex.I, 1]

/-- The unit eigenvector `(1, 1)/√2` of `exH/2` with eigenvalue `0`. -/
noncomputable def exX : EuclideanSpace ℂ (Fin 2) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

/-- **Issue CTDTWALK-1: (8) as printed.** For `exH` and its eigenvalue `λ = 0`, the printed
`|μ_+⟩ = (1 − e^{+i arccos λ}S)T|λ⟩/√(2(1 − λ²))` is an eigenvector of `U` with eigenvalue `−1`,
whereas (8) assigns it `μ_+ = e^{i arcsin 0} = 1`. -/
def PrintedEq8 : Prop :=
  IsInput exH exD exR ∧ mv (hNorm exH) exX = ((0 : ℝ) : ℂ) • exX ∧
    eigVec (isoT exH exD exR) 0 (-1) exX ≠ 0 ∧
    mv (walkU (isoT exH exD exR)) (eigVec (isoT exH exD exR) 0 (-1) exX) =
      -eigVec (isoT exH exD exR) 0 (-1) exX ∧
    Complex.exp (Complex.I * (Real.arcsin 0 : ℂ)) = 1

/-- **Issue CTDTWALK-2: (17) as printed is false.** For `H = (1)`, `|d⟩ = (1)`, `r = (1)` and
`τ = 1`, `‖T†((1 − iS)/√2)(iU)((1 + iS)/√2)T − e^{−iτH/‖abs(H)‖}‖ > h²(1 + (π/2 − 1)hτ)`. -/
def PrintedEq17 : Prop :=
  IsInput (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => 1) (fun _ _ => 1) ∧
    hRatio (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ 2 *
        (1 + (Real.pi / 2 - 1) * hRatio (1 : Matrix (Fin 1) (Fin 1) ℂ) * (1 : ℕ)) <
      ‖walkSim (isoT (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => 1) (fun _ _ => 1)) 1 -
        NormedSpace.exp ((((1 : ℕ) : ℂ) * -Complex.I) • hNorm (1 : Matrix (Fin 1) (Fin 1) ℂ))‖

/-- The statement of item `CTDTWALK`. -/
def Statement : Prop :=
  Construction ∧ Theorem1 ∧ Theorem2 ∧ LazyWalk ∧ Eq26 ∧ PrintedEq8 ∧ PrintedEq17

end QCertBench.CTDTWALK
