import QCertBench.DFT.Defs

/-!
# PDESPECTRAL: the spectral method of Childs–Liu–Ostrander (statement)

Item `PDESPECTRAL` (`items/PDESPECTRAL/ITEM.md`), library block `pdespectral` (family PDE). Source:
A. M. Childs, J.-P. Liu, A. Ostrander, *High-precision quantum algorithms for partial differential
equations*, arXiv:2002.07868v2 (library source `CLO20`), §4 (pp. 13–29) and Appendix B (pp. 37–40).
Every formula below was checked on rendered pages; `ITEM.md` quotes them.

## What is stated (scope (a), `ITEM.md` R1)

The transforms of §4.1 and the second-derivative matrices of §4.2–4.3, with what the source proves
about them correctly:
* `Eq415`, `QSFTUnitary`, `Eq419`: the identity `F^s_n = S_n F_n R_n` of Lemma 5's proof, the
  unitarity it gives, and the `d`-dimensional QSFT as a tensor power;
* `Eq425`, `Eq426`: the identity `P_n = F_n T_n F_n⁻¹` of Lemma 6's proof, and the `d`-dimensional QCT
  as a tensor power;
* `Eq447`: Fourier differentiation, (4.43) with (4.45) and (4.47), in one variable;
* `Eq459`, `Eq460`: the entries of `D̄^{(2)}_n = D_n² + G_n` for periodic and non-periodic conditions;
* `Lemma7`; `Lemma8` (its `σ_max` bound for `n ≥ 2`, where the source's proof works; R8).

Not stated (`ITEM.md`, R2–R7): the gate counts of Lemmas 5–6 (cited); that the QCT is orthogonal
(asserted without proof); the Chebyshev differentiation identities (4.44), (4.48) (cited from [9]);
Lemma 9 (false as printed); Corollary 1 and Lemma 10 (false as printed for non-periodic conditions);
Lemma 11 (false as printed); Theorem 2 (cited dependencies; its route fails).

## Model (reading choices in `ITEM.md`)

* `n + 1` levels are `Fin (n + 1)`, the source's `[n + 1]_0 = {0, …, n}`; `⌊n/2⌋` is `n / 2` in `ℕ`.
  `d`-dimensional objects are indexed by `Fin d → Fin (n + 1)`.
* `F_n` (4.11) is item DFT's `dft (n + 1)`.
* Matrices are complex. A singular-value bound `σ_max(M) ≤ s` is `‖Mx‖ ≤ s‖x‖` for every `x`, and
  `σ_min(M) ≥ s` is `s‖x‖ ≤ ‖Mx‖` for every `x`, with the Euclidean norm (`EuclideanSpace`).
-/

namespace QCertBench.PDESPECTRAL

open Matrix Complex

noncomputable section

/-! ### §4.1: the quantum shifted Fourier transform and the quantum cosine transform -/

/-- The QSFT (4.13): `F^s_n = (1/√(n+1)) ∑_{k,l} exp(2πi(k − ⌊n/2⌋)(l − (n+1)/2)/(n+1)) |l⟩⟨k|`. -/
def qsft (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun l k => ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I * (((k : ℕ) : ℂ) - ((n / 2 : ℕ) : ℂ)) *
      (((l : ℕ) : ℂ) - ((n : ℂ) + 1) / 2) / ((n : ℂ) + 1))

/-- `R_n` (4.16): `∑_k exp(−2πik((n+1)/2)/(n+1)) |k⟩⟨k|`. -/
def rPhase (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun k =>
    Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) * (((n : ℂ) + 1) / 2) / ((n : ℂ) + 1)))

/-- `S_n` (4.17): `∑_l exp(−2πi⌊n/2⌋(l − (n+1)/2)/(n+1)) |l⟩⟨l|`. -/
def sPhase (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun l =>
    Complex.exp (-(2 * Real.pi * Complex.I * ((n / 2 : ℕ) : ℂ) * (((l : ℕ) : ℂ) - ((n : ℂ) + 1) / 2) /
      ((n : ℂ) + 1)))

/-- The `d`-fold tensor power `⊗_{j=1}^d M` (4.19), (4.26), on `Fin d → ι`: the entry at `(l, k)` is
`∏_j M_{l_j k_j}`. -/
def tensorPow {ι : Type} (M : Matrix ι ι ℂ) (d : ℕ) : Matrix (Fin d → ι) (Fin d → ι) ℂ :=
  Matrix.of fun l k => ∏ j, M (l j) (k j)

/-- The `d`-dimensional QSFT (4.14):
`(1/√((n+1)^d)) ∑_{k,l} ∏_j exp(2πi(k_j − ⌊n/2⌋)(l_j − (n+1)/2)/(n+1)) |l₁…l_d⟩⟨k₁…k_d|`. -/
def qsftMulti (n d : ℕ) : Matrix (Fin d → Fin (n + 1)) (Fin d → Fin (n + 1)) ℂ :=
  Matrix.of fun l k => ((Real.sqrt (((n : ℝ) + 1) ^ d) : ℝ) : ℂ)⁻¹ *
    ∏ j, Complex.exp (2 * Real.pi * Complex.I * (((k j : ℕ) : ℂ) - ((n / 2 : ℕ) : ℂ)) *
      (((l j : ℕ) : ℂ) - ((n : ℂ) + 1) / 2) / ((n : ℂ) + 1))

/-- `δ_l` (4.21): `1/√2` for `l ∈ {0, n}`, `1` otherwise. -/
def qctDelta (n : ℕ) (l : Fin (n + 1)) : ℝ :=
  if (l : ℕ) = 0 ∨ (l : ℕ) = n then 1 / Real.sqrt 2 else 1

/-- The QCT (4.22): `C_n = √(2/n) ∑_{k,l} δ_l δ_k cos(klπ/n) |l⟩⟨k|`. -/
def qct (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun l k => ((Real.sqrt (2 / n) * qctDelta n l * qctDelta n k *
    Real.cos ((k : ℕ) * (l : ℕ) * Real.pi / n) : ℝ) : ℂ)

/-- The `d`-dimensional QCT (4.23):
`√((2/n)^d) ∑_{k,l} ∏_j δ_{k_j} δ_{l_j} cos(k_j l_j π/n) |l₁…l_d⟩⟨k₁…k_d|`. -/
def qctMulti (n d : ℕ) : Matrix (Fin d → Fin (n + 1)) (Fin d → Fin (n + 1)) ℂ :=
  Matrix.of fun l k => ((Real.sqrt ((2 / n) ^ d) *
    ∏ j, (qctDelta n (k j) * qctDelta n (l j) * Real.cos ((k j : ℕ) * (l j : ℕ) * Real.pi / n)) :
      ℝ) : ℂ)

/-- `P_n` (4.24): the cyclic shift `|k⟩ ↦ |k + 1 mod (n+1)⟩` (ones below the diagonal and in the top
right corner). -/
def cyc (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun l k => if l = k + 1 then 1 else 0

/-- `T_n` (after (4.25)): `∑_k e^{−2πik/(n+1)} |k⟩⟨k|`. -/
def tPhase (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun k => Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / ((n : ℂ) + 1)))

/-! ### §4.2: the differentiation matrices -/

/-- The Fourier basis function (4.6) for periodic conditions: `φ_k(x) = e^{i(k − ⌊n/2⌋)πx}`. -/
def fourierBasis (n : ℕ) (k : Fin (n + 1)) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((k : ℕ) : ℂ) - ((n / 2 : ℕ) : ℂ)) * Real.pi * x)

/-- `D_n` for the Fourier basis (4.47): diagonal with entries `i(k − ⌊n/2⌋)π`. -/
def fourierD (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal fun k => Complex.I * (((k : ℕ) : ℂ) - ((n / 2 : ℕ) : ℂ)) * Real.pi

/-- `σ_k` (4.49): `2` for `k = 0`, `1` otherwise. -/
def sigmaC (k : ℕ) : ℝ :=
  if k = 0 then 2 else 1

/-- `D_n` for the Chebyshev basis (4.48): upper triangular, `[D_n]_{kr} = 2r/σ_k` for `k + r` odd and
`r > k`, and `0` otherwise. -/
def chebD (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun k r =>
    if (k : ℕ) < r ∧ Odd ((k : ℕ) + r) then ((2 * (r : ℕ) / sigmaC k : ℝ) : ℂ) else 0

/-- `G_n` for periodic conditions (4.55): ones in row `⌊n/2⌋`. -/
def fourierG (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun k _ => if (k : ℕ) = n / 2 then 1 else 0

/-- `G_n` for non-periodic conditions (4.56): `[G_n]_{n,k} = 1`, `[G_n]_{n−1,k} = (−1)^k`. -/
def chebG (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun k r =>
    if (k : ℕ) = n then 1 else if (k : ℕ) + 1 = n then (-1) ^ (r : ℕ) else 0

/-- `D̄^{(2)}_n = D_n² + G_n` (4.53), periodic conditions. -/
def dbarPer (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fourierD n ^ 2 + fourierG n

/-- `D̄^{(2)}_n = D_n² + G_n` (4.53), non-periodic conditions. -/
def dbarCheb (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  chebD n ^ 2 + chebG n

/-! ### §4.3: singular-value bounds -/

/-- `σ_max(M) ≤ s`: `‖Mx‖ ≤ s‖x‖` for every vector `x`, in the Euclidean norm. -/
def SigmaMaxLe {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (s : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanLin M x‖ ≤ s * ‖x‖

/-- `σ_min(M) ≥ s`: `s‖x‖ ≤ ‖Mx‖` for every vector `x`, in the Euclidean norm. -/
def SigmaMinGe {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (s : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℂ ι, s * ‖x‖ ≤ ‖Matrix.toEuclideanLin M x‖

/-! ### The claims -/

/-- **(4.15)**, Lemma 5's proof: `F^s_n = S_n F_n R_n`, with `F_n` the QFT (4.11) on `n + 1` levels. -/
def Eq415 : Prop :=
  ∀ n : ℕ, qsft n = sPhase n * DFT.dft (n + 1) * rPhase n

/-- Lemma 5's proof: "the unitary matrix `F^s_n` can be written as the product of three unitary
matrices": the QSFT is unitary. -/
def QSFTUnitary : Prop :=
  ∀ n : ℕ, qsft n ∈ unitaryGroup (Fin (n + 1)) ℂ

/-- **(4.19)**: the `d`-dimensional QSFT (4.14) is `⊗_{j=1}^d F^s_n`. -/
def Eq419 : Prop :=
  ∀ n d : ℕ, qsftMulti n d = tensorPow (qsft n) d

/-- **(4.25)**, Lemma 6's proof: `P_n = F_n T_n F_n⁻¹`. -/
def Eq425 : Prop :=
  ∀ n : ℕ, cyc n = DFT.dft (n + 1) * tPhase n * (DFT.dft (n + 1))⁻¹

/-- **(4.26)**: the `d`-dimensional QCT (4.23) is `⊗_{j=1}^d C_n`. -/
def Eq426 : Prop :=
  ∀ n d : ℕ, qctMulti n d = tensorPow (qct n) d

/-- **(4.43), (4.45), (4.47)** in one variable: if `u(x) = ∑_k c_k φ_k(x)` in the Fourier basis, then
`u′(x) = ∑_k (D_n c)_k φ_k(x)`. -/
def Eq447 : Prop :=
  ∀ (n : ℕ) (c : Fin (n + 1) → ℂ) (x : ℝ),
    HasDerivAt (fun y : ℝ => ∑ k, c k * fourierBasis n k y)
      (∑ k, (fourierD n *ᵥ c) k * fourierBasis n k x) x

/-- **(4.59)**: for periodic conditions, `[D̄^{(2)}_n]_{kk} = −((k − ⌊n/2⌋)π)²` for `k ≠ ⌊n/2⌋`, row
`⌊n/2⌋` is all ones, and every other entry is `0`. -/
def Eq459 : Prop :=
  ∀ (n : ℕ) (k r : Fin (n + 1)),
    dbarPer n k r =
      if (k : ℕ) = n / 2 then 1
      else if k = r then ((-((((k : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ)) * Real.pi) ^ 2 : ℝ) : ℂ)
      else 0

/-- **(4.60)**: for non-periodic conditions, `[D̄^{(2)}_n]_{kr} = r(r² − k²)/σ_k` for `k + r` even and
`r > k + 1`, row `n` is all ones, row `n − 1` is `(−1)^r`, and every other entry is `0`. -/
def Eq460 : Prop :=
  ∀ (n : ℕ) (k r : Fin (n + 1)),
    dbarCheb n k r =
      if (k : ℕ) = n then 1
      else if (k : ℕ) + 1 = n then (-1) ^ (r : ℕ)
      else if (k : ℕ) + 1 < r ∧ Even ((k : ℕ) + r) then
        (((r : ℕ) * (((r : ℕ) : ℝ) ^ 2 - ((k : ℕ) : ℝ) ^ 2) / sigmaC k : ℝ) : ℂ)
      else 0

/-- **Lemma 7** (p. 22, proved on p. 38): for periodic conditions and `n ≥ 4`,
`σ_max(D̄^{(2)}_n) ≤ (2n)^{2.5}` and `σ_min(D̄^{(2)}_n) ≥ 1/√2`. -/
def Lemma7 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    SigmaMaxLe (dbarPer n) ((2 * (n : ℝ)) ^ ((5 : ℝ) / 2)) ∧
      SigmaMinGe (dbarPer n) (1 / Real.sqrt 2)

/-- **Lemma 8** (p. 22, proved on pp. 38–40): for non-periodic conditions, `σ_max(D̄^{(2)}_n) ≤ n⁴`
for `n ≥ 2` (the printed lemma has no restriction and fails at `n = 1`: R8), and
`σ_min(D̄^{(2)}_n) ≥ 1/16` for `n ≥ 1`. -/
def Lemma8 : Prop :=
  (∀ n : ℕ, 2 ≤ n → SigmaMaxLe (dbarCheb n) ((n : ℝ) ^ 4)) ∧
    ∀ n : ℕ, 1 ≤ n → SigmaMinGe (dbarCheb n) (1 / 16)

/-- **The statement of item PDESPECTRAL.** -/
def Statement : Prop :=
  Eq415 ∧ QSFTUnitary ∧ Eq419 ∧ Eq425 ∧ Eq426 ∧ Eq447 ∧ Eq459 ∧ Eq460 ∧ Lemma7 ∧ Lemma8

end

end QCertBench.PDESPECTRAL
