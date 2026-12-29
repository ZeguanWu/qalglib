import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Sym2
import Mathlib.Probability.Independence.Basic
import QAlgLib.BLOCKENC.Model
import QAlgLib.KPTOMO.Model
import QAlgLib.QDRIFT.Defs

/-!
# LIUQDRIFT, part 1: Liu et al. Lemma 4, Lemma 6 and the sampling clause of Lemma 8 (statement)

Item `LIUQDRIFT` (`items/LIUQDRIFT/ITEM.md`), library block `liuqdrift` of family `USYN` (wave 12).
This file defines and states; it proves nothing. Part 2 (Lemma 5) and part 3 (the QSVT clause of
Lemma 8) are stated in later files.

## Source (formulas checked on rendered pages, 2026-12-09)

`Liu26`: Liu et al., arXiv:2610.18589v1. PDF page = printed page. Logarithms are natural and `‖·‖`
is the operator norm (p. 3).

* **Setting** (pp. 2–3). `n` qubits, `N = 2^n`, computational basis ordered lexicographically by bit
  strings. `b` is a power of two with `b ≤ N`, `D = N/b`. Rows and columns are grouped consecutively in
  sets of `b`; for a row index `x = (x_h, x_l)` the first `log₂ D` bits `x_h` are the block row. The
  block `A_IJ` is the `b × b` submatrix in block row `I` and block column `J`.
* **Eq. (5)** (p. 4). For `A = ∑_k A_k` with nonzero Hermitian `A_k` and `λ = ∑_k ‖A_k‖`, choose a
  positive integer `N_q`, sample independent indices `K_j` (`j = 1, …, N_q`) with
  `Pr(K_j = k) = ‖A_k‖/λ` and set `τ_j = λ/(N_q‖A_{K_j}‖)`. The segment is `V_j = e^{iτ_jA_{K_j}}`, and
  `V = V_{N_q} ⋯ V_1`, with `V_1` applied first.
* **Lemma 4** (p. 4). Let `A = ∑_{k=1}^s A_k` with nonzero Hermitian `A_k ∈ ℂ^{d×d}` and
  `λ = ∑_k ‖A_k‖`. For `0 < ε ≤ 4λ` and `0 < δ < 1`, qDRIFT uses
  `N_q = O((λ²/ε²) log(2d/δ) + λ²/ε)` segments to produce a product `V` with `‖V − e^{iA}‖ ≤ ε` with
  probability at least `1 − δ`. **Proof** (App. A1, p. 13): `N_q` is the least positive integer with
  `N_q ≥ max{(44λ²/ε²) log(2d/δ), 2λ²/ε}` (A1); the proof uses only (A1) and `ε ≤ 4λ`.
* **Lemma 6** (p. 7). `H' ∈ ℂ^{N×N}` Hermitian with `‖H'_IJ‖ ≤ g` for all `I, J ∈ [D]`; `s ≥ 1` an
  integer, `δ ∈ (0, 1/2)`, `ℓ = log(8Ns/δ)`. Form `H_1, …, H_s` by assigning each off-diagonal adjoint
  block pair and each diagonal block independently to a uniformly random piece, with zero blocks
  elsewhere. Then each `H_k` is Hermitian and `∑_k H_k = H'`. With probability at least `1 − δ`, for
  every `k ∈ [s]`: `‖H_k‖ ≤ ‖H'‖/s + ‖H'‖√(2ℓ/s) + (2/3)gℓ` (13), and every block row and block column of
  `H_k` contains at most `m₀ := D/s + √(2Dℓ/s) + ℓ` nonzero blocks. On the same event, if
  `g ≤ ‖H'‖/√(sℓ)` then `‖H_k‖ ≤ 4‖H'‖√(ℓ/s)` for all `k`.
* **Lemma 8, first clause** (p. 9). `A = ∑_{k=1}^r A_k` with nonzero Hermitian `A_k ∈ ℂ^{N×N}`,
  `λ = ∑_k ‖A_k‖`; for each `k` an exact block encoding `U_{A_k}` of `A_k` with subnormalization factor
  `α_k > 0` is given. For `0 < ε ≤ 4λ` and `p ∈ (0, 1)`, choose `N_q` using Lemma 4 with error `ε` and
  failure probability `p/2`. A qDRIFT sample with indices `K_j`, durations `τ_j` and product `V`
  satisfies `‖V − e^{iA}‖ ≤ ε` and `𝒯 := ∑_j α_{K_j}τ_j ≤ (2/p)∑_k α_k` with probability at least
  `1 − p`. (The second clause, the QSVT query count, is part 3 of this item.)

## Modeling choices (reading choices R1–R9 in `ITEM.md`)

* **The qDRIFT sample** (R1). A sample is `K : Fin N_q → ι`; `K j` is the paper's `K_{j+1}`. Its
  probability law is that of independent draws with `Pr(K_j = k) = ‖A_k‖/λ`: an event `E` has
  probability `∑_{K ∈ E} ∏_j ‖A_{K j}‖/λ`, item KPTOMO's `sampleProb`.
* **The product** (R1). `orderedProd V K = V(K (N−1)) ⋯ V(K 0)`: the segment of `K 0` is applied first.
  `e^{isK}` is item QDRIFT's `expI K s`, Mathlib's exponential of `(i s) K`; `e^{iA}` is `expI A 1`.
* **"N_q = O(…)"** (R2). The statement gives the probability bound for every positive integer `N_q`
  that satisfies (A1), and, with one constant `C` chosen before everything else, the bound
  `N_q^⋆ ≤ C((λ²/ε²) log(2d/δ) + λ²/ε)` for the least such integer `N_q^⋆` (`leastNq`), which itself
  satisfies (A1). `d` is the number of rows of the `A_k`.
* **Blocks** (R3). Lemma 6 is stated for operators on `r + m` qubits, so `N = 2^{r+m}`, `D = 2^r` and
  `b = 2^m`; every power of two `b ≤ N` is such a `2^m`. The block label of a basis index is its first
  `r` qubits (`label`), and the `(I, J)` block is `blk H I J`, entry `(y, y')` of which is the entry of
  `H` at `|I, y⟩, |J, y'⟩` (`Fin.append`).
* **The split** (R4). A block pair is an unordered pair `{I, J}` of block labels (`Sym2`); `{I, I}` is
  a diagonal block. An assignment `a : Sym2 (Qubits r) → Fin s` gives the pieces `piece H a k`: the
  entry at `(x, y)` is kept in piece `k` exactly when the pair of block labels of `x` and `y` is
  assigned to `k`. The random assignment lives on any probability space: the `a_p` are measurable,
  independent (Mathlib's `iIndepFun`) and uniform on the `s` pieces (`IsUniformAssignment`). The
  deterministic claims (Hermitian pieces, `∑_k H_k = H'`) hold for every assignment.
* **"Nonzero blocks"** (R5): the number of block labels `J` with `blk H_k I J ≠ 0`, compared with the
  real number `m₀`.
* **Lemma 8** (R6). Lemma 8 is about `N × N` matrices with `N = 2^{n}`, so its `A_k` are operators on
  `n` qubits and its block encodings are item BLOCKENC's `IsBlockEncoding α_k a_k 0`, each with its
  own number `a_k` of ancillas. "Choose `N_q` using Lemma 4 with error `ε` and failure probability
  `p/2`" is read as: any positive integer `N_q` that satisfies (A1) with `ε`, `δ = p/2` and `d = N`.
  `𝒯 = ∑_j α_{K_j} τ_j` is `weightedTime`.
-/

namespace QAlgLib.LIUQDRIFT

open MeasureTheory ProbabilityTheory Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Lemma 4: one qDRIFT sample -/

section Qdrift

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι]

/-- `λ = ∑_k ‖A_k‖` (`Liu26` p. 4). -/
def lam (A : ι → Matrix n n ℂ) : ℝ :=
  ∑ k, ‖A k‖

/-- **Eq. (5)**, the sampling rule: `Pr(K_j = k) = ‖A_k‖/λ`. -/
def prob (A : ι → Matrix n n ℂ) (k : ι) : ℝ :=
  ‖A k‖ / lam A

/-- **Eq. (5)**, the evolution time of a segment that draws the piece `k`: `τ = λ/(N_q‖A_k‖)`. -/
def time (A : ι → Matrix n n ℂ) (Nq : ℕ) (k : ι) : ℝ :=
  lam A / (Nq * ‖A k‖)

/-- **p. 4**, the segment `e^{iτA_k}` of a draw of the piece `k`. -/
def segment (A : ι → Matrix n n ℂ) (Nq : ℕ) (k : ι) : Matrix n n ℂ :=
  QDRIFT.expI (A k) (time A Nq k)

/-- **p. 4**, the product `V = V_N ⋯ V_1` of the segments `V(K j)` of a sample `K`, the segment of
`K 0` applied first. -/
def orderedProd (V : ι → Matrix n n ℂ) : {N : ℕ} → (Fin N → ι) → Matrix n n ℂ
  | 0, _ => 1
  | N + 1, K => V (K (Fin.last N)) * orderedProd V (Fin.init K)

/-- **(A1)** (p. 13): `N_q ≥ max{(44λ²/ε²) log(2d/δ), 2λ²/ε}`. -/
def MeetsA1 (lam : ℝ) (d : ℕ) (ε δ : ℝ) (Nq : ℕ) : Prop :=
  44 * lam ^ 2 / ε ^ 2 * Real.log (2 * d / δ) ≤ Nq ∧ 2 * lam ^ 2 / ε ≤ Nq

/-- The least positive integer that satisfies (A1) (p. 13). -/
def leastNq (lam : ℝ) (d : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 ⌈max (44 * lam ^ 2 / ε ^ 2 * Real.log (2 * d / δ)) (2 * lam ^ 2 / ε)⌉₊

/-- The samples whose product is `ε`-close to `e^{iA}`: `‖V − e^{iA}‖ ≤ ε`. -/
def Accurate (A : ι → Matrix n n ℂ) (ε : ℝ) (Nq : ℕ) : Set (Fin Nq → ι) :=
  {K | ‖orderedProd (segment A Nq) K - QDRIFT.expI (∑ k, A k) 1‖ ≤ ε}

/-- **Lemma 8**, the weighted simulation time `𝒯 = ∑_j α_{K_j} τ_j` of a sample. -/
def weightedTime (α : ι → ℝ) (A : ι → Matrix n n ℂ) (Nq : ℕ) (K : Fin Nq → ι) : ℝ :=
  ∑ j, α (K j) * time A Nq (K j)

end Qdrift

/-- **Lemma 4** (`Liu26` p. 4, with (A1) of the proof on p. 13). There is one constant `C` such that
for nonzero Hermitian `A_k` (`d × d`, `d = |n|`), `0 < ε ≤ 4λ` and `0 < δ < 1`: the least positive
integer `N_q^⋆` with (A1) satisfies (A1) and `N_q^⋆ ≤ C((λ²/ε²) log(2d/δ) + λ²/ε)`, and for every
positive integer `N_q` with (A1), `‖V − e^{iA}‖ ≤ ε` with probability at least `1 − δ`. -/
def Lemma4 : Prop :=
  ∃ C : ℝ, ∀ (n : Type) [Fintype n] [DecidableEq n] (ι : Type) [Fintype ι]
    (A : ι → Matrix n n ℂ), (∀ k, (A k).IsHermitian) → (∀ k, A k ≠ 0) →
    ∀ ε δ : ℝ, 0 < ε → ε ≤ 4 * lam A → 0 < δ → δ < 1 →
      (MeetsA1 (lam A) (Fintype.card n) ε δ (leastNq (lam A) (Fintype.card n) ε δ) ∧
        (leastNq (lam A) (Fintype.card n) ε δ : ℝ) ≤
          C * (lam A ^ 2 / ε ^ 2 * Real.log (2 * Fintype.card n / δ) + lam A ^ 2 / ε)) ∧
      ∀ Nq : ℕ, 0 < Nq → MeetsA1 (lam A) (Fintype.card n) ε δ Nq →
        1 - δ ≤ KPTOMO.sampleProb (prob A) Nq (Accurate A ε Nq)

/-! ## Lemma 6: the random block-sparse split -/

section Split

variable {r m : ℕ}

/-- The block label `x_h` of a basis index `x` of `r + m` qubits: its first `r` qubits (p. 2). -/
def label (r m : ℕ) (x : Qubits (r + m)) : Qubits r :=
  fun i => x (Fin.castAdd m i)

/-- The block `H_IJ` (p. 2): entry `(y, y')` is the entry of `H` at `|I, y⟩, |J, y'⟩`. -/
def blk (H : Op (r + m)) (I J : Qubits r) : Op m :=
  Matrix.of fun y y' => H (Fin.append I y) (Fin.append J y')

/-- **Lemma 6**, the piece `H_k` of an assignment `a` of block pairs to pieces: the entry at `(x, y)`
is kept when the pair `{x_h, y_h}` of block labels is assigned to `k`, and is `0` otherwise. -/
def piece {s : ℕ} (H : Op (r + m)) (a : Sym2 (Qubits r) → Fin s) (k : Fin s) : Op (r + m) :=
  Matrix.of fun x y => if a s(label r m x, label r m y) = k then H x y else 0

/-- `ℓ = log(8Ns/δ)` (Lemma 6), with `N = 2^{r+m}`. -/
def ell (r m s : ℕ) (δ : ℝ) : ℝ :=
  Real.log (8 * 2 ^ (r + m) * s / δ)

/-- `m₀ = D/s + √(2Dℓ/s) + ℓ` (Lemma 6), with `D = 2^r`. -/
def m0 (r m s : ℕ) (δ : ℝ) : ℝ :=
  2 ^ r / s + Real.sqrt (2 * 2 ^ r * ell r m s δ / s) + ell r m s δ

/-- **Lemma 6**, the event of probability at least `1 − δ`: for every piece `k`, the norm bound (13),
at most `m₀` nonzero blocks in every block row and every block column, and, on the same event,
`‖H_k‖ ≤ 4‖H'‖√(ℓ/s)` for all `k` if `g ≤ ‖H'‖/√(sℓ)`. -/
def GoodSplit (H : Op (r + m)) (g : ℝ) (s : ℕ) (δ : ℝ) (a : Sym2 (Qubits r) → Fin s) : Prop :=
  (∀ k, ‖piece H a k‖ ≤
      ‖H‖ / s + ‖H‖ * Real.sqrt (2 * ell r m s δ / s) + 2 / 3 * g * ell r m s δ) ∧
  (∀ k I, ((Finset.univ.filter fun J => blk (piece H a k) I J ≠ 0).card : ℝ) ≤ m0 r m s δ) ∧
  (∀ k J, ((Finset.univ.filter fun I => blk (piece H a k) I J ≠ 0).card : ℝ) ≤ m0 r m s δ) ∧
  (g ≤ ‖H‖ / Real.sqrt (s * ell r m s δ) →
    ∀ k, ‖piece H a k‖ ≤ 4 * ‖H‖ * Real.sqrt (ell r m s δ / s))

/-- **Lemma 6**, "each off-diagonal adjoint block pair and each diagonal block [is assigned]
independently to a uniformly random piece": the assignments `a_p` are measurable, independent and
uniform on the `s` pieces. -/
structure IsUniformAssignment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {s : ℕ}
    (a : Sym2 (Qubits r) → Ω → Fin s) : Prop where
  measurable : ∀ p, Measurable (a p)
  indep : iIndepFun a P
  uniform : ∀ p k, P.real {ω | a p ω = k} = 1 / s

end Split

/-- **Lemma 6** (`Liu26` p. 7). For Hermitian `H'` on `r + m` qubits with `‖H'_IJ‖ ≤ g` for all
blocks, an integer `s ≥ 1` and `δ ∈ (0, 1/2)`: every assignment gives Hermitian pieces with
`∑_k H_k = H'`, and a uniform independent random assignment gives the event `GoodSplit` with
probability at least `1 − δ`. -/
def Lemma6 : Prop :=
  ∀ (r m : ℕ) (H : Op (r + m)), H.IsHermitian → ∀ g : ℝ, (∀ I J, ‖blk H I J‖ ≤ g) →
    ∀ s : ℕ, 1 ≤ s → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      (∀ a : Sym2 (Qubits r) → Fin s, (∀ k, (piece H a k).IsHermitian) ∧ ∑ k, piece H a k = H) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Sym2 (Qubits r) → Ω → Fin s), IsUniformAssignment P a →
        1 - δ ≤ P.real {ω | GoodSplit H g s δ fun p => a p ω}

/-! ## Lemma 8, first clause -/

/-- **Lemma 8, first clause** (`Liu26` p. 9). For nonzero Hermitian `A_k` on `n` qubits with exact
block encodings `U_{A_k}` of subnormalization factors `α_k`, `0 < ε ≤ 4λ`, `p ∈ (0, 1)`, and any
positive integer `N_q` with (A1) at error `ε` and failure probability `p/2` (`d = N = 2^n`): a
sample satisfies both `‖V − e^{iA}‖ ≤ ε` and `𝒯 ≤ (2/p)∑_k α_k` with probability at least `1 − p`. -/
def Lemma8Sampling : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] (A : ι → Op n), (∀ k, (A k).IsHermitian) → (∀ k, A k ≠ 0) →
    ∀ (α : ι → ℝ) (a : ι → ℕ) (U : (k : ι) → Op (a k + n)),
      (∀ k, BLOCKENC.IsBlockEncoding (α k) (a k) 0 (A k) (U k)) →
      ∀ ε p : ℝ, 0 < ε → ε ≤ 4 * lam A → 0 < p → p < 1 →
        ∀ Nq : ℕ, 0 < Nq → MeetsA1 (lam A) (2 ^ n) ε (p / 2) Nq →
          1 - p ≤ KPTOMO.sampleProb (prob A) Nq
            (Accurate A ε Nq ∩ {K | weightedTime α A Nq K ≤ 2 / p * ∑ k, α k})

/-- **The target, part 1**: Lemma 4, Lemma 6 and the first clause of Lemma 8. -/
structure StatementPart1 : Prop where
  /-- Lemma 4 (p. 4; (A1), p. 13). -/
  lemma4 : Lemma4
  /-- Lemma 6 (p. 7). -/
  lemma6 : Lemma6
  /-- Lemma 8, first clause (p. 9). -/
  lemma8Sampling : Lemma8Sampling

end

end QAlgLib.LIUQDRIFT
