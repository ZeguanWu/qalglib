import Mathlib

/-!
# CSD: the cosine–sine decomposition (statement)

Item `CSD` (`items/CSD/ITEM.md`), library block `csd` of family `USYN` (wave 12). This file
defines and states; it proves nothing. `QAlgLib.CSD.Main` proves `statement : Statement`.

## Sources (formulas checked on rendered pages, 2026-12-07)

* `TT23`: E. Tang, K. Tian, *A CS guide to the quantum singular value transformation*,
  arXiv:2302.14324v2, §2.1, **Theorem 1** with **Eq. (1)**, p. 3; its proof, pp. 4–5 (the last
  step, for the block `D₂₂`, "For brevity we will only sketch", p. 5: issue USYN-3).
* `Tan25`: X. Tan, *Unitary synthesis with fewer T gates*, arXiv:2509.25702v1,
  **Theorem 3.2** and Eq. (1), p. 4 (cited there to Paige–Wei 1994 and TT23 §2.1).

TT23 Theorem 1, as printed: "Let `U ∈ ℂ^{d×d}` be a unitary matrix, partitioned into blocks of
size `{r₁, r₂} × {c₁, c₂}`: `U = (U₁₁ U₁₂; U₂₁ U₂₂)`, where `U_ij ∈ ℂ^{r_i×c_j}` for
`i, j ∈ {1, 2}`. Then, there exists unitary `V_i ∈ ℂ^{r_i×r_i}` and `W_j ∈ ℂ^{c_j×c_j}` for
`i, j ∈ {1, 2}` such that `(U₁₁ U₁₂; U₂₁ U₂₂) = (V₁ ; V₂)(D₁₁ D₁₂; D₂₁ D₂₂)(W₁ ; W₂)†`, where
blanks represent zero matrices and `D_ij ∈ ℝ^{r_i×c_j}` are diagonal matrices, possibly padded
with zero rows or columns. Specifically, we can write [Eq. (1)] where `I`, `C`, and `S` blocks
are square diagonal matrices where `C` and `S` have entries in `(0, 1)` on the diagonal, and `0`
blocks may be rectangular. Because `D` is unitary, we also have `C² + S² = I`." Footnote 2:
"Blocks may be non-existent. The `I` blocks may not necessarily be the same size, but `C` and
`S` are the same size." Eq. (1), read on the render:
```
      ( 0         |  I          )
      (    C      |     S       )
  D = (       I   |         0   )
      ( I         |  0          )
      (    S      |    −C       )
      (       0   |         −I  )
```
that is `D₁₁ = diag(0, C, I)`, `D₁₂ = diag(I, S, 0)`, `D₂₁ = diag(I, S, 0)`,
`D₂₂ = diag(0, −C, −I)`.

Tan25 Theorem 3.2, as printed: "For any `U ∈ U(2ⁿ)`, there exist
`V₁, V₂, W₁, W₂ ∈ U(2^{n−1})` and angles `θ₁, …, θ_{2^{n−1}} ∈ [0, π/2]` such that
`U = (V₁ ; V₂) · (C S; S −C) · (W₁ ; W₂)` (1) where `C = diag(cos θ₁, …, cos θ_{2^{n−1}})` and
`S = diag(sin θ₁, …, sin θ_{2^{n−1}})`."

## Modeling choices (reading choices R1–R9 in `ITEM.md`)

* **Sizes of the blocks of `D`** (R2). The row blocks of `D₁₁` and `D₁₂` have sizes `a, k, m`,
  the column blocks of `D₁₁` and `D₂₁` sizes `b, k, m`, the row blocks of `D₂₁` and `D₂₂` sizes
  `b, k, e`, and the column blocks of `D₁₂` and `D₂₂` sizes `a, k, e`; `k` is the size of `C`
  and `S`. These are the only sizes for which Eq. (1) is a block matrix (the `I` blocks of `D₁₂`
  and `D₂₁` sit under or beside the `0` blocks of `D₁₁`, and the `I` block of `D₂₂` closes the
  last row and column), so `r₁ = a + k + m`, `c₁ = b + k + m`, `r₂ = b + k + e`,
  `c₂ = a + k + e`. Any of the five sizes may be `0` ("Blocks may be non-existent").
* **Order of the indices** (R3). `Fin r` is split in order: the first `a` indices, then the next
  `k`, then the last `m` (`split3`), and `Fin d` into `Fin r₁ ⊕ Fin r₂` in order (`split2`), as
  in the picture of Eq. (1).
* **`C` and `S`** (R4) are given by their diagonals `C S : Fin k → ℝ`, with entries in `(0, 1)`
  and `C_j² + S_j² = 1` (the theorem's "we also have `C² + S² = I`" is part of the claim).
* **`D` is real** (R4): `csdForm` is a real matrix, mapped into `ℂ` in the claim.
* **Unitary** means `star U * U = 1` (Mathlib's `unitaryGroup`, which also gives `U * star U = 1`).
* **Tan's form** (R6, R7). `EqualBlocks` states Tan's Eq. (1) for every partition
  `U ∈ U(ι ⊕ ι)` into four square blocks over any finite index `ι` (the form later items use);
  `TanTheorem32` states it for `U ∈ U(2ⁿ)`, `n ≥ 1`, with `ℂ^{2ⁿ}` split in order into its first
  and last `2^{n−1}` coordinates (`halves`), i.e. by the most significant bit of the index: the
  first qubit in Tan's big-endian convention. Tan's third factor is `W`, not `W†`.
* **Not stated** (R8): Remark 2's direct-sum reading and the remarks after Tan's Theorem 3.2 about
  controlled gates (the block `recursivecsd` states those); uniqueness of `C` (not claimed by
  either source).
-/

namespace QAlgLib.CSD

open Matrix Real

/-- A three-block diagonal matrix `diag(X, Y, Z)` with a square middle block and possibly
rectangular outer blocks, as in Eq. (1) of TT23. -/
def blk3 {α : Type*} [Zero α] {p q k r t : Type*} (X : Matrix p q α) (Y : Matrix k k α)
    (Z : Matrix r t α) : Matrix (p ⊕ k ⊕ r) (q ⊕ k ⊕ t) α :=
  fromBlocks X 0 0 (fromBlocks Y 0 0 Z)

/-- **TT23 Eq. (1)**: the real matrix
`D = (D₁₁ D₁₂; D₂₁ D₂₂)` with `D₁₁ = diag(0, C, I)`, `D₁₂ = diag(I, S, 0)`,
`D₂₁ = diag(I, S, 0)`, `D₂₂ = diag(0, −C, −I)`. Its rows are indexed by
`(A ⊕ K ⊕ M) ⊕ (B ⊕ K ⊕ E)` and its columns by `(B ⊕ K ⊕ M) ⊕ (A ⊕ K ⊕ E)`; `C` and `S` are
the diagonals of the `K × K` blocks. -/
def csdForm (A B M E : Type*) {K : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq K]
    [DecidableEq M] [DecidableEq E] (C S : K → ℝ) :
    Matrix ((A ⊕ K ⊕ M) ⊕ (B ⊕ K ⊕ E)) ((B ⊕ K ⊕ M) ⊕ (A ⊕ K ⊕ E)) ℝ :=
  fromBlocks (blk3 0 (diagonal C) 1) (blk3 1 (diagonal S) 0)
    (blk3 1 (diagonal S) 0) (blk3 0 (-diagonal C) (-1))

/-- The order-preserving split of `Fin r` into its first `a`, next `k` and last `m` indices, when
`a + (k + m) = r`. -/
def split3 {r a k m : ℕ} (h : a + (k + m) = r) : Fin r ≃ Fin a ⊕ Fin k ⊕ Fin m :=
  (finCongr h.symm).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))

/-- The order-preserving identification of `Fin r₁ ⊕ Fin r₂` with `Fin d`, when
`r₁ + r₂ = d`: the first `r₁` indices, then the last `r₂`. -/
def split2 {d r₁ r₂ : ℕ} (h : r₁ + r₂ = d) : Fin r₁ ⊕ Fin r₂ ≃ Fin d :=
  finSumFinEquiv.trans (finCongr h)

/-- **TT23 Theorem 1** (the cosine–sine decomposition, general form). For every unitary
`U ∈ ℂ^{d×d}` partitioned into blocks of sizes `{r₁, r₂} × {c₁, c₂}` (`r₁ + r₂ = c₁ + c₂ = d`),
there are unitaries `V_i ∈ ℂ^{r_i×r_i}`, `W_j ∈ ℂ^{c_j×c_j}`, block sizes `a, b, k, m, e` and
diagonals `C, S ∈ (0, 1)^k` with `C² + S² = I` such that
`U = diag(V₁, V₂) · D · diag(W₁, W₂)†`, with `D` of the form of Eq. (1) (`csdForm`). -/
def TheoremOne : Prop :=
  ∀ (d r₁ r₂ c₁ c₂ : ℕ) (hr : r₁ + r₂ = d) (hc : c₁ + c₂ = d),
    ∀ U ∈ unitaryGroup (Fin d) ℂ,
      ∃ V₁ ∈ unitaryGroup (Fin r₁) ℂ, ∃ V₂ ∈ unitaryGroup (Fin r₂) ℂ,
      ∃ W₁ ∈ unitaryGroup (Fin c₁) ℂ, ∃ W₂ ∈ unitaryGroup (Fin c₂) ℂ,
      ∃ (a b k m e : ℕ) (h₁ : a + (k + m) = r₁) (h₂ : b + (k + e) = r₂)
        (h₃ : b + (k + m) = c₁) (h₄ : a + (k + e) = c₂) (C S : Fin k → ℝ),
        (∀ j, 0 < C j ∧ C j < 1) ∧ (∀ j, 0 < S j ∧ S j < 1) ∧
        (∀ j, C j ^ 2 + S j ^ 2 = 1) ∧
        U.submatrix (split2 hr) (split2 hc) =
          fromBlocks V₁ 0 0 V₂ *
            ((csdForm (Fin a) (Fin b) (Fin m) (Fin e) C S).submatrix
                (Sum.map (split3 h₁) (split3 h₂)) (Sum.map (split3 h₃) (split3 h₄))).map
              (fun x : ℝ => (x : ℂ)) *
            (fromBlocks W₁ 0 0 W₂)ᴴ

/-- Tan's middle factor `D = (C S; S −C)` with `C = diag(cos θ_j)` and `S = diag(sin θ_j)`. -/
noncomputable def cosSinForm {ι : Type*} [DecidableEq ι] (θ : ι → ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks (diagonal fun j => (cos (θ j) : ℂ)) (diagonal fun j => (sin (θ j) : ℂ))
    (diagonal fun j => (sin (θ j) : ℂ)) (-diagonal fun j => (cos (θ j) : ℂ))

/-- **Tan25 Theorem 3.2 for four square blocks over any finite index** (the equal-blocks case of
TT23 Theorem 1): every unitary `U` on `ι ⊕ ι` is `diag(V₁, V₂) · (C S; S −C) · diag(W₁, W₂)`
with `V₁, V₂, W₁, W₂` unitary on `ι` and angles `θ_j ∈ [0, π/2]`. -/
def EqualBlocks : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ U ∈ unitaryGroup (ι ⊕ ι) ℂ,
    ∃ V₁ ∈ unitaryGroup ι ℂ, ∃ V₂ ∈ unitaryGroup ι ℂ,
    ∃ W₁ ∈ unitaryGroup ι ℂ, ∃ W₂ ∈ unitaryGroup ι ℂ,
    ∃ θ : ι → ℝ, (∀ j, 0 ≤ θ j ∧ θ j ≤ π / 2) ∧
      U = fromBlocks V₁ 0 0 V₂ * cosSinForm θ * fromBlocks W₁ 0 0 W₂

/-- The order-preserving identification of `Fin 2^{n−1} ⊕ Fin 2^{n−1}` with `Fin 2ⁿ` for
`n ≥ 1`: the first half of the indices (most significant bit `0`), then the second half. -/
def halves (n : ℕ) (hn : 1 ≤ n) : Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1)) ≃ Fin (2 ^ n) :=
  finSumFinEquiv.trans (finCongr (by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, pow_succ]
    ring))

/-- **Tan25 Theorem 3.2** (special case of the CS decomposition), as printed: for `n ≥ 1` and
every `U ∈ U(2ⁿ)` there are `V₁, V₂, W₁, W₂ ∈ U(2^{n−1})` and angles
`θ₁, …, θ_{2^{n−1}} ∈ [0, π/2]` with `U = diag(V₁, V₂) · (C S; S −C) · diag(W₁, W₂)`, where `U`
is read in the blocks of `halves`. -/
def TanTheorem32 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n), ∀ U ∈ unitaryGroup (Fin (2 ^ n)) ℂ,
    ∃ V₁ ∈ unitaryGroup (Fin (2 ^ (n - 1))) ℂ, ∃ V₂ ∈ unitaryGroup (Fin (2 ^ (n - 1))) ℂ,
    ∃ W₁ ∈ unitaryGroup (Fin (2 ^ (n - 1))) ℂ, ∃ W₂ ∈ unitaryGroup (Fin (2 ^ (n - 1))) ℂ,
    ∃ θ : Fin (2 ^ (n - 1)) → ℝ, (∀ j, 0 ≤ θ j ∧ θ j ≤ π / 2) ∧
      U.submatrix (halves n hn) (halves n hn) =
        fromBlocks V₁ 0 0 V₂ * cosSinForm θ * fromBlocks W₁ 0 0 W₂

/-- The statement of item `CSD`: TT23 Theorem 1, the equal-blocks form, and Tan25 Theorem 3.2. -/
def Statement : Prop :=
  TheoremOne ∧ EqualBlocks ∧ TanTheorem32

end QAlgLib.CSD
