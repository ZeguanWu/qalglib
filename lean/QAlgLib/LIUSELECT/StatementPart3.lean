import QAlgLib.LIUSELECT.StatementPart2
import QAlgLib.CTMODEL.Statement

/-!
# LIUSELECT, part 3: Lemma 7's cost and Corollary 1 (statement)

Liu26 = Diyi Liu, Shuchen Zhu, Wibe Albert de Jong, Di Fang, David Williams-Young, Chao Yang,
*T-efficient unitary synthesis via block-sparse Hamiltonian simulation*, arXiv:2610.18589v1:
Lemma 7's cost, Eq. (14) (p. 8), with its proof ("Compilation", p. 17), which uses Lemma 2
(p. 3) and Lemma 1 (p. 3); Definition 1 (p. 3); Corollary 1 (p. 8) with its proof (p. 17), which
assumes the conclusions of Lemma 6 (p. 7). Formulas checked on rendered pages 3, 7, 8, 16 and 17.

**Model.**
* `lam7 τ η = Λ = log₂(2b) + log₂(1/η)` with `b = 2^τ` (Lemma 7, p. 8).
* `bound14L σ β τ Λ = b√(DmΛ) + b²Λ + √(Dm log(2Dm))`, Eq. (14), with `D = 2^β`, `m = 2^σ` and the
  natural logarithm in the last term ("Logarithms are natural unless written `log₂`", p. 3). Part 2's
  `bound14 σ β τ B` is `bound14L σ β τ B`.
* `CostApprox c bnd η U`: `U` is implemented to error `η` in the sense of Definition 1 (p. 3) by a
  Clifford+T program on the `n` qubits of `U` and `m` ancillas with at most `c · bnd` T gates (the
  `T` letters of the program, on all its wires) and `m ≤ c · bnd`: item CTMODEL's `EpsApprox U η ℓ m`
  (one program on `n + m` wires of T-count `ℓ` whose operator `Ũ` satisfies
  `‖Ũ(I ⊗ |0^m⟩) − U ⊗ |0^m⟩‖ ≤ η`; the ancillas start in `|0⟩` and must come back to `|0⟩`
  jointly with the output). Definition 1 writes the ancillas first; here they
  are last, as in item CTMODEL and item LIUQSVTSIM's `Implements`; the two differ by a renaming of
  wires. "T gates and ancillas" bounds both counts by the same expression (as Lemma 2 and Eq. (14)
  print it).
* `ell6 β τ s δ = ℓ = log(8Ns/δ)` with `N = 2^{β+τ}`, and `m06 β s ℓ = m₀ = D/s + √(2Dℓ/s) + ℓ`
  (Lemma 6, p. 7).

**Claims.**
* `Lemma7Cost`: one constant `c`, chosen first. For every nonzero Hermitian `K` with `g > 0`, blocks
  of norm at most `g` and at most `m = 2^σ` nonzero blocks in every block column, for every slot
  listing (part 2's `SlotList`; `U_K` is part 2's `uK (dilTab K g row) (addrMap row)`, which
  `Lemma7C` shows is an exact `(mg, log₂ m + 1, 0)`-block encoding of `K`) and every
  `η ∈ (0, 1/2)`: `U_K`, `U_K†` and the singly controlled versions of both (item CIRCUIT's
  `controlled`, the control on the first wire) are each implemented to error `η` with at most
  `c · bound14L σ β τ Λ` T gates and ancillas.
* `Corollary1`: one constant `c`, chosen first. Lemma 6's setting (p. 7): a Hermitian `H′` with
  blocks of norm at most `g`, an integer `s ≥ 1`, `δ ∈ (0, 1/2)`, `ℓ = log(8Ns/δ)`, and the pieces
  `H_1, …, H_s` of one outcome of the random split: `assign I J` is the piece that receives the
  block pair `{(I, J), (J, I)}` (`assign I J = assign J I`; a diagonal block is its own pair), and
  `H_k` has the block `H′_IJ` where `assign I J = k` and zero blocks elsewhere. All of Lemma 6's
  conclusions hold on that outcome (Corollary 1: "Suppose the conclusions of Lemma 6 hold"): each
  `H_k` is Hermitian and `∑_k H_k = H′`; Eq. (13) holds for every piece; every block row and block
  column of every `H_k` has at most `m₀` nonzero blocks; and if `g ≤ ‖H′‖/√(sℓ)` then
  `‖H_k‖ ≤ 4‖H′‖√(ℓ/s)` for all `k`. With `g > 0` and `sℓ ≤ D`, and `m = 2^σ` the least power of
  two with `m ≥ m₀`: the subnormalization factors `α_k = mg` of the nonzero pieces sum to at most
  `7Dg`; every nonzero piece has a slot listing, and for every slot listing its `U_{H_k}` (Lemma 7's
  encoding with this `m`) is an exact `(mg, log₂ m + 1, 0)`-block encoding of `H_k`; and for every
  `η ∈ (0, 1/2)` with `b²Λ ≥ log(2Dm)`, for every nonzero piece and every slot listing, `U_{H_k}`,
  `U_{H_k}†` and their singly controlled versions are each implemented to error `η` with at most
  `c(N√(Λ/s) + b²Λ)` T gates and ancillas, `N = bD`.

The main theorem of part 3 will be `statementPart3 : FLAGGED.SingleQubitCliffordTApprox →
StatementPart3`: the proof applies Lemma 2 (p. 3), which is Tan's Lemma 4.3 (item TANUCU), proved
from the flagged worst-case single-qubit Clifford+T approximation
(`lean/QAlgLib/FLAGGED/SingleQubitCliffordT.lean`; owner's decision of 2026-12-07,
`items/FLAGGED_RESULTS.md`). Lemma 1 (p. 3), the Boolean lookups of `Π`, is item BOOLORCL's lookup, as in parts 1 and 2.

Not claimed: the remark after Eq. (14) that the last term is dominated by the first when
`b²Λ ≥ log(2Dm)` (a remark; Corollary 1 assumes `b²Λ ≥ log(2Dm)` and its proof uses it); the
T gates of the QSVT reflections (p. 17, not part of Lemma 7's statement); Lemma 6 itself, with its
probability `1 − δ` (its conclusions are hypotheses of Corollary 1, as printed); the paragraph after
Corollary 1 (`g = O(‖H′‖ log N/√D)` from Lemma 5, so `∑ α_k = O(√D log N ‖H′‖)`), which is not
part of the corollary.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Lemma 7's cost -/

/-- **`Λ = log₂(2b) + log₂(1/η)`** (Lemma 7, p. 8), with `b = 2^τ`. -/
def lam7 (τ : ℕ) (η : ℝ) : ℝ :=
  Real.logb 2 (2 * 2 ^ τ) + Real.logb 2 (1 / η)

/-- **Eq. (14)**: `b√(DmΛ) + b²Λ + √(Dm log(2Dm))`, with `b = 2^τ`, `D = 2^β`, `m = 2^σ` and the
natural logarithm in the last term. -/
def bound14L (σ β τ : ℕ) (Λ : ℝ) : ℝ :=
  (2 : ℝ) ^ τ * Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Λ) + ((2 : ℝ) ^ τ) ^ 2 * Λ +
    Real.sqrt ((2 : ℝ) ^ β * 2 ^ σ * Real.log (2 * 2 ^ β * 2 ^ σ))

/-- **Implemented to error `η` (Definition 1) with at most `c · bnd` T gates and ancillas**: a
Clifford+T program on the `n` qubits of `U` and `m` ancillas, of T-count `ℓ`, whose operator
implements `U` to error `η` (item CTMODEL's `EpsApprox`), with `ℓ ≤ c · bnd` and `m ≤ c · bnd`. -/
def CostApprox (c bnd η : ℝ) {n : ℕ} (U : Op n) : Prop :=
  ∃ ℓ m : ℕ, EpsApprox U η ℓ m ∧ (ℓ : ℝ) ≤ c * bnd ∧ (m : ℝ) ≤ c * bnd

/-- **Liu26 Lemma 7's cost, Eq. (14)**: there is a constant `c` such that for every nonzero
Hermitian `K` with `g > 0`, all blocks of norm at most `g` and at most `m = 2^σ` nonzero blocks in
every block column, every slot listing and every `η ∈ (0, 1/2)`: the query `U_K = F_S Π SELECT F_S`,
its inverse and the singly controlled versions of both are each implemented to error `η` in the
sense of Definition 1 with at most `c(b√(DmΛ) + b²Λ + √(Dm log(2Dm)))` T gates and ancillas,
`Λ = log₂(2b) + log₂(1/η)`. -/
def Lemma7Cost : Prop :=
  ∃ c : ℝ, ∀ (σ β τ : ℕ) (K : Op (β + τ)) (g : ℝ), K ≠ 0 → Kᴴ = K → 0 < g →
    (∀ I J, ‖blk K I J‖ ≤ g) → (∀ J, colCount K J ≤ 2 ^ σ) →
    ∀ row : Qubits σ → Qubits β → Option (Qubits β), SlotList K row →
    ∀ η : ℝ, 0 < η → η < 1 / 2 →
      CostApprox c (bound14L σ β τ (lam7 τ η)) η (uK (dilTab K g row) (addrMap row)) ∧
      CostApprox c (bound14L σ β τ (lam7 τ η)) η (uK (dilTab K g row) (addrMap row))ᴴ ∧
      CostApprox c (bound14L σ β τ (lam7 τ η)) η (controlled (uK (dilTab K g row) (addrMap row))) ∧
      CostApprox c (bound14L σ β τ (lam7 τ η)) η
        (controlled ((uK (dilTab K g row) (addrMap row))ᴴ))

/-! ## Corollary 1 -/

/-- **`ℓ = log(8Ns/δ)`** (Lemma 6, p. 7), with `N = 2^{β+τ}` and the natural logarithm. -/
def ell6 (β τ s : ℕ) (δ : ℝ) : ℝ :=
  Real.log (8 * 2 ^ (β + τ) * s / δ)

/-- **`m₀ = D/s + √(2Dℓ/s) + ℓ`** (Lemma 6, p. 7), with `D = 2^β`. -/
def m06 (β s : ℕ) (ℓ : ℝ) : ℝ :=
  (2 : ℝ) ^ β / s + Real.sqrt (2 * 2 ^ β * ℓ / s) + ℓ

open Classical in
/-- **Liu26 Corollary 1** (p. 8): there is a constant `c` such that the following holds. Let
`H′` be Hermitian with all blocks of norm at most `g > 0`, `s ≥ 1`, `δ ∈ (0, 1/2)`,
`ℓ = log(8Ns/δ)`, and let `H_1, …, H_s` be the pieces of an outcome `assign` of Lemma 6's random
split (each adjoint block pair and each diagonal block in one piece, zero blocks elsewhere) on which
all of Lemma 6's conclusions hold: each `H_k` is Hermitian, `∑_k H_k = H′`, Eq. (13) for every
piece, at most `m₀` nonzero blocks in every block row and block column of every piece, and
`‖H_k‖ ≤ 4‖H′‖√(ℓ/s)` for all `k` if `g ≤ ‖H′‖/√(sℓ)`. Suppose `sℓ ≤ D`, and let `m = 2^σ` be the
least power of two with `m ≥ m₀`. Then the subnormalization factors `α_k = mg` of the nonzero pieces
satisfy `∑_{k : H_k ≠ 0} α_k ≤ 7Dg`; every nonzero piece has a slot listing, and for every slot
listing Lemma 7's `U_{H_k}` is an exact `(mg, log₂ m + 1, 0)`-block encoding of `H_k`; and for every
`η ∈ (0, 1/2)` with `b²Λ ≥ log(2Dm)`, for every nonzero piece and every slot listing, the query to
`U_{H_k}`, its inverse and the singly controlled versions of both are each implemented to error `η`
with at most `c(N√(Λ/s) + b²Λ)` T gates and ancillas. -/
def Corollary1 : Prop :=
  ∃ c : ℝ, ∀ (σ β τ s : ℕ) (H' : Op (β + τ)) (assign : Qubits β → Qubits β → Fin s)
    (H : Fin s → Op (β + τ)) (g δ : ℝ),
    H'ᴴ = H' → (∀ I J, ‖blk H' I J‖ ≤ g) → 1 ≤ s → 0 < δ → δ < 1 / 2 →
    (∀ I J, assign I J = assign J I) →
    (∀ k I J, blk (H k) I J = if assign I J = k then blk H' I J else 0) →
    (∀ k, (H k)ᴴ = H k) → ∑ k, H k = H' →
    (∀ k, ‖H k‖ ≤ ‖H'‖ / s + ‖H'‖ * Real.sqrt (2 * ell6 β τ s δ / s) +
      2 / 3 * g * ell6 β τ s δ) →
    (∀ k J, (colCount (H k) J : ℝ) ≤ m06 β s (ell6 β τ s δ)) →
    (∀ k I, ((Finset.univ.filter fun J => blk (H k) I J ≠ 0).card : ℝ) ≤
      m06 β s (ell6 β τ s δ)) →
    (g ≤ ‖H'‖ / Real.sqrt (s * ell6 β τ s δ) →
      ∀ k, ‖H k‖ ≤ 4 * ‖H'‖ * Real.sqrt (ell6 β τ s δ / s)) →
    0 < g → (s : ℝ) * ell6 β τ s δ ≤ 2 ^ β →
    m06 β s (ell6 β τ s δ) ≤ 2 ^ σ → (∀ σ' < σ, (2 : ℝ) ^ σ' < m06 β s (ell6 β τ s δ)) →
    (∑ _k ∈ Finset.univ.filter (fun k => H k ≠ 0), (2 : ℝ) ^ σ * g) ≤ 7 * 2 ^ β * g ∧
    (∀ k, H k ≠ 0 →
      (∃ row : Qubits σ → Qubits β → Option (Qubits β), SlotList (H k) row) ∧
      ∀ row : Qubits σ → Qubits β → Option (Qubits β), SlotList (H k) row →
        BLOCKENC.IsBlockEncoding (2 ^ σ * g) (σ + 1) 0 (H k)
          (uK (dilTab (H k) g row) (addrMap row))) ∧
    ∀ η : ℝ, 0 < η → η < 1 / 2 →
      Real.log (2 * 2 ^ β * 2 ^ σ) ≤ ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η →
      ∀ k, H k ≠ 0 →
        ∀ row : Qubits σ → Qubits β → Option (Qubits β), SlotList (H k) row →
          CostApprox c ((2 : ℝ) ^ (β + τ) * Real.sqrt (lam7 τ η / s) + ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η)
            η (uK (dilTab (H k) g row) (addrMap row)) ∧
          CostApprox c ((2 : ℝ) ^ (β + τ) * Real.sqrt (lam7 τ η / s) + ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η)
            η (uK (dilTab (H k) g row) (addrMap row))ᴴ ∧
          CostApprox c ((2 : ℝ) ^ (β + τ) * Real.sqrt (lam7 τ η / s) + ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η)
            η (controlled (uK (dilTab (H k) g row) (addrMap row))) ∧
          CostApprox c ((2 : ℝ) ^ (β + τ) * Real.sqrt (lam7 τ η / s) + ((2 : ℝ) ^ τ) ^ 2 * lam7 τ η)
            η (controlled ((uK (dilTab (H k) g row) (addrMap row))ᴴ))

/-- **The statement of part 3 of item `LIUSELECT`**: Lemma 7's cost and Corollary 1. -/
def StatementPart3 : Prop :=
  Lemma7Cost ∧ Corollary1

end

end QAlgLib.LIUSELECT
