import QAlgLib.BLOCKENC.Model
import QAlgLib.COUNT.Defs

/-!
# BLOCKFLAT: simultaneous block flattening of a unitary (statement)

Item `BLOCKFLAT` (`items/BLOCKFLAT/ITEM.md`), library block `blockflat` (wave 12), family `USYN`, an
input of Yuan–Zhang–Zi Theorem I.1 (block `yzzusyn`) and of block `blockdil`. This file defines and
states; it proves nothing. Every definition below is part of the frozen statement.

## Source (read on rendered pages on 2026-12-08, restated here in our words)

P. Yuan, S. Zhang and W. Zi, arXiv:2608.17846v2 (registry key `arxiv:2608.17846`, library label
`YZZ26`), §III, pp. 3–4: **Lemma III.1** with its setup, Eqs. (12)–(15).

* **Setup**, p. 3. Fix `1 ≤ k ≤ n` and put `r = n − k`, `d = 2^n`, `b = 2^k`, `D = d/b = 2^r` (12).
  The computational basis is split into `D` consecutive blocks of `b` labels: a basis state is
  `|J, y⟩`, with the block address `0 ≤ J < D` and the position `0 ≤ y < b` inside the block.
  `P_I : ℂ^d → ℂ^b` is given by `P_I|J, y⟩ = δ_{IJ}|y⟩` (13), and the `(I, J)`-block of a `d × d`
  matrix `V` is `P_I V P_J†`.
* **Lemma III.1**, p. 3. For every `U ∈ U(d)` there are Boolean phase oracles `D₁, D₂ ∈ U(d)` such
  that every block of `V = H_d D₁ U D₂ H_d` (14) satisfies
  `‖P_I V P_J†‖ ≤ g := min{1, C_flat √(b/d) log(2d)}` (15), for `0 ≤ I, J < D`, with
  `C_flat = 16 ln 2`.
* **Notation.** p. 2: `‖A‖` is the operator norm, the maximum of `‖Ax‖₂` over `‖x‖₂ = 1`, and the
  `n`-qubit Walsh transform is `H_d = H^{⊗n}`, with `H` the Hadamard gate and `d = 2^n`. p. 3, Lemma
  II.3: an `n`-qubit Boolean phase oracle is a diagonal unitary whose diagonal entries are all `±1`.
* **The logarithm in (15) is base 2.** p. 1: "All logarithms are base two". The last lines of the
  proof (p. 4) agree: they rewrite `16 √(b/d) ln(2d)` as `(16 ln 2) √(b/d) log(2d)`. (`ln` in
  `C_flat = 16 ln 2` is natural.)

## Modeling choices (reading choices R1–R7 in `ITEM.md`)

* **Scope** (R1): Lemma III.1 and nothing else. It is a statement about matrices: no circuit, no
  cost, and no claim about how the signs are found (issue USYN-13 (iv)).
* **Parameters** (R2): `n = r + k` with `k ≥ 1` and any `r ≥ 0`, which is `1 ≤ k ≤ n`, `r = n − k`.
* **Registers and blocks** (R3): item `CIRCUIT`'s basis labels `Qubits n` and operators `Op n`. The
  label `|J, y⟩` is `Fin.append J y`: the block address `J : Qubits r` is on the first `r` wires and
  the position `y : Qubits k` on the last `k`, so `|J, y⟩` encodes the integer `J·b + y`. `P_I†` is
  item `BLOCKENC`'s matrix `|I⟩ ⊗ I_b` (`ancIn k (ket I)`).
* **`H_d`** (R4) is item `COUNT`'s `walsh n`, the operator of a Hadamard gate on each of `n` wires.
* **Boolean phase oracles** (R5): `Matrix.diagonal σ` with every `σ x` equal to `1` or `−1`. Item
  `BOOLORCL`, which is on its own branch (`item-boolorcl`), writes them the same way.
* **The bound** (R6): `Real.logb 2` for the logarithm in (15), `Real.log 2` for `ln 2` in `C_flat`.
* **Norm** (R7): Mathlib's `ℓ² → ℓ²` operator norm of matrices (`Matrix.Norms.L2Operator`).

Auto-approved 2026-12-08 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QAlgLib.BLOCKFLAT

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **YZZ26 Eq. (13)**: the `b × d` matrix of `P_I : ℂ^d → ℂ^b`, `P_I|J, y⟩ = δ_{IJ}|y⟩`, for
`d = 2^{r+k}` and `b = 2^k`. It is the adjoint of item `BLOCKENC`'s `|I⟩ ⊗ I_b`. -/
def blockSel {r : ℕ} (k : ℕ) (I : Qubits r) : Matrix (Qubits k) (Qubits (r + k)) ℂ :=
  (BLOCKENC.ancIn k (ket I))ᴴ

/-- **The `(I, J)`-block of `V`** (YZZ26 p. 3, after (13)): the `b × b` matrix `P_I V P_J†`. -/
def blockIJ {r k : ℕ} (V : Op (r + k)) (I J : Qubits r) : Op k :=
  blockSel k I * V * (blockSel k J)ᴴ

/-- **A Boolean phase oracle** on `n` qubits (YZZ26 Lemma II.3): a diagonal matrix whose diagonal
entries are all `1` or `−1`. Such a matrix is unitary. -/
def IsPhaseOracle {n : ℕ} (D : Op n) : Prop :=
  ∃ σ : Qubits n → ℂ, (∀ x, σ x = 1 ∨ σ x = -1) ∧ D = Matrix.diagonal σ

/-- **YZZ26 Eq. (14)**: `V = H_d D₁ U D₂ H_d`, with the `n`-qubit Walsh transform `H_d = H^{⊗n}`. -/
def flattened {n : ℕ} (D₁ U D₂ : Op n) : Op n :=
  COUNT.walsh n * D₁ * U * D₂ * COUNT.walsh n

/-- **YZZ26 Lemma III.1**: `C_flat = 16 ln 2`, with the natural logarithm. -/
def Cflat : ℝ :=
  16 * Real.log 2

/-- **YZZ26 Eq. (15)**: `g = min{1, C_flat √(b/d) log₂(2d)}` for `d = 2^n` and `b = 2^k`. -/
def flatBound (n k : ℕ) : ℝ :=
  min 1 (Cflat * √((2 : ℝ) ^ k / 2 ^ n) * Real.logb 2 (2 * 2 ^ n))

/-- **YZZ26 Lemma III.1.** Let `n = r + k` with `k ≥ 1`, `d = 2^n`, `b = 2^k` and `D = 2^r`. For
every `U ∈ U(d)` there are Boolean phase oracles `D₁`, `D₂` such that every block of
`V = H_d D₁ U D₂ H_d` satisfies `‖P_I V P_J†‖ ≤ g = min{1, C_flat √(b/d) log₂(2d)}`, for all
`0 ≤ I, J < D`. -/
def LemmaIII1 : Prop :=
  ∀ r k : ℕ, 1 ≤ k → ∀ U ∈ unitaryGroup (Qubits (r + k)) ℂ,
    ∃ D₁ D₂ : Op (r + k), IsPhaseOracle D₁ ∧ IsPhaseOracle D₂ ∧
      ∀ I J : Qubits r, ‖blockIJ (flattened D₁ U D₂) I J‖ ≤ flatBound (r + k) k

/-- **The statement of item `BLOCKFLAT`** (block `blockflat`). -/
def Statement : Prop :=
  LemmaIII1

end

end QAlgLib.BLOCKFLAT
