import QAlgLib.CTMODEL.Statement
import QAlgLib.FLAGGED.SingleQubitCliffordT

/-!
# LIUUSYN: unitary synthesis using residual refinement, Liu et al. Theorem 4 (statement)

Item `LIUUSYN` (`items/LIUUSYN/ITEM.md`), library block `liuusyn` (wave 12), one of the four main
targets of family `USYN`. This file defines and states; it proves nothing. Every definition below
is part of the frozen statement. The Clifford+T model is item `CTMODEL`'s.

## Source (formulas checked on rendered pages on 2026-12-10, restated here in our words)

Diyi Liu, Shuchen Zhu, Wibe Albert de Jong, Di Fang, David Williams-Young and Chao Yang,
*T-efficient unitary synthesis via block-sparse Hamiltonian simulation*, arXiv:2610.18589v1
(registry key `arxiv:2610.18589`, library label `Liu26`).

* **Theorem 4**, p. 11, with **Eq. (16)**: there is an absolute constant `n₀` such that for every
  `n ≥ n₀`, every `U ∈ U(N)` and every `ε ∈ (0, 1/2)` with `L = n + log₂(1/ε) ≤ N`, there is a
  Clifford+T circuit that implements `U` to error `ε` with `O(n³(N^{8/7} L^{3/7} + N L))` T gates
  (16) and `O(nN)` ancillas. Here `N = 2^n` (p. 2).
* **Definition 1**, p. 3: a unitary `Ũ` on `n + m` qubits implements `U ∈ U(2^n)` to error `ε` if
  `‖Ũ(|0^m⟩ ⊗ I) − |0^m⟩ ⊗ U‖ ≤ ε`, the ancillas written first; its T-count is the number of T gates
  of a Clifford+T circuit for `Ũ`, and `m` is its number of ancillas.
* **The proof**: Algorithm 2 (p. 11) and Algorithm 4 (p. 23); App. E1–E3, pp. 21–25, with the
  residual and its principal logarithm (§VI, p. 10). App. E4 (Proposition 1, the computability of
  the compiler) is not part of Theorem 4.
* **Conventions**, pp. 2–3: `‖·‖` is the operator norm; logarithms are natural unless written
  `log₂`; `Õ` and `Ω̃` hide factors polynomial in `n` only (Theorem 4 writes its factors of `n`
  explicitly).

## How the statement reads it (each point is a reading choice in `ITEM.md`)

* **Scope** (R1): Theorem 4 with both counts. Not claimed: Theorem 3 (the paper's other upper
  bound, p. 9), Theorem 5 and Definition 3 (the lower bound in the paper's sequential block-SELECT
  model), Proposition 1 (classical
  computability of the compiler), the classical running time and the expected number of trials of
  Algorithm 4 ("Classical trials", p. 24), and the remarks after Theorem 4 (p. 11) and in App. E3
  ("Comparison of precision dependence", p. 25).
* **Implements to error `ε`** (R2) is item `CTMODEL`'s `EpsApprox U ε ℓ m`: one program over the
  letters `H`, `S`, `T`, `CNOT` on `n + m` wires, with exactly `ℓ` letters `T`, whose operator `Ũ`
  satisfies `‖Ũ J − J U‖ ≤ ε` with `J|x⟩ = |x⟩|0^m⟩` (Definition 1 with the ancillas written last,
  a relabeling of wires; operator norm; the global phase counts). All `m` extra qubits start in
  `|0⟩` and must return to `|0⟩` jointly with the output ("clean ancillas", p. 3); `m` counts all of
  them (issue USYN-10), the catalyst of p. 10 included.
* **`O(…)` and `n₀`** (R3): one constant `C` bounds both counts; `n₀` and `C` are chosen first,
  before `n`, `U` and `ε` (`∃ n₀ C, ∀ n ≥ n₀, …`). The paper gives no value for either (issue
  USYN-16 (i)); the statement asserts that they exist.
* **Form of the bound** (R4): Eq. (16) as printed, `n³(N^{8/7}L^{3/7} + NL)` with real powers, and
  `nN` for the ancillas.
* **Range** (R5): `n ≥ n₀`, `0 < ε < 1/2` and `L = n + log₂(1/ε) ≤ N`, as printed.
* **`log₂`** (R6) in `L`, as printed.
* **Every unitary `U`** (R7): the circuit may depend on `U` and `ε`; it is found by classical
  preprocessing (matrix logarithms, random similarities, random splits, qDRIFT samples, rounding),
  whose cost the paper does not count. The statement asserts that the circuit exists.
* **Randomness** (R8): the random choices of Algorithm 4 serve, in the proof, to show that good data
  exist (each test passes with positive probability); the circuit is fixed once chosen, so no
  failure probability appears in the statement (issue USYN-16 (iii)). The cost bound covers that
  one circuit: there are no runs to average over.
* **Flagged input** (R9): the proof synthesizes single-qubit gates by Eq. (3) (the rotations of
  QSVT, the catalyst and the global phase). Its queries are rounded Lemma 9 encodings, exact given
  the catalyst, which use no Eq. (3). By the owner's decision of 2026-12-07 Eq. (3) is the explicit
  hypothesis `FLAGGED.SingleQubitCliffordTApprox` (`items/FLAGGED_RESULTS.md`), taken once by
  `Statement`.

Auto-approved 2026-12-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-- **`L = n + log₂(1/ε)`** (Liu26 Theorem 4, p. 11), the number of qubits plus the requested bits
of accuracy. -/
def bigL (n : ℕ) (ε : ℝ) : ℝ :=
  n + Real.logb 2 (1 / ε)

/-- **Eq. (16)**: `n³(N^{8/7} L^{3/7} + N L)` with `N = 2^n` and `L = bigL n ε`. -/
def bound16 (n : ℕ) (ε : ℝ) : ℝ :=
  (n : ℝ) ^ 3 *
    (((2 : ℝ) ^ n) ^ ((8 : ℝ) / 7) * bigL n ε ^ ((3 : ℝ) / 7) + (2 : ℝ) ^ n * bigL n ε)

/-- **Liu26 Theorem 4** (p. 11): there are absolute constants `n₀` and `C` such that for every
`n ≥ n₀`, every `U ∈ U(2^n)` and every `ε ∈ (0, 1/2)` with `L = n + log₂(1/ε) ≤ 2^n`, some
Clifford+T circuit implements `U` to error `ε` (Definition 1, clean ancillas) with at most
`C n³(N^{8/7}L^{3/7} + NL)` T gates (Eq. (16)) and at most `C nN` ancillas, `N = 2^n`. -/
def Theorem4 : Prop :=
  ∃ (n₀ : ℕ) (C : ℝ), ∀ n : ℕ, n₀ ≤ n → ∀ U ∈ unitaryGroup (Qubits n) ℂ,
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → bigL n ε ≤ 2 ^ n →
      ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧ (ℓ : ℝ) ≤ C * bound16 n ε ∧
        (m : ℝ) ≤ C * ((n : ℝ) * 2 ^ n)

/-- **The statement of item `LIUUSYN`** (block `liuusyn`): Liu26 Theorem 4 under the flagged
hypothesis for single-qubit synthesis (Eq. (3)). -/
def Statement : Prop :=
  FLAGGED.SingleQubitCliffordTApprox → Theorem4

end

end QAlgLib.LIUUSYN
