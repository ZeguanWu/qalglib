import QAlgLib.CTMODEL.Statement
import QAlgLib.RECURSIVECSD.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# TANUCU: the T-count of multi-controlled `k`-qubit unitaries (statement)

Item `TANUCU` (`items/TANUCU/ITEM.md`), library block `tanucu` (wave 12), family `USYN`. This file
defines the bound and states the claim; it proves nothing. Every definition below is part of the
frozen statement. The Clifford+T model is item `CTMODEL`'s, the operator `W` is item
`RECURSIVECSD`'s `ucOp`.

## Source (formulas checked on rendered pages on 2026-12-08)

X. Tan, *Unitary synthesis with fewer T gates*, arXiv:2509.25702v1 (registry key
`arxiv:2509.25702`, library label `Tan25`), **Lemma 4.3** (p. 9; proof on pp. 9–10):

* `k` is a positive integer smaller than `n`, and `ε > 0` is arbitrary;
* `W = ∑_{x ∈ {0,1}^{n−k}} |x⟩⟨x| ⊗ V_x`, with `V_x ∈ U(2^k)`: a multi-controlled `k`-qubit unitary
  that targets the last `k` qubits;
* then some `W̃ ∈ U(2^{n+1})` implements `W` to error `ε` and admits an exact Clifford+T
  implementation using `O(2^{(n+k)/2} √(k + log(1/ε)) + 4^k (k + log(1/ε)))` T gates and ancillae.

## Model (each point is a reading choice listed in `items/TANUCU/ITEM.md`)

* **`n` is `c + k`**, with `c = n − k ≥ 1` control qubits first and the `k` target qubits last, as
  printed. `W` is `RECURSIVECSD.ucOp V`, with every `V x` in `U(2^k)`.
* **The conclusion has the printed two stages.** `TanApprox W ε ℓ 1 M` (item `CTMODEL`, Tan25
  Definition 1.2 with its counts) says two things. Some unitary `W̃` on `n + 1` qubits implements `W`
  to error `ε`: `W̃(ψ ⊗ |0⟩)` is within `ε‖ψ‖` of `(Wψ) ⊗ |0⟩` for every `ψ`, where the extra qubit is
  the last wire. And one program with `ℓ` `T` letters implements `W̃` exactly with `M` further
  ancillas, which start in `|0⟩` and come back to `|0⟩` jointly with the output. The global phase
  counts in the error.
* **`O(…)`**: one constant `C`, chosen before `c`, `k`, `V` and `ε`, bounds both `ℓ` and `M` by
  `C · ucuBound n k ε`. The qubit `n + 1` is not in `M`, as printed (it adds one; `Sanity.lean`).
* **`0 < ε < 1`.** The lemma prints "any `ε > 0`". For `ε > 2^k` the printed expression has no
  meaning: `k + log(1/ε)` is negative. As `ε` approaches `2^k` the expression tends to `0`, but the
  count in the proof does not: Lemma 4.1 with `m = 2(2^k − 1)` factors uses at least one letter for
  each. So the proof does not give "any `ε > 0`"; it gives the printed bound for `ε ≤ 2^{k−1}`, where
  `k + log₂(1/ε)` is at least `1`. The claim is stated for `ε < 1`, the range for which the papers
  that use the lemma quote it: Yuan–Zhang–Zi (arXiv:2608.17846v2) Lemma II.2 for `ε ∈ (0, 1)`, Liu et
  al. (arXiv:2610.18589v1) Lemma 2 for `(0, 1/2)`. Errors of `1` or more are left out.
* **`log` is `log₂`.** For `ε < 1` both terms of `k + log(1/ε)` are nonnegative, so another base
  changes only the constant.

## Claim

`TanLemma43`. The main theorem is `statement : FLAGGED.SingleQubitCliffordTApprox → Statement`: the
proof applies Tan's Lemma 4.1, which item `TANPROD` proves from the flagged single-qubit synthesis
(Tan's Lemma 2.4; owner's decision of 2026-12-07, `items/FLAGGED_RESULTS.md`).

Tan's Corollary 3.6 (p. 6), a separate bound for `k = 1`, is not claimed here.
-/

namespace QAlgLib.TANUCU

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-- **Tan25 Lemma 4.3's bound** `2^{(n+k)/2} √(k + log(1/ε)) + 4^k (k + log(1/ε))`, with the
logarithm to base `2`. -/
def ucuBound (n k : ℕ) (ε : ℝ) : ℝ :=
  (2 : ℝ) ^ (((n : ℝ) + k) / 2) * Real.sqrt (k + Real.logb 2 (1 / ε)) +
    4 ^ k * (k + Real.logb 2 (1 / ε))

/-- **Tan25 Lemma 4.3**: there is an absolute constant `C` such that for `n = c + k` with `c, k ≥ 1`,
all `V_x ∈ U(2^k)` (`x ∈ {0,1}^c`) and every `0 < ε < 1`, some unitary `W̃` on `n + 1` qubits
implements `W = ∑_x |x⟩⟨x| ⊗ V_x` to error `ε` and has an exact Clifford+T implementation with at most
`C · ucuBound n k ε` T gates and at most `C · ucuBound n k ε` clean ancillas. -/
def TanLemma43 : Prop :=
  ∃ C : ℝ, ∀ c k : ℕ, 1 ≤ c → 1 ≤ k →
    ∀ V : Qubits c → Op k, (∀ x, V x ∈ unitaryGroup (Qubits k) ℂ) →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ ℓ M : ℕ, TanApprox (RECURSIVECSD.ucOp V) ε ℓ 1 M ∧
          (ℓ : ℝ) ≤ C * ucuBound (c + k) k ε ∧ (M : ℝ) ≤ C * ucuBound (c + k) k ε

/-- **The statement of item `TANUCU`** (block `tanucu`). -/
def Statement : Prop :=
  TanLemma43

end

end QAlgLib.TANUCU
