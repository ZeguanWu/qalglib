import QAlgLib.CTMODEL.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# TANUSYN: unitary synthesis with fewer T gates, Tan's Theorem 1.1 (statement)

Item `TANUSYN` (`items/TANUSYN/ITEM.md`), library block `tanusyn` (wave 12), the first target of family
`USYN`. This file defines the paper's `L` and states the two parts of the theorem; it proves nothing.
Every definition below is part of the frozen statement. The Clifford+T model is item `CTMODEL`'s.

## Source (formulas checked on rendered pages on 2026-12-08)

X. Tan, *Unitary synthesis with fewer T gates*, arXiv:2509.25702v1 (registry key `arxiv:2509.25702`,
library label `Tan25`), **Theorem 1.1** (p. 2, printed again on p. 10; proof in §4.2, pp. 10–11), with
**Definition 1.2** (p. 2):

* `ε > 0` is arbitrary, `L = n + log(1/ε)`, and `U ∈ U(2^n)` is any unitary;
* first part: `U` can be `ε`-approximated by a Clifford+T circuit using
  `O(2^{4n/3} · L^{2/3} + 2^n · L)` T gates and `O(2^{2n/3} · L^{1/3} + L)` ancillae;
* second part ("in particular"): for any positive integer `k ≤ (n − log₂ L)/3`, `U` can be
  `ε`-approximated by a Clifford+T circuit using `O(2^{(3n−k)/2} · √L)` T gates and
  `O(2^{(n+k)/2} · √L)` ancillae.

## Model (each point is a reading choice listed in `items/TANUSYN/ITEM.md`)

* **`U` is `ε`-approximated using `ℓ` T gates and `m` ancillae** is item `CTMODEL`'s `EpsApprox U ε ℓ m`:
  one program over `H`, `S`, `T` and `CNOT` on `n + m` wires, with exactly `ℓ` letters `T`, whose operator
  `V` satisfies `‖V (I ⊗ |0^m⟩) − U ⊗ |0^m⟩‖ ≤ ε` (operator norm, global phase included). All `m` extra
  qubits are counted: the ancillas of `V` in Definition 1.2 and those of its exact implementation.
* **`O(…)`**: in each part one constant `C`, chosen before `n`, `ε`, `k` and `U`, bounds both the T gates
  and the ancillas.
* **`log` is `log₂`** in `L`. The proof's `L = k + log(1/δ)` with `δ = ε · 2^{−(n−k)}/2` (p. 11) fits base
  `2` only, up to an additive `1`. The theorem prints the base of `log₂ L`.
* **`n ≥ 2`.** The theorem prints no range for `n`. Its proof needs a `k` with `1 ≤ k ≤ n − 1`, and
  Theorem 3.5, which it starts from, is proved from `n = 2` on. So it does not cover `n = 1`.
* **`0 < ε < 2`.** The theorem prints "`ε > 0`". For `ε > 2^n` its `L` is negative and the bounds have no
  meaning. For `ε ≥ 2` there is nothing to prove: the empty circuit `ε`-approximates every unitary
  (`Sanity.lean`). For `ε < 2` the proof's bounds (8) and (9) apply: `L > n − 1 ≥ 1` and `δ < 1/2`.
* **Every `L` in the first part.** For `L ≤ 2^n` the proof sets `k = ⌊(n − log₂ L)/3⌋` (p. 11). For
  `2^{n−3} < L < 2^n` this is `0`, and `k` has to be positive. The claim keeps these `L`, because the
  paper's own bounds give the stated counts there: (8) and (9), which hold for every `k` with
  `1 ≤ k ≤ n − 1`, at `k = 1`, since `2^{(n+1)/2} √L < 4L`; and also the count of §3.1 (p. 6), the same
  construction without grouping.
* **The condition on `k`** is the theorem's, `k ≤ (n − log₂ L)/3`. The proof prints `/2` once (p. 11), a
  misprint: the inequality it restates, `2^{(n+k)/2} √L ≥ 4^k L`, gives `/3`.
* **The second part is a claim of its own.** The paper calls it a special case, but for small `k` it uses
  fewer ancillas than the first part, so the first part does not give it. It allows some `k` only if
  `L ≤ 2^{n−3}`, so it does not give the first part either.

## Claims

`MainBound` and `TradeOff`, the two parts of Theorem 1.1. The main theorem is
`statement : FLAGGED.SingleQubitCliffordTApprox → Statement`: the proof applies Tan's Lemma 4.3, which item
`TANUCU` proves from the flagged single-qubit synthesis (Tan's Lemma 2.4; owner's decision of 2026-12-07,
`items/FLAGGED_RESULTS.md`).
-/

namespace QAlgLib.TANUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-- **Tan25 Theorem 1.1's `L = n + log(1/ε)`**, with the logarithm to base `2`. -/
def bigL (n : ℕ) (ε : ℝ) : ℝ :=
  n + Real.logb 2 (1 / ε)

/-- **Tan25 Theorem 1.1, first part**: there is an absolute constant `C` such that for all `n ≥ 2`,
`0 < ε < 2` and `U ∈ U(2^n)`, with `L = n + log₂(1/ε)`, some Clifford+T circuit `ε`-approximates `U` with
at most `C (2^{4n/3} L^{2/3} + 2^n L)` T gates and at most `C (2^{2n/3} L^{1/3} + L)` clean ancillas. -/
def MainBound : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 2 →
    ∀ U ∈ unitaryGroup (Qubits n) ℂ,
      ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧
        (ℓ : ℝ) ≤
          C * ((2 : ℝ) ^ (4 * (n : ℝ) / 3) * bigL n ε ^ ((2 : ℝ) / 3) + 2 ^ n * bigL n ε) ∧
        (m : ℝ) ≤ C * ((2 : ℝ) ^ (2 * (n : ℝ) / 3) * bigL n ε ^ ((1 : ℝ) / 3) + bigL n ε)

/-- **Tan25 Theorem 1.1, second part** (the trade-off between ancillas and T gates): there is an absolute
constant `C` such that for all `n ≥ 2`, `0 < ε < 2` and `U ∈ U(2^n)`, with `L = n + log₂(1/ε)`, and for
every positive integer `k ≤ (n − log₂ L)/3`, some Clifford+T circuit `ε`-approximates `U` with at most
`C · 2^{(3n−k)/2} √L` T gates and at most `C · 2^{(n+k)/2} √L` clean ancillas. -/
def TradeOff : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 2 →
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ((n : ℝ) - Real.logb 2 (bigL n ε)) / 3 →
      ∀ U ∈ unitaryGroup (Qubits n) ℂ,
        ∃ ℓ m : ℕ, EpsApprox U ε ℓ m ∧
          (ℓ : ℝ) ≤ C * ((2 : ℝ) ^ ((3 * (n : ℝ) - k) / 2) * Real.sqrt (bigL n ε)) ∧
          (m : ℝ) ≤ C * ((2 : ℝ) ^ (((n : ℝ) + k) / 2) * Real.sqrt (bigL n ε))

/-- **The statement of item `TANUSYN`** (block `tanusyn`): Tan25 Theorem 1.1. -/
def Statement : Prop :=
  MainBound ∧ TradeOff

end

end QAlgLib.TANUSYN
