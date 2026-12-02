import QCertBench.MEANSUBG.Model

/-!
# MEANSUBG: Kothari–O'Donnell's `O(n)` mean estimator under a known standard-deviation bound
(statement)

Item `MEANSUBG`, block `meansubg` (family MEAN), scope (a) of the size check (`ITEM.md`, R1):
KO (arXiv:2208.07544v1) §4.1, Lemmas 4.2, 4.3 and 4.6 with their proofs, and the median of repeated
runs from Theorem 1.1's parenthetical (p. 2), on item KODIST's Theorem 1.3 and item MEDIAN.
The algorithms are in `Model.lean`. This file states; it proves nothing.

Quoted (rendered pages 26–30 and 2):
* Problem 2: "Input: Parameter `0 < ε ≤ 1`, and preliminary estimate `μ̂ ∈ [−1, 1]`. Promise:
  `s ≤ 1`; and, either (i) `|μ̂ − μ| ≤ cε` or else (ii) `ε ≤ |μ̂ − μ| ≤ 2ε` holds. Output: Which of
  (i) or (ii) holds." Lemma 4.2: "We can solve Problem 2 with `O(1/ε)` queries to the code for `y`."
* Problem 3: "Input: Parameter `0 < ε ≤ 1`. Promise: `s ≤ 1`. Output: An estimate `μ̂` such that
  `|μ̂ − μ| ≤ ε`." Lemma 4.3: "We can solve Problem 3 with `O(1/ε)` queries to the code for `y`."
* Problem 6: "Input: Positive integer `n`, and parameter `σ_bound ≥ 0`. Promise: `σ ≤ σ_bound`.
  Output: An estimate `μ̂` such that `|μ̂ − μ| ≤ σ_bound/n`." Lemma 4.6: "We can solve Problem 6
  with `O(n)` queries to the code for `y`."
* "we are trying to solve the given problem with success probability at least 2/3" (p. 25).
* Theorem 1.1: "(By repeating the algorithm `O(log 1/δ)` times and taking the median, one can
  reduce the '1/3' to any `δ > 0`.)"

Reading choices (`ITEM.md`): `c = 1/2` (Theorem 1.3); "queries to the code" are calls of `P` or `Y`
in any form, counted by `maxQueries` on every run; `O(·)` is `∃ C` chosen before everything else;
the algorithms are fixed from the public data (`a, g, b, c, dec`, `ε`, `μ̂`, `σ_bound`, `n`, `t`)
before the boxes; success probabilities are `probOf` with the boxes `boxes a g b c P Y`.
-/

namespace QCertBench.MEANSUBG

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS QCertBench.KODIST
  QCertBench.ADAPTIVE

noncomputable section

/-- **KO Lemma 4.2 (Problem 2)** with `c = 1/2`: the test answers "near" (`0`) with probability at
least `2/3` in case (i) and "far" (`1`) with probability at least `2/3` in case (ii), with at most
`C/ε` calls of the code on every run. -/
def Problem2 : Prop :=
  ∃ C : ℝ, ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (ε μhat : ℝ) (P : Op (a + g))
    (Y : Op (a + (b + c))) (p : Qubits a → ℝ) (code : Qubits a → Qubits b),
    0 < ε → ε ≤ 1 → |μhat| ≤ 1 → IsSynthesizer a g P p → IsValueOracle a b c Y code →
    secondMoment p (value dec code) ≤ 1 →
    (|mean p (value dec code) - μhat| ≤ ε / 2 →
      2 / 3 ≤ (testAlg a g b c dec μhat ε).probOf (boxes a g b c P Y) (· = 0)) ∧
    (ε ≤ |mean p (value dec code) - μhat| → |mean p (value dec code) - μhat| ≤ 2 * ε →
      2 / 3 ≤ (testAlg a g b c dec μhat ε).probOf (boxes a g b c P Y) (· = 1)) ∧
    ((testAlg a g b c dec μhat ε).maxQueries : ℝ) ≤ C / ε

/-- **KO Lemma 4.3 (Problem 3)**: for `0 < ε ≤ 1` and `s ≤ 1`, the search (`D = 24`) returns an
estimate within `ε` of `μ` with probability at least `2/3`, with at most `C/ε` calls of the code
on every run. -/
def Problem3 : Prop :=
  ∃ C : ℝ, ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (ε : ℝ) (P : Op (a + g))
    (Y : Op (a + (b + c))) (p : Qubits a → ℝ) (code : Qubits a → Qubits b),
    0 < ε → ε ≤ 1 → IsSynthesizer a g P p → IsValueOracle a b c Y code →
    secondMoment p (value dec code) ≤ 1 →
    2 / 3 ≤ (est3 a g b c dec 24 ε).probOf (boxes a g b c P Y)
      (fun x => |x - mean p (value dec code)| ≤ ε) ∧
    ((est3 a g b c dec 24 ε).maxQueries : ℝ) ≤ C / ε

/-- **KO Lemma 4.6 (Problem 6)**: for a positive integer `n` and `σ ≤ σ_bound`, the estimate is
within `σ_bound/n` of `μ` with probability at least `2/3`, with at most `C n` calls of the code on
every run. -/
def Problem6 : Prop :=
  ∃ C : ℝ, ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (σb : ℝ) (n : ℕ) (P : Op (a + g))
    (Y : Op (a + (b + c))) (p : Qubits a → ℝ) (code : Qubits a → Qubits b),
    0 < n → 0 ≤ σb → IsSynthesizer a g P p → IsValueOracle a b c Y code →
    variance p (value dec code) ≤ σb ^ 2 →
    2 / 3 ≤ (est6 a g b c dec σb n).probOf (boxes a g b c P Y)
      (fun x => |x - mean p (value dec code)| ≤ σb / n) ∧
    ((est6 a g b c dec σb n).maxQueries : ℝ) ≤ C * n

/-- **The median of repeated runs** (Theorem 1.1's parenthetical, for Problem 6's estimator): with
`t ≥ C₁ log(1/δ)` runs, the median is within `σ_bound/n` of `μ` with probability at least `1 − δ`,
with at most `t · C₂ n` calls of the code on every run. -/
def MedianBoost : Prop :=
  ∃ C₁ C₂ : ℝ, ∀ δ : ℝ, 0 < δ → ∀ t : ℕ, C₁ * Real.log (1 / δ) ≤ t →
    ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (σb : ℝ) (n : ℕ) (P : Op (a + g))
      (Y : Op (a + (b + c))) (p : Qubits a → ℝ) (code : Qubits a → Qubits b),
      0 < n → 0 ≤ σb → IsSynthesizer a g P p → IsValueOracle a b c Y code →
      variance p (value dec code) ≤ σb ^ 2 →
      1 - δ ≤ (medianAlg a g b c dec σb n t).probOf (boxes a g b c P Y)
        (fun x => |x - mean p (value dec code)| ≤ σb / n) ∧
      ((medianAlg a g b c dec σb n t).maxQueries : ℝ) ≤ t * (C₂ * n)

/-- The statement of item `MEANSUBG`. -/
def Statement : Prop :=
  Problem2 ∧ Problem3 ∧ Problem6 ∧ MedianBoost

end

end QCertBench.MEANSUBG
