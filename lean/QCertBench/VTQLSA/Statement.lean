import QCertBench.VTQLSA.Model

/-!
# VTQLSA: the cost lines of CGJ Theorem 30's construction (statement)

Item `VTQLSA` (`items/VTQLSA/ITEM.md`), library block `vtqlsa`, scope option A (coordinating session,
2026-11-14). The definitions are in `QCertBench.VTQLSA.Model`. This file states; it proves nothing.
`QCertBench.VTQLSA.Main` proves `statement : Statement`.

## What is claimed

The cost lines that CGJ (arXiv:1804.01973v2) write and derive for the construction of Theorem 30, in uses of the
block-encoding `U` (with its inverse and controls), for the construction of `Model.lean`, which is fixed before `H`
and `U`:
* `Cost12`: Corollary 29's `W(λ, ε)` uses `O(α λ⁻¹ log²(1/(λε)))` (p. 33, (12));
* `CostGPE`: GPE with precision `2^{-k}` and accuracy `ε′` on `e^{iH}` uses `O(2^k log(1/ε′) (α + log(2^k/ε′)))`,
  CGJ's `O(α 2^k log(1/ε′))` "up to additive log factors" (p. 35);
* `CostStages`: `A_k` uses `O((α + 1) 2^k log²(2^k/ε′))`, and `t_k`, the uses of `A_k ⋯ A_1`,
  `O((α + 1) 2^k log²(κ/ε′))` (p. 36);
* `Cost14`: `T_max = t_m` is `O((α + 1) κ log²(κ/ε′))` and `O((α + 1) κ log²(κ log κ/ε))` (p. 36, (14)).

Every `O(·)` is a constant `C` chosen before everything else. The ranges are `κ ≥ 2`, `α > 0`, `ε ∈ (0, 1)`, and
`λ ∈ (0, 1/2]` for `W(λ, ε)` (Lemma 9 needs `κ = λ⁻¹ ≥ 2`). CGJ's `α` is `α + 1` in the lines for `A_k`, `t_k` and
`T_max`, which carry GPE's additive term (R12, issue VTQLSA-9).

## What is not claimed (`ITEM.md`, issues VTQLSA-1 to VTQLSA-9)

The correctness of Corollary 29, of the stages and of Theorem 30 ((13), (15), (16)), the final cost of Theorem 30,
gate counts and the `+ a` of CGJ's costs, and the remark on the cost of `(A′)†` (p. 35). Under the owner's rule 5 these
steps, which CGJ sketch or prove from Lemma 9 outside its hypotheses, stay out.
-/

namespace QCertBench.VTQLSA

/-- **CGJ (12)**, in uses of `U`: Corollary 29's `W(λ, ε)` uses at most `C α λ⁻¹ log²(1/(λε))`. -/
def Cost12 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a s : ℕ) (α αmax lam ε : ℝ), 0 < α → 0 < lam → lam ≤ 1 / 2 → 0 < ε → ε < 1 →
    ((corW a s α αmax lam ε).2.uses : ℝ) ≤ C * α * lam⁻¹ * Real.log (1 / (lam * ε)) ^ 2

/-- **CGJ p. 35, GPE's cost**, in uses of `U`: GPE with precision `2^{-k}` and accuracy `ε′` at stage `k` uses at
most `C 2^k log(1/ε′) (α + log(2^k/ε′))`. -/
def CostGPE : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a s : ℕ) (κ α ε : ℝ), 2 ≤ κ → 0 < α → 0 < ε → ε < 1 →
    ∀ j : Fin (numStages κ),
      ((gpeAlg a s κ α ε (j.val + 1)).uses : ℝ) ≤
        C * 2 ^ (j.val + 1) * Real.log (1 / epsPrime κ ε) *
          (α + Real.log (2 ^ (j.val + 1) / epsPrime κ ε))

/-- **CGJ p. 36, `A_k` and `t_k`**, in uses of `U`: stage `k` uses at most `C (α + 1) 2^k log²(2^k/ε′)`, and
`A_k ⋯ A_1` at most `C (α + 1) 2^k log²(κ/ε′)`. -/
def CostStages : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a s : ℕ) (κ α ε : ℝ), 2 ≤ κ → 0 < α → 0 < ε → ε < 1 →
    ∀ j : Fin (numStages κ),
      ((stageAlg a s κ α ε j).uses : ℝ) ≤
          C * (α + 1) * 2 ^ (j.val + 1) * Real.log (2 ^ (j.val + 1) / epsPrime κ ε) ^ 2 ∧
        (cumUses a s κ α ε (j.val + 1) : ℝ) ≤
          C * (α + 1) * 2 ^ (j.val + 1) * Real.log (κ / epsPrime κ ε) ^ 2

/-- **CGJ (14)**, in uses of `U`: `T_max`, the uses of `A_m ⋯ A_1`, is at most `C (α + 1) κ log²(κ/ε′)` and at most
`C (α + 1) κ log²(κ log κ/ε)`. -/
def Cost14 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a s : ℕ) (κ α ε : ℝ), 2 ≤ κ → 0 < α → 0 < ε → ε < 1 →
    (cumUses a s κ α ε (numStages κ) : ℝ) ≤ C * (α + 1) * κ * Real.log (κ / epsPrime κ ε) ^ 2 ∧
      (cumUses a s κ α ε (numStages κ) : ℝ) ≤ C * (α + 1) * κ * Real.log (κ * Real.log κ / ε) ^ 2

/-- **The statement of item `VTQLSA`.** -/
def Statement : Prop :=
  Cost12 ∧ CostGPE ∧ CostStages ∧ Cost14

end QCertBench.VTQLSA
