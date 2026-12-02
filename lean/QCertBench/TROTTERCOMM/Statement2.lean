import QCertBench.TROTTERCOMM.Statement

/-!
# TROTTERCOMM: Trotter error with commutator scaling, the additive error (statement, second reading)

Item `TROTTERCOMM` (`items/TROTTERCOMM/ITEM.md`), library block `trottercomm`. This is the item's
target since 2026-11-11 (reading R13 in `ITEM.md`). It supersedes the first reading
`QCertBench.TROTTERCOMM.Statement`, which stays frozen and unedited (AGENTS.md rule 1). This file
states; it proves nothing. `QCertBench.TROTTERCOMM.Main` proves `statement2 : Statement2`.

## Why a second reading

The first reading also stated Theorem 11's bound on the multiplicative error `ℳ(t)` and Corollary 12.
CSTWZ19 proves neither: App. C details the additive error only and says the multiplicative bound is
"similar to the additive bound" (p. 53; issue TROTTER-3), and Corollary 12 (p. 22) has no proof
(issue TC-1). Under the owner's auto-approval defaults (AGENTS.md §3 step 2: a claim the source asserts
without proof stays out, "including 'the other cases can be proven similarly'"), the coordinating
session's scope answer took both out of the target. That answer crossed the first freeze, so the
narrower reading is this new file. Both excluded claims are recorded as issues (rule 5) with their
derivations, as owner looks.

## Source

A. M. Childs, Y. Su, M. C. Tran, N. Wiebe, S. Zhu, *A theory of Trotter error*,
arXiv:1912.08854v3 (`CSTWZ19`), p. 22, Theorem 11, (54)–(55), for the additive Trotter error "defined
… by `𝒮(t) = e^{tH} + 𝒜(t)`"; the proof in App. C, pp. 51–54; the standing assumption
`|a_{(υ,γ)}| ≤ 1` (p. 13). Checked on rendered pages 13, 21, 22 and 51–54 (2026-11-11).

## Model

As in `QCertBench.TROTTERCOMM.Statement` (its header records the model): item TROTTER's
`productFormula` and `IsOrder`, `α̃_comm` as `alphaTilde`, anti-Hermitian as `(H γ)ᴴ = −H γ`, `p ≥ 1`
(the implicit positive order), `t ≥ 0` (as printed), and the explicit constant `2Υ^{p+1}/(p+1)` of
App. C's chain (188)/(189) with (190)–(191), with the printed exponent `2tΥ∑_γ‖H_γ‖`.
-/

namespace QCertBench.TROTTERCOMM

open Matrix
open scoped Matrix.Norms.L2Operator
open QCertBench.TROTTER (productFormula IsOrder)

/-- **CSTWZ Theorem 11, the additive error** ((54)–(55) for `𝒜`), with the constant of its proof
(App. C, (188)–(191)). For `p ≥ 1` and `Υ`, every product formula (15) with `|a_{(υ,γ)}| ≤ 1` that is
of order `p` for `H = ∑_γ H_γ`, and every `t ≥ 0`, the additive error `𝒜(t) = 𝒮(t) − e^{tH}`
satisfies
(54) `‖𝒜(t)‖ ≤ (2Υ^{p+1}/(p+1)) α̃_comm t^{p+1} e^{2tΥ ∑_γ ‖H_γ‖}`, and
(55) `‖𝒜(t)‖ ≤ (2Υ^{p+1}/(p+1)) α̃_comm t^{p+1}` if every `H_γ` is anti-Hermitian. -/
def Theorem11Additive : Prop :=
  ∀ p Υ : ℕ, 1 ≤ p → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ)
    (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → Matrix ι ι ℂ),
    (∀ υ γ, |a υ γ| ≤ 1) → IsOrder p (productFormula a π H) (∑ γ, H γ) →
    ∀ t : ℝ, 0 ≤ t →
      ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤
          2 * (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1) *
            Real.exp (2 * t * Υ * ∑ γ, ‖H γ‖) ∧
        ((∀ γ, (H γ)ᴴ = -H γ) →
          ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤
            2 * (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1))

/-- The statement of item `TROTTERCOMM`, second reading: CSTWZ Theorem 11 for the additive error. -/
def Statement2 : Prop :=
  Theorem11Additive

end QCertBench.TROTTERCOMM
