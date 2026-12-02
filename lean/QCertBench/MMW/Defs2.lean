import QCertBench.MMW.Defs

/-!
# MMW: the Oracle contracts on the sources' input domains (definitions 2)

Astra's first review of item MMW (2026-11-12, finding F1) found that `SDP.IsOracle` and
`SDP.IsBoundedOracle` in the frozen `QCertBench.MMW.Defs` quantify over every matrix `X`, while
the sources' Oracles take only positive semidefinite candidates. `Defs.lean` stays frozen
(AGENTS.md §2 rule 1); this module gives the contracts on the sources' domains, for reuse by later
items (AGGWSDP, BSSDP) in place of those two predicates (`ITEM.md`, R7's dated correction and R10).

* `SDP.IsOracleOn` (AGGW17 Algorithm 2, p. 13: "An `n × n` psd matrix `X`"): for every
  `X ⪰ 0`, the answer is a vector of `P_ε(X)` or "fail", and "fail" only if `P_0(X)` is empty.
* `SDP.IsBoundedOracleOn` (Kale07 Definition 2, printed p. 37, for the candidates
  `X^{(t)} = R P^{(t)}` of the Primal-Dual algorithm, Figure 4.1): parameters `0 ≤ ℓ ≤ ρ`; for every
  candidate `X ⪰ 0` with `Tr X = R`, every answer is a vector of `D_α` satisfying (4.1) (the Oracle
  of p. 36) with `Σ_j A_j y_j − C` in `[−ℓ, ρ]` or in `[−ρ, ℓ]`. Definition 2 says nothing about
  when the Oracle fails, and neither does this predicate.

The width (`SDP.HasWidth`, Defs.lean) is already restricted to `X ⪰ 0` and is kept.
-/

namespace QCertBench.MMW

open Matrix
open scoped ComplexOrder

noncomputable section

namespace SDP

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (P : SDP ι κ)

/-- **An `ε`-approximate Oracle on positive semidefinite candidates** (AGGW17 Algorithm 2): for
every candidate `X ⪰ 0` it returns a vector of `P_ε(X)` or "fail" (`none`), and it may fail only if
`P_0(X)` is empty. Inputs that are not positive semidefinite are unconstrained. -/
def IsOracleOn (α ε : ℝ) (O : Matrix ι ι ℂ → Option (κ → ℝ)) : Prop :=
  ∀ X : Matrix ι ι ℂ, X.PosSemidef →
    (∀ y, O X = some y → y ∈ P.polytope α ε X) ∧ (O X = none → P.polytope α 0 X = ∅)

/-- **An `(ℓ, ρ)`-bounded Oracle on the candidates of trace `R`** (Kale07 Definition 2, with the
Oracle of p. 36): `0 ≤ ℓ ≤ ρ`, and for every candidate `X ⪰ 0` with `Tr X = R` every answer `y` lies
in `D_α`, satisfies (4.1) and has `Σ_j A_j y_j − C` in `[−ℓ, ρ]` or in `[−ρ, ℓ]`. Failing is not
constrained, and other inputs are unconstrained. -/
def IsBoundedOracleOn (R α ℓ ρ : ℝ) (O : Matrix ι ι ℂ → Option (κ → ℝ)) : Prop :=
  0 ≤ ℓ ∧ ℓ ≤ ρ ∧
    ∀ X : Matrix ι ι ℂ, X.PosSemidef → X.trace = (R : ℂ) →
      ∀ y, O X = some y →
        y ∈ P.polytope α 0 X ∧ (InInterval (P.slack y) (-ℓ) ρ ∨ InInterval (P.slack y) (-ρ) ℓ)

end SDP

end

end QCertBench.MMW
