import QAlgLib.CTADAPTIVE.Model
import QAlgLib.FLAGGED.UnitaryCovering

/-!
# GKWPACK2: Fact 4.16 for every small `ε`, under the flagged covering bound (statement)

Item `GKWPACK2` (`items/GKWPACK2/ITEM.md`), library block `gkwpack` part (b), family `USYN`. Source:
D. Gosset, R. Kothari, K. Wu, *Quantum state preparation with optimal T-count*, arXiv:2411.04790v3
(`GKW24`), Fact 4.16 (p. 28). This file states the claim; it proves nothing.

Item GKWPACK proved Fact 4.16 only for `ε ≤ min(ε₀, 2^{-n})` (`QAlgLib.GKWPACK.Fact_4_16_restricted`):
the line before (80) is false as printed, and the corrected printed steps support only ranges such as
`ε ≤ min(ε₀, 2^{-αn})` with `α > 1/2`, with no largest one (issue USYN-19, item GKWPACK's R2). On 2026-12-14 the owner (Dongwei) chose to take a lower bound on
the covering numbers of the unitary group as true, with the flag "proof not found yet"
(`AGENTS.md` §2 rule 4): `QAlgLib.FLAGGED.UnitaryCoveringLowerBound`, the lower bound of Zhao et al.,
arXiv:2310.19882v2, Lemma 9, in the Frobenius norm (`lean/QAlgLib/FLAGGED/UnitaryCovering.lean`).
This file states Fact 4.16 for every `ε` below a constant, with that proposition as its only added
hypothesis.

The objects are those of earlier items: the Choi state `choiState U` is item CTADAPTIVE's
(Definition 4.9, Eq. (71): `|ι_U⟩ = 2^{-n/2} ∑_x |x⟩ ⊗ U|x⟩`), the trace distance `traceDist ρ σ` is
item TRACEDIST's `½‖ρ − σ‖₁`, `ketbra φ` is `|φ⟩⟨φ|` (item DENSITY), and an `n`-qubit operator is a
matrix `Op n` on item CIRCUIT's basis labels `Qubits n`. They are the objects of item GKWPACK's
`Fact_4_16_restricted`, so the two statements speak about the same Choi states.

## Claims

* `Fact_4_16`: Fact 4.16 for `n ≥ 1` and `0 < ε ≤ ε₀`, with constants `c₁, c₂, ε₀ > 0` chosen
  first. The readings are those of item GKWPACK (its R5–R7): `n ≥ 1` (for `n = 0` every unitary is
  a phase, so all Choi states agree up to a phase); `N = (1/ε)^{Θ(4^n)}` as
  `(1/ε)^{c₁ 4^n} ≤ N ≤ (1/ε)^{c₂ 4^n}` (real powers); "at least `ε`", as printed. The only change
  from `Fact_4_16_restricted` is that the condition `ε ≤ 2^{-n}` is gone.
* `Statement`: `UnitaryCoveringLowerBound → Fact_4_16`. The flagged result is the only added
  hypothesis, and it is visible in the statement.

## Where the statement differs from the printed claim

* **The hypothesis.** Fact 4.16 is printed with no hypothesis. Its printed proof takes the
  unitaries from exponentials of skew-Hermitian matrices. With the line before (80) corrected, that
  route supports only ranges such as `ε ≤ min(ε₀, 2^{-αn})` with `α > 1/2` (item GKWPACK, which
  proved `α = 1`). Here the whole range `ε ≤ ε₀` is proved from the flagged covering bound, by the
  owner's decision; the printed packing step is not used.
* **No range is printed** in Fact 4.16. It is read for `n ≥ 1` and for `ε ≤ ε₀`, an absolute
  constant chosen before `n` and `ε` (and after the flagged result's constant, which the hypothesis
  provides).

## Not stated

* Fact 4.16 without the hypothesis, for `ε` above the ranges that the corrected printed route
  supports (`ε ≤ min(ε₀, 2^{-αn})`, `α > 1/2`): no proof in the source or in what it cites (item
  GKWPACK, R2).
* Fact 4.15 (diagonal unitaries) and the other claims of item GKWPACK, which are unchanged.
-/

namespace QAlgLib.GKWPACK2

open Matrix QAlgLib.CIRCUIT QAlgLib.DENSITY QAlgLib.TRACEDIST QAlgLib.CTADAPTIVE

noncomputable section

/-- **Fact 4.16** (p. 28) for every `ε` below a constant. Printed:
"There are `N = (1/ε)^{Θ(4^n)}` `n`-qubit unitaries `U_1, …, U_N` such that the pairwise trace
distance between their Choi states is at least `ε`." Here: there are constants `c₁, c₂, ε₀ > 0` such
that for every `n ≥ 1` and every `ε` with `0 < ε ≤ ε₀` there are `N` `n`-qubit unitaries,
`(1/ε)^{c₁ 4^n} ≤ N ≤ (1/ε)^{c₂ 4^n}`, whose Choi states are pairwise at trace distance at least
`ε`. -/
def Fact_4_16 : Prop :=
  ∃ c₁ c₂ ε₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ N : ℕ, (1 / ε) ^ (c₁ * 4 ^ n) ≤ (N : ℝ) ∧ (N : ℝ) ≤ (1 / ε) ^ (c₂ * 4 ^ n) ∧
        ∃ U : Fin N → Op n, (∀ j, U j ∈ unitaryGroup (Qubits n) ℂ) ∧
          ∀ j k, j ≠ k → ε ≤ traceDist (ketbra (choiState (U j))) (ketbra (choiState (U k)))

/-- The statement of item `GKWPACK2`: Fact 4.16 for every `ε` below a constant, under the flagged
lower bound on the covering numbers of the unitary group (Zhao et al. Lemma 9; flag: proof not found
yet). -/
def Statement : Prop :=
  FLAGGED.UnitaryCoveringLowerBound → Fact_4_16

end

end QAlgLib.GKWPACK2
