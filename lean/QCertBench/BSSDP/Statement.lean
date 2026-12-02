import QCertBench.BSSDP.Defs

/-!
# BSSDP: Brandão–Svore's quantum SDP solver (statement)

Item `BSSDP` (`items/BSSDP/ITEM.md`), library block `bssdp`. The definitions are in
`QCertBench.BSSDP.Defs`; this file states the item's claims and proves nothing.
`QCertBench.BSSDP.Main` proves `statement : GoldenThompson → Statement`.

## What is claimed (reading choices in `ITEM.md`)

* `Theorem4Dual` (BS16 Theorem 4, p. 8, "Assuming it does not fail … Otherwise it outputs a sample of a
  probability distribution `p` and a real number `L` such that `y = Lp` is dual feasible and
  `Σ_i y_i b_i ≤ (1 + δ)α`"): for every run in which step 2 never fails and the events of `Run.Succeeds`
  hold, the output `ȳ` is dual feasible with `Σ_i ȳ_i b_i ≤ (1 + δ)α`, given as `L = ‖ȳ‖₁ > 0` and the
  distribution `p = ȳ/L`. With `n ≥ 2` (for `n = 1`, `T = 0`; issue SDP-3(e)) and `α ≥ 1 + ε` (what Eqs. (56)
  and (59) support; the source assumes `α ≥ 1`).
* `Theorem4Time` (BS16 Theorem 4, Eq. (15), as the count supports it): Algorithm 3's cost in the source's units
  is `Õ(R²¹/δ¹¹ G_h̄G_M) + Õ(R¹⁶/δ⁷ T_Meas)`, with an explicit polylogarithmic factor `log^{4+2ξ}(8R²nm/ε)`
  and one constant `C` for all parameters. The printed `Õ(R¹³/δ⁵ T_Meas)` does not follow from the count
  (`ITEM.md`, source issues).

Not claimed (`ITEM.md`): the "Larger" branch and step 2's non-failure (they rest on Lemma 9, Lemma 4.6 of
Lee–Raghavendra–Steurer, outside the library), the failure probability (54) (it rests on Tropp's matrix
Hoeffding bound, BCK15's Hamiltonian simulation and Lemma 9), Corollary 5, Lemma 2.

`Theorem4Dual` uses BS16 Lemma 7 (item MMW's `BSLemma7`), proved there given the Golden–Thompson inequality,
which the owner took as true with the flag "proof not found yet" (`items/FLAGGED_RESULTS.md`): it is an
explicit hypothesis of the main theorem, never an axiom.
-/

namespace QCertBench.BSSDP

open Matrix QCertBench.MMW

universe u v

/-- **BS16 Theorem 4, the dual branch, assuming the run does not fail** (pp. 8, 16–18): an SDP with Hermitian
data, `‖A_j‖ ≤ 1`, `‖C‖ ≤ 1`, `1 ≤ b_j ≤ R`, `A_{j₀} = I`, `b_{j₀} = R`; `n ≥ 2`; `0 < δ ≤ 1`; a guess
`α ≥ 1 + ε` with `ε = δ/(28R²)`; any numbers `M, Q ≥ 1` of samples in steps 2 and 5; and a run over
`T = ⌈500R³ ln(n)/δ²⌉` rounds that satisfies the events of `Run.Succeeds`. Then `L = Σ_j ȳ_j > 0`,
`p = ȳ/L` is a probability distribution with `Lp = ȳ`, and `ȳ` is dual feasible with
`Σ_j b_j ȳ_j ≤ (1 + δ)α`. -/
def Theorem4Dual : Prop :=
  ∀ (ι : Type u) (κ : Type v) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : SDP ι κ) (j₀ : κ) (R α δ : ℝ) (M Q : ℕ) (r : Run ι κ M Q),
    P.IsHermitianData → (∀ j, NormLE (P.A j) 1) → NormLE P.C 1 →
    (∀ j, 1 ≤ P.b j) → (∀ j, P.b j ≤ R) → P.A j₀ = 1 → P.b j₀ = R →
    2 ≤ Fintype.card ι → 0 < δ → δ ≤ 1 → 1 + eps R δ ≤ α → 1 ≤ M → 1 ≤ Q →
    r.Succeeds P R α δ (rounds (Fintype.card ι) R δ) →
      0 < ∑ j, r.ybar j₀ R α δ (rounds (Fintype.card ι) R δ) j ∧
      (∀ j, 0 ≤ r.ybar j₀ R α δ (rounds (Fintype.card ι) R δ) j /
        ∑ j', r.ybar j₀ R α δ (rounds (Fintype.card ι) R δ) j') ∧
      ∑ j, r.ybar j₀ R α δ (rounds (Fintype.card ι) R δ) j /
        ∑ j', r.ybar j₀ R α δ (rounds (Fintype.card ι) R δ) j' = 1 ∧
      ((∑ j', r.ybar j₀ R α δ (rounds (Fintype.card ι) R δ) j') •
        fun j => r.ybar j₀ R α δ (rounds (Fintype.card ι) R δ) j /
          ∑ j', r.ybar j₀ R α δ (rounds (Fintype.card ι) R δ) j') =
        r.ybar j₀ R α δ (rounds (Fintype.card ι) R δ) ∧
      P.DualFeasible (r.ybar j₀ R α δ (rounds (Fintype.card ι) R δ)) ∧
      P.dualValue (r.ybar j₀ R α δ (rounds (Fintype.card ι) R δ)) ≤ (1 + δ) * α

/-- **BS16 Theorem 4, the running time, as the count supports it** (Eq. (15), pp. 18–19): there is one
constant `C > 0` such that for `n, m ≥ 2`, `1 ≤ α ≤ R`, `0 < δ ≤ 1`, `ξ > 0`, `G_h̄, G_M ≥ 1` and
`T_Meas ≥ 0`, the cost of Algorithm 3 is at most
`C log^{4+2ξ}(8R²nm/ε) (R²¹/δ¹¹ · G_h̄G_M + R¹⁶/δ⁷ · T_Meas)`. -/
def Theorem4Time : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n m : ℕ) (R α δ ξ Gh GM TMeas : ℝ),
      2 ≤ n → 2 ≤ m → 1 ≤ α → α ≤ R → 0 < δ → δ ≤ 1 → 0 < ξ → 1 ≤ Gh → 1 ≤ GM → 0 ≤ TMeas →
        runCost n m R α δ ξ Gh GM TMeas ≤
          C * Real.log (8 * R ^ 2 * n * m / eps R δ) ^ (4 + 2 * ξ) *
            (R ^ 21 / δ ^ 11 * Gh * GM + R ^ 16 / δ ^ 7 * TMeas)

/-- **The statement of item `BSSDP`**: BS16 Theorem 4's dual branch assuming the run does not fail, and its
running time as the count supports it. -/
def Statement : Prop :=
  Theorem4Dual.{u, v} ∧ Theorem4Time

end QCertBench.BSSDP
