import QCertBench.DMELOWER.Theorem5
import QCertBench.DME.Main

/-!
# DMELOWER: main theorem

`statement` is the theorem of item `DMELOWER`: the conjunction of the claims of
`QCertBench.DMELOWER.Statement`, proved in `QCertBench.DMELOWER.Diag` (`TotalVariation`),
`QCertBench.DMELOWER.Hellinger` (`BinomialTV`, `Eq28`, `Lemma4`), `QCertBench.DMELOWER.Phase`
(`Eq30`), `QCertBench.DMELOWER.Distinguish` (`Distinguish`, `Eq31`), `QCertBench.DMELOWER.Compose`
(`Eq32`) and `QCertBench.DMELOWER.Theorem5` (`Eq27`, `Theorem5`, whose upper half is item DME's
`theorem1`).

Two corollaries for the records:
* `printed_upper_false` (issue DML-3): the upper half read as `f(t, δ) ≤ Ct²/δ` is false in
  Theorem 5's range;
* `achieves_large`: the hypothesis `Achieves A n t δ` of `Distinguish`, `Eq31` and `Eq32` holds for
  every register, every `t`, every `δ > 0` and `n` large enough, so those claims are not vacuous.
-/

namespace QCertBench.DMELOWER

theorem statement : Statement :=
  ⟨eq27, eq28, totalVariation, binomialTV, lemma4, eq30, distinguish, eq31, eq32,
    theorem5_of DME.theorem1⟩

/-- **DML-3**: Theorem 5's upper half read as `f(t, δ) ≤ Ct²/δ` fails in its range. -/
theorem printed_upper_false :
    ¬ ∃ C : ℝ, ∀ t δ : ℝ, 0 < t → 0 < δ → δ ≤ 1 / 6 → δ / t ≤ 1 / (6 * Real.pi) →
      (copies (Fin 2) t δ : ℝ) ≤ C * t ^ 2 / δ :=
  not_upper_printed DME.theorem1

/-- **The hypotheses of `Distinguish`, `Eq31` and `Eq32` can hold**: on every register, for every
`t` and `δ > 0`, enough copies suffice. -/
theorem achieves_large (A : Type) [Fintype A] [DecidableEq A] (t δ : ℝ) (hδ : 0 < δ) :
    ∃ n, Achieves A n t δ := by
  obtain ⟨C, hC⟩ := achieves_of_theorem1 DME.theorem1
  exact ⟨⌈C * t ^ 2 / δ⌉₊, hC A t δ hδ _ (Nat.le_ceil _)⟩

end QCertBench.DMELOWER
