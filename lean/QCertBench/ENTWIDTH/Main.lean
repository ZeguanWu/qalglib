import QCertBench.ENTWIDTH.Width

/-!
# ENTWIDTH: the main theorem

`QCertBench.ENTWIDTH.statement : Statement`, from `Entropy` (Eq. (14), by NC Theorem 11.8(2)'s proof on the support),
`Cut` (`ρ_A` as item LOCC's reduced state; the cut entropy of `|φ⟩_A|0⟩_Ā`), `Monotone` (the step (19): Schur concavity
and item LOCC's Theorem 12.15, through item UNIVRESOURCE's `bridge`), `Trees` (pruning and growing subcubic trees) and
`Width` (Eqs. (15)–(22), Theorem 3, `E_wd(|ψ⟩|0⟩) = E_wd(|ψ⟩)`).
-/

namespace QCertBench.ENTWIDTH

/-- **The main theorem.** -/
theorem statement : Statement :=
  ⟨eq15, step19, sameSize, padZero, theorem3⟩

end QCertBench.ENTWIDTH
