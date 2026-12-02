import QCertBench.KODIST.Theorems

/-!
# KODIST: main theorem

`statement : Statement`, the item's main theorem: Kothari and O'Donnell's mean estimation from
the code (arXiv:2208.07544v1), Theorem 1.3 with Theorem 3.19 and the facts its proof uses
(the rotation identity (17), the controlled round of Remark 3.3, Proposition 3.15, Theorem 3.18
with `s₀ = 1/16`, `c₀ = 4/5`, `C₀ = 5/4`, `δ₀ = 2/9`) and the samples of the program, on the code
access model of item `CODEACCESS`, the circuit model of item `CIRCUIT` and item `QPE`'s phase
estimation.
-/

namespace QCertBench.KODIST

theorem statement : Statement :=
  ⟨rotIdentity, controlledRound, prop315, concentration, theorem319, theorem13, samplesClaim⟩

end QCertBench.KODIST
