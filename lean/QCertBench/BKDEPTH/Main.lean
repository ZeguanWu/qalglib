import QCertBench.BKDEPTH.Counter
import QCertBench.BKDEPTH.Cone

/-!
# BKDEPTH: the main theorem

`QCertBench.BKDEPTH.statement : Statement`, from `Prep` (Lemma 3.1's lower half and the 2D cluster in
depth 4), `Std` (Theorem 4.1, with `Inv` and `Levels`), `Counter` (the counterexample to "`D′ ≤ D`")
and `Cone` (Lemma 8.10's lower bound, with `Support`).
-/

namespace QCertBench.BKDEPTH

universe u

/-- **The main theorem.** -/
theorem statement : Statement.{u} :=
  ⟨prepLower, clusterPrep4, standardization, depthBoundFalse, parityLower⟩

end QCertBench.BKDEPTH
