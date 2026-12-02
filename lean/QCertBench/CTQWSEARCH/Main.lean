import QCertBench.CTQWSEARCH.Proof

/-!
# CTQWSEARCH: main theorem

`statement` is the theorem of item `CTQWSEARCH`: the conjunction of the claims of
`QCertBench.CTQWSEARCH.Statement`, proved in `Proof.lean` (CG04 §§II–III.A: `−L` positive
semidefinite with `L|s⟩ = 0` for every graph; (9) and (10) on the complete graph; at `γN = 1`, the
eigenvectors `|w⟩ ± |s⟩` with the gap `2/√N`, and `e^{−iHT}|s⟩ = i|w⟩` at `T = π√N/2`).
-/

namespace QCertBench.CTQWSEARCH

/-- The theorem of item `CTQWSEARCH`. -/
theorem statement (V : Type*) [Fintype V] [DecidableEq V] : Statement V :=
  ⟨groundState, eq9, eq10, criticalSpectrum, rotation⟩

end QCertBench.CTQWSEARCH
