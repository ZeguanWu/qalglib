import QCertBench.TAYLORSIM.Final

/-!
# TAYLORSIM: the main theorem
-/

namespace QCertBench.TAYLORSIM

/-- **The main theorem of item `TAYLORSIM`**: BCCKS15's simulation by a truncated Taylor series, with the
oracle form, the expansion, (19), the algorithm with its exact cost, and the printed `O(·)` with explicit
constants. -/
theorem statement : Statement :=
  ⟨oracleForm, expansion, eq19, simulation, orderBound, queryBound, qubitBound⟩

end QCertBench.TAYLORSIM
