import QCertBench.GADGETTHM.Proof

/-!
# GADGETTHM: the main theorem

`QCertBench.GADGETTHM.statement : Statement`: RBB03 (arXiv:quant-ph/0301052v2) Theorem 1, p. 13,
with its proof, pp. 14–15, under the hypothesis `P^{(C_M)}_{{s}}(M)|φ⟩_C ≠ 0` that the proof uses
(issue MBU-1): the output of Scheme 1 is an input-independent nonzero factor times
`U U_Σ |ψ_in⟩` on the output qubits, and a nonzero input gives a nonzero output.
-/

namespace QCertBench.GADGETTHM

/-- **The main theorem.** -/
theorem statement : Statement :=
  theorem1

end QCertBench.GADGETTHM
