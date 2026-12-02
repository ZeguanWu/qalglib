import QCertBench.DYSONSIM.Final
import QCertBench.DYSONTRUNC.Main

/-!
# DYSONSIM: the main theorem
-/

namespace QCertBench.DYSONSIM

open QCertBench.CIRCUIT

/-- **LW18 Theorem 3.** Definition 2's identity, the theorem with its exact query count and the qubit register
in the program's type, and the two `O(·)`. Lemma 5 is item `DYSONTRUNC`'s theorem. -/
theorem theorem3 : Theorem3 :=
  theorem3_of_lemma5 fun s => (DYSONTRUNC.statement (Qubits s)).1

/-- **The main theorem of item `DYSONSIM`.** -/
theorem statement : Statement :=
  ⟨oracleForm, theorem3, queryBound, qubitBound⟩

end QCertBench.DYSONSIM
