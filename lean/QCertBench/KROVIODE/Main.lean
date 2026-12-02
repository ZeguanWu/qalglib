import QCertBench.KROVIODE.Lemma9
import QCertBench.KROVIODE.Lemma10
import QCertBench.KROVIODE.Theorem3
import QCertBench.KROVIODE.System
import QCertBench.KROVIODE.Theorem5
import QCertBench.KROVIODE.Printed

/-!
# KROVIODE: the main theorem

`QCertBench.KROVIODE.statement : Statement`: Kro22 (arXiv:2202.01054v5) Lemmas 9 and 10, Theorem 3, the linear
system (4.8)–(4.14), Theorem 4 in the form its proof supports, Theorem 5 in the form its proof supports, and the
correctness part of Theorem 7. No hypothesis beyond those of the frozen claims.

`QCertBench.KROVIODE.printed_false`: Theorem 4 as printed, (5.64), and the bound (5.76) at the end of its proof
are false (`Printed.lean`).
-/

namespace QCertBench.KROVIODE

/-- **The main theorem of item KROVIODE**: `Statement`. -/
theorem statement : Statement :=
  ⟨lemma9, lemma10, theorem3, linearSystem, theorem4, theorem5, theorem7Correct⟩

/-- **The printed forms of Theorem 4 are false**: (5.64) and (5.76). -/
theorem printed_false : ¬Theorem4Printed ∧ ¬Theorem4PrintedBigO :=
  ⟨Printed.not_theorem4Printed, Printed.not_theorem4PrintedBigO⟩

end QCertBench.KROVIODE
