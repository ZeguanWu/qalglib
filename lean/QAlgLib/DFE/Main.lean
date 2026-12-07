import QAlgLib.DFE.Success
import QAlgLib.DFE.Copies
import QAlgLib.DFE.Well

/-!
# DFE: the main theorem

Flammia–Liu, *Direct fidelity estimation from few Pauli measurements* (arXiv:1104.4695v3),
Eqs. (1)–(10) with the success guarantee, the copy count and the well-conditioned case, as
frozen in `QAlgLib.DFE.Statement`.
-/

namespace QAlgLib.DFE

/-- **The statement of item `DFE`.** -/
theorem statement : Statement :=
  ⟨eq1, eq2, eq3, unbiased, secondMoment, eq5, outcomeMean, eq8, success, eq9, eq10, markov,
    wellConditioned⟩

end QAlgLib.DFE
