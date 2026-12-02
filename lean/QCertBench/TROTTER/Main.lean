import QCertBench.TROTTER.Block
import QCertBench.TROTTER.LinLin

/-!
# TROTTER: main theorem

`statement` is the theorem of item `TROTTER`. Its parts are proved in
* `QCertBench.TROTTER.Lemma6` (CSTWZ Lemma 6, (17)–(18));
* `QCertBench.TROTTER.Corollary7` (CSTWZ (23) and Corollary 7);
* `QCertBench.TROTTER.Block` (CSTWZ (13), the block's bound and limit, NC Theorem 4.3);
* `QCertBench.TROTTER.LinLin` (LL (5.17) and (5.4)–(5.5)).
-/

namespace QCertBench.TROTTER

theorem statement : Statement :=
  ⟨lemma6, corollary7, lieTrotterFirstOrder, eq517, eqs54_55, blockFirstOrder, blockLimit,
    ncTheorem43⟩

end QCertBench.TROTTER
