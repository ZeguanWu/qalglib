import QAlgLib.TROTTER.Block
import QAlgLib.TROTTER.LinLin

/-!
# TROTTER: main theorem

`statement` is the theorem of item `TROTTER`. Its parts are proved in
* `QAlgLib.TROTTER.Lemma6` (CSTWZ Lemma 6, (17)–(18));
* `QAlgLib.TROTTER.Corollary7` (CSTWZ (23) and Corollary 7);
* `QAlgLib.TROTTER.Block` (CSTWZ (13), the block's bound and limit, NC Theorem 4.3);
* `QAlgLib.TROTTER.LinLin` (LL (5.17) and (5.4)–(5.5)).
-/

namespace QAlgLib.TROTTER

theorem statement : Statement :=
  ⟨lemma6, corollary7, lieTrotterFirstOrder, eq517, eqs54_55, blockFirstOrder, blockLimit,
    ncTheorem43⟩

end QAlgLib.TROTTER
