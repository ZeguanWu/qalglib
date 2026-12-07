import QAlgLib.PDESPECTRAL.Main
import QAlgLib.PDESPECTRAL.Sanity

/-!
# PDESPECTRAL: audit

Prints the axioms of:
- the main theorem and its ten parts;
- the evidence against the printed Lemma 9 and Lemma 8 (`Printed.lean`);
- the sanity checks.

Expected: `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms QAlgLib.PDESPECTRAL.statement
#print axioms QAlgLib.PDESPECTRAL.eq415
#print axioms QAlgLib.PDESPECTRAL.qsftUnitary
#print axioms QAlgLib.PDESPECTRAL.eq419
#print axioms QAlgLib.PDESPECTRAL.eq425
#print axioms QAlgLib.PDESPECTRAL.eq426
#print axioms QAlgLib.PDESPECTRAL.eq447
#print axioms QAlgLib.PDESPECTRAL.eq459
#print axioms QAlgLib.PDESPECTRAL.eq460
#print axioms QAlgLib.PDESPECTRAL.lemma7
#print axioms QAlgLib.PDESPECTRAL.lemma8
#print axioms QAlgLib.PDESPECTRAL.printed_lemma9_false
#print axioms QAlgLib.PDESPECTRAL.printed_lemma8_max_false
#print axioms QAlgLib.PDESPECTRAL.cyc_mulVec_single
#print axioms QAlgLib.PDESPECTRAL.dbarCheb_one
#print axioms QAlgLib.PDESPECTRAL.dbarCheb_two
#print axioms QAlgLib.PDESPECTRAL.not_sigmaMinGe_zero
