import QCertBench.PDESPECTRAL.Main
import QCertBench.PDESPECTRAL.Sanity

/-!
# PDESPECTRAL: audit

Prints the axioms of:
- the main theorem and its ten parts;
- the evidence against the printed Lemma 9 and Lemma 8 (`Printed.lean`);
- the sanity checks.

Expected: `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms QCertBench.PDESPECTRAL.statement
#print axioms QCertBench.PDESPECTRAL.eq415
#print axioms QCertBench.PDESPECTRAL.qsftUnitary
#print axioms QCertBench.PDESPECTRAL.eq419
#print axioms QCertBench.PDESPECTRAL.eq425
#print axioms QCertBench.PDESPECTRAL.eq426
#print axioms QCertBench.PDESPECTRAL.eq447
#print axioms QCertBench.PDESPECTRAL.eq459
#print axioms QCertBench.PDESPECTRAL.eq460
#print axioms QCertBench.PDESPECTRAL.lemma7
#print axioms QCertBench.PDESPECTRAL.lemma8
#print axioms QCertBench.PDESPECTRAL.printed_lemma9_false
#print axioms QCertBench.PDESPECTRAL.printed_lemma8_max_false
#print axioms QCertBench.PDESPECTRAL.cyc_mulVec_single
#print axioms QCertBench.PDESPECTRAL.dbarCheb_one
#print axioms QCertBench.PDESPECTRAL.dbarCheb_two
#print axioms QCertBench.PDESPECTRAL.not_sigmaMinGe_zero
