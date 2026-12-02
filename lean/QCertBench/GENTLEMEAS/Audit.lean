import QCertBench.GENTLEMEAS.Main
import QCertBench.GENTLEMEAS.Sanity

/-!
# GENTLEMEAS: axiom audit

Prints the axioms of the main theorem `statement`, of its five parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.GENTLEMEAS.statement

#print axioms QCertBench.GENTLEMEAS.fidelityConvention
#print axioms QCertBench.GENTLEMEAS.lemma7
#print axioms QCertBench.GENTLEMEAS.lemma8
#print axioms QCertBench.GENTLEMEAS.lemma8Sub
#print axioms QCertBench.GENTLEMEAS.lemma9
#print axioms QCertBench.GENTLEMEAS.posSemidef_sqrt_sub

#print axioms QCertBench.GENTLEMEAS.Sanity.id_example
#print axioms QCertBench.GENTLEMEAS.Sanity.proj_example
#print axioms QCertBench.GENTLEMEAS.Sanity.orth_example
#print axioms QCertBench.GENTLEMEAS.Sanity.remark_false
