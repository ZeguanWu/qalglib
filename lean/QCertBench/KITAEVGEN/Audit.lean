import QCertBench.KITAEVGEN.Main
import QCertBench.KITAEVGEN.Sanity

/-!
# KITAEVGEN: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.KITAEVGEN.statement
#print axioms QCertBench.KITAEVGEN.chain
#print axioms QCertBench.KITAEVGEN.adaptive
#print axioms QCertBench.KITAEVGEN.counts
#print axioms QCertBench.KITAEVGEN.panel_realizes
#print axioms QCertBench.KITAEVGEN.core_realizes
#print axioms QCertBench.KITAEVGEN.glue_step
#print axioms QCertBench.KITAEVGEN.stepProd_eq
