import QCertBench.KITAEVMBQC.Main
import QCertBench.KITAEVMBQC.Sanity

/-!
# KITAEVMBQC: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.KITAEVMBQC.statement
#print axioms QCertBench.KITAEVMBQC.trotterProduct
#print axioms QCertBench.KITAEVMBQC.mbqcForm
#print axioms QCertBench.KITAEVMBQC.step
#print axioms QCertBench.KITAEVMBQC.ladderThm
#print axioms QCertBench.KITAEVMBQC.adaptive
#print axioms QCertBench.KITAEVMBQC.counts
#print axioms QCertBench.KITAEVMBQC.core_gen
#print axioms QCertBench.KITAEVMBQC.step_generic
#print axioms QCertBench.KITAEVMBQC.ladder_generic
#print axioms QCertBench.KITAEVMBQC.step_realizes
#print axioms QCertBench.KITAEVMBQC.ladder_realizes
#print axioms QCertBench.KITAEVMBQC.gadgetOut_ne_zero
