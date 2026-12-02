import QCertBench.HUBBARDGEN.Main
import QCertBench.HUBBARDGEN.Sanity

/-!
# HUBBARDGEN: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.HUBBARDGEN.statement
#print axioms QCertBench.HUBBARDGEN.statement_of
#print axioms QCertBench.HUBBARDGEN.chain_of
#print axioms QCertBench.HUBBARDGEN.globalPhase
#print axioms QCertBench.HUBBARDGEN.chainExact_of
#print axioms QCertBench.HUBBARDGEN.adaptive
#print axioms QCertBench.HUBBARDGEN.counts
#print axioms QCertBench.HUBBARDGEN.placed_panel
#print axioms QCertBench.HUBBARDGEN.glue_step
#print axioms QCertBench.HUBBARDGEN.hStepProd_eq
#print axioms QCertBench.HUBBARDGEN.hAngle_congr
