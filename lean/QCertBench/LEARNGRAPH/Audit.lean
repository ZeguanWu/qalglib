import QCertBench.LEARNGRAPH.Main
import QCertBench.LEARNGRAPH.Sanity

/-!
# LEARNGRAPH: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QCertBench.LEARNGRAPH.statement
#print axioms QCertBench.LEARNGRAPH.flowMinAttained_claim
#print axioms QCertBench.LEARNGRAPH.theorem3Boolean_claim
#print axioms QCertBench.LEARNGRAPH.theorem3Expand_claim
#print axioms QCertBench.LEARNGRAPH.theorem3Encoded_claim
#print axioms QCertBench.LEARNGRAPH.bitsSuffice_claim
#print axioms QCertBench.LEARNGRAPH.Boolean.negW_isWitness0
#print axioms QCertBench.LEARNGRAPH.Boolean.negW_size
#print axioms QCertBench.LEARNGRAPH.Boolean.posW_isWitness1
#print axioms QCertBench.LEARNGRAPH.Boolean.posW_size
#print axioms QCertBench.LEARNGRAPH.Expand.isFlow_expand
#print axioms QCertBench.LEARNGRAPH.Expand.inflow_sub_outflow
#print axioms QCertBench.LEARNGRAPH.Expand.isCorrect_expand
#print axioms QCertBench.LEARNGRAPH.Sanity.orGraph_correct
#print axioms QCertBench.LEARNGRAPH.Sanity.orGraph_hasFlows
#print axioms QCertBench.LEARNGRAPH.Sanity.orGraph_negComplexity
#print axioms QCertBench.LEARNGRAPH.Sanity.or2_posComplexity
#print axioms QCertBench.LEARNGRAPH.Sanity.or2_complexity
#print axioms QCertBench.LEARNGRAPH.Sanity.or2_flow_10
#print axioms QCertBench.LEARNGRAPH.Sanity.or2_flow_11
#print axioms QCertBench.LEARNGRAPH.Sanity.boolean_hyps
#print axioms QCertBench.LEARNGRAPH.Sanity.expand_hyps
#print axioms QCertBench.LEARNGRAPH.Sanity.correct_without_flow
