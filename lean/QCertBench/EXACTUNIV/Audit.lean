import QCertBench.EXACTUNIV.Main
import QCertBench.EXACTUNIV.Sanity

/-!
# EXACTUNIV: axiom audit

Prints the axioms of the main theorem, of its six parts, of the key lemmas, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QCertBench.EXACTUNIV.statement
#print axioms QCertBench.EXACTUNIV.zyDecomposition
#print axioms QCertBench.EXACTUNIV.otherAxes
#print axioms QCertBench.EXACTUNIV.abcDecomposition
#print axioms QCertBench.EXACTUNIV.controlledGate
#print axioms QCertBench.EXACTUNIV.twoLevelDecomposition
#print axioms QCertBench.EXACTUNIV.universality
#print axioms QCertBench.EXACTUNIV.zy_phase
#print axioms QCertBench.EXACTUNIV.phase_abc
#print axioms QCertBench.EXACTUNIV.twoLevel_any
#print axioms QCertBench.EXACTUNIV.one_circ
#print axioms QCertBench.EXACTUNIV.ctrl_circ
#print axioms QCertBench.EXACTUNIV.toffoli_circ
#print axioms QCertBench.EXACTUNIV.mc_circ
#print axioms QCertBench.EXACTUNIV.andQ_spec
#print axioms QCertBench.EXACTUNIV.flip_circ
#print axioms QCertBench.EXACTUNIV.fib_J
#print axioms QCertBench.EXACTUNIV.mctl
#print axioms QCertBench.EXACTUNIV.fib_eq_twoLev
#print axioms QCertBench.EXACTUNIV.twoLev_of_isTwoLevel
#print axioms QCertBench.EXACTUNIV.gray_circ
#print axioms QCertBench.EXACTUNIV.impl_prod
#print axioms QCertBench.EXACTUNIV.Sanity.rxMat_eq
#print axioms QCertBench.EXACTUNIV.Sanity.ryMat_eq
#print axioms QCertBench.EXACTUNIV.Sanity.rzMat_eq
#print axioms QCertBench.EXACTUNIV.Sanity.isTwoLevel_one
#print axioms QCertBench.EXACTUNIV.Sanity.isTwoLevel_U1
#print axioms QCertBench.EXACTUNIV.Sanity.univMat_eq
#print axioms QCertBench.EXACTUNIV.Sanity.controlled_X
#print axioms QCertBench.EXACTUNIV.Sanity.scalar_case
#print axioms QCertBench.EXACTUNIV.Sanity.tensor_empty
#print axioms QCertBench.EXACTUNIV.Sanity.conclusion_iff
#print axioms QCertBench.EXACTUNIV.Sanity.no_work_wires
