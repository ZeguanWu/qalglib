import QAlgLib.EXACTUNIV.Main
import QAlgLib.EXACTUNIV.Sanity

/-!
# EXACTUNIV: axiom audit

Prints the axioms of the main theorem, of its six parts, of the key lemmas, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QAlgLib.EXACTUNIV.statement
#print axioms QAlgLib.EXACTUNIV.zyDecomposition
#print axioms QAlgLib.EXACTUNIV.otherAxes
#print axioms QAlgLib.EXACTUNIV.abcDecomposition
#print axioms QAlgLib.EXACTUNIV.controlledGate
#print axioms QAlgLib.EXACTUNIV.twoLevelDecomposition
#print axioms QAlgLib.EXACTUNIV.universality
#print axioms QAlgLib.EXACTUNIV.zy_phase
#print axioms QAlgLib.EXACTUNIV.phase_abc
#print axioms QAlgLib.EXACTUNIV.twoLevel_any
#print axioms QAlgLib.EXACTUNIV.one_circ
#print axioms QAlgLib.EXACTUNIV.ctrl_circ
#print axioms QAlgLib.EXACTUNIV.toffoli_circ
#print axioms QAlgLib.EXACTUNIV.mc_circ
#print axioms QAlgLib.EXACTUNIV.andQ_spec
#print axioms QAlgLib.EXACTUNIV.flip_circ
#print axioms QAlgLib.EXACTUNIV.fib_J
#print axioms QAlgLib.EXACTUNIV.mctl
#print axioms QAlgLib.EXACTUNIV.fib_eq_twoLev
#print axioms QAlgLib.EXACTUNIV.twoLev_of_isTwoLevel
#print axioms QAlgLib.EXACTUNIV.gray_circ
#print axioms QAlgLib.EXACTUNIV.impl_prod
#print axioms QAlgLib.EXACTUNIV.Sanity.rxMat_eq
#print axioms QAlgLib.EXACTUNIV.Sanity.ryMat_eq
#print axioms QAlgLib.EXACTUNIV.Sanity.rzMat_eq
#print axioms QAlgLib.EXACTUNIV.Sanity.isTwoLevel_one
#print axioms QAlgLib.EXACTUNIV.Sanity.isTwoLevel_U1
#print axioms QAlgLib.EXACTUNIV.Sanity.univMat_eq
#print axioms QAlgLib.EXACTUNIV.Sanity.controlled_X
#print axioms QAlgLib.EXACTUNIV.Sanity.scalar_case
#print axioms QAlgLib.EXACTUNIV.Sanity.tensor_empty
#print axioms QAlgLib.EXACTUNIV.Sanity.conclusion_iff
#print axioms QAlgLib.EXACTUNIV.Sanity.no_work_wires
