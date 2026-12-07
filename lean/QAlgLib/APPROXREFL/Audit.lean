import QAlgLib.APPROXREFL.Main
import QAlgLib.APPROXREFL.Sanity

/-!
# APPROXREFL: axiom audit

Each line must print `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms QAlgLib.APPROXREFL.statement
#print axioms QAlgLib.APPROXREFL.uniqueFixed
#print axioms QAlgLib.APPROXREFL.estimateBits
#print axioms QAlgLib.APPROXREFL.theorem6
#print axioms QAlgLib.APPROXREFL.calls
#print axioms QAlgLib.APPROXREFL.register
#print axioms QAlgLib.APPROXREFL.Sanity.hypotheses_hold
#print axioms QAlgLib.APPROXREFL.Sanity.exists_orth
#print axioms QAlgLib.APPROXREFL.Sanity.exists_box
#print axioms QAlgLib.APPROXREFL.Sanity.chainHyps_jump
