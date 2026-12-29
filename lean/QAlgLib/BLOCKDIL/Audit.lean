import QAlgLib.BLOCKDIL.Main
import QAlgLib.BLOCKDIL.Sanity

/-!
# BLOCKDIL: axiom audit

Every line below must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#check (QAlgLib.BLOCKDIL.statement : QAlgLib.BLOCKDIL.Statement)

/-! ## The main theorem and its three claims -/

#print axioms QAlgLib.BLOCKDIL.statement
#print axioms QAlgLib.BLOCKDIL.unitaryW
#print axioms QAlgLib.BLOCKDIL.lemmaIV1
#print axioms QAlgLib.BLOCKDIL.lemmaIV2

/-! ## The steps of the two proofs (`Encode.lean`, `Compile.lean`) -/

#print axioms QAlgLib.BLOCKDIL.step52
#print axioms QAlgLib.BLOCKDIL.step53
#print axioms QAlgLib.BLOCKDIL.step54
#print axioms QAlgLib.BLOCKDIL.step56
#print axioms QAlgLib.BLOCKDIL.step57
#print axioms QAlgLib.BLOCKDIL.step59
#print axioms QAlgLib.BLOCKDIL.swap_perp'_eq_zero
#print axioms QAlgLib.BLOCKDIL.step60
#print axioms QAlgLib.BLOCKDIL.blockSum_normBlock
#print axioms QAlgLib.BLOCKDIL.selectOp_eq_ucOp
#print axioms QAlgLib.BLOCKDIL.ucuBound_le
#print axioms QAlgLib.BLOCKDIL.epsApprox_dilW
#print axioms QAlgLib.BLOCKDIL.norm_encoded_sub_le

/-! ## For later items: not claims of the statement -/

#print axioms QAlgLib.BLOCKDIL.lifted_mul_iota
#print axioms QAlgLib.BLOCKDIL.cleanEmbWork_conj_mul_self

/-! ## Sanity checks (`Sanity.lean`, not part of the proof) -/

#print axioms QAlgLib.BLOCKDIL.exists_isBlockFlat
#print axioms QAlgLib.BLOCKDIL.isBlockFlat_iff
#print axioms QAlgLib.BLOCKDIL.cleanEmb_ket
#print axioms QAlgLib.BLOCKDIL.select_ket
#print axioms QAlgLib.BLOCKDIL.swap_ket
#print axioms QAlgLib.BLOCKDIL.iota_ket
#print axioms QAlgLib.BLOCKDIL.two_le_rho
#print axioms QAlgLib.BLOCKDIL.empty_circuit
