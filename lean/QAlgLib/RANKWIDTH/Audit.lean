import QAlgLib.RANKWIDTH.Main
import QAlgLib.RANKWIDTH.Sanity

/-! # RANKWIDTH: axioms of the main theorem, the seven claims, key lemmas and the sanity checks -/

#print axioms QAlgLib.RANKWIDTH.statement
#print axioms QAlgLib.RANKWIDTH.cutMatrix
#print axioms QAlgLib.RANKWIDTH.cutRankSymm
#print axioms QAlgLib.RANKWIDTH.cutRankRelabel
#print axioms QAlgLib.RANKWIDTH.rankWidthRelabel
#print axioms QAlgLib.RANKWIDTH.rankWidthMin
#print axioms QAlgLib.RANKWIDTH.rankWidthSmall
#print axioms QAlgLib.RANKWIDTH.rankWidthReal

/-! ## Key lemmas -/

#print axioms QAlgLib.RANKWIDTH.rankWidth_le
#print axioms QAlgLib.RANKWIDTH.exists_eq_rankWidth
#print axioms QAlgLib.RANKWIDTH.mem_cuts_relabelTree
#print axioms QAlgLib.RANKWIDTH.treeRank_relabelTree
#print axioms QAlgLib.RANKWIDTH.rankWidth_le_of_iso
#print axioms QAlgLib.RANKWIDTH.maxCut_cast

/-! ## Sanity checks -/

#print axioms QAlgLib.RANKWIDTH.rankWidth_bot
#print axioms QAlgLib.RANKWIDTH.cutRank_top_two
#print axioms QAlgLib.RANKWIDTH.rankWidth_top_two
#print axioms QAlgLib.RANKWIDTH.rankWidth_one
#print axioms QAlgLib.RANKWIDTH.hyps
