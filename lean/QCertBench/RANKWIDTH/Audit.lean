import QCertBench.RANKWIDTH.Main
import QCertBench.RANKWIDTH.Sanity

/-! # RANKWIDTH: axioms of the main theorem, the seven claims, key lemmas and the sanity checks -/

#print axioms QCertBench.RANKWIDTH.statement
#print axioms QCertBench.RANKWIDTH.cutMatrix
#print axioms QCertBench.RANKWIDTH.cutRankSymm
#print axioms QCertBench.RANKWIDTH.cutRankRelabel
#print axioms QCertBench.RANKWIDTH.rankWidthRelabel
#print axioms QCertBench.RANKWIDTH.rankWidthMin
#print axioms QCertBench.RANKWIDTH.rankWidthSmall
#print axioms QCertBench.RANKWIDTH.rankWidthReal

/-! ## Key lemmas -/

#print axioms QCertBench.RANKWIDTH.rankWidth_le
#print axioms QCertBench.RANKWIDTH.exists_eq_rankWidth
#print axioms QCertBench.RANKWIDTH.mem_cuts_relabelTree
#print axioms QCertBench.RANKWIDTH.treeRank_relabelTree
#print axioms QCertBench.RANKWIDTH.rankWidth_le_of_iso
#print axioms QCertBench.RANKWIDTH.maxCut_cast

/-! ## Sanity checks -/

#print axioms QCertBench.RANKWIDTH.rankWidth_bot
#print axioms QCertBench.RANKWIDTH.cutRank_top_two
#print axioms QCertBench.RANKWIDTH.rankWidth_top_two
#print axioms QCertBench.RANKWIDTH.rankWidth_one
#print axioms QCertBench.RANKWIDTH.hyps
