import QAlgLib.LIUUSYN.MainPart1
import QAlgLib.LIUUSYN.Sanity
import QAlgLib.LIUUSYN.MainPart2
import QAlgLib.LIUUSYN.SanityPart2
import QAlgLib.LIUUSYN.SanityValues
import QAlgLib.LIUUSYN.MainPart3
import QAlgLib.LIUUSYN.SanityPart3
import QAlgLib.LIUUSYN.Main4

/-!
# LIUUSYN: audit (parts 1–4 and the target)

Axiom audit of the main theorems of parts 1–4 (part 4 proves the target) and their parts. The only admissible axioms are
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2). The fields `catalystPrep` and
`segmentCompile` of part 1 take the flagged proposition `FLAGGED.SingleQubitCliffordTApprox` as an
explicit hypothesis (AGENTS.md §2 rule 4, `items/FLAGGED_RESULTS.md`); it is a hypothesis and not
an axiom, so it does not appear in the lists below. Parts 2 and 3 do not use it; part 4 uses it through part 1's
flagged fields and for the accumulated phase.

The target `Statement` (Theorem 4 with Eq. (16)) is frozen. Until the evening of 2026-12-14 this paragraph said
that part 4 (the circuit, the budget `5ε/8`, the resources (E13) and Theorem 4) was still open; part 4 now proves the
target, `statement : Statement` (`Main4.lean`), which takes the flagged proposition as its explicit hypothesis (the
first binder of `Statement`).

* `statementPart1`: the main theorem of part 1, `StatementPart1`.
* `residualData`, `expLipschitz`, `eq9`, `residualUpdate`, `catalystComparison`: its fields.
* `catalystPrep`, `segmentCompile`: its flagged fields.
* `exactOp_place`, `approxOp_append`, `compile_circuit`, `prep_prod`: the main tools.
* the sanity theorems of `Sanity`.
* `statementPart2`: the main theorem of part 2, `StatementPart2` (added 2026-12-14).
* `levelStep`, `correctionStep`: its claims; `levelStep_noSegment`, `levelStep_sampled`: the two
  cases of a level.
* the sanity theorems of `SanityPart2`.
* the witnesses of `SanityValues` for part 1 at the kind of values the paper uses (2026-12-14).
* `statementPart3`: the main theorem of part 3, `StatementPart3` (added 2026-12-14).
* `levels_run`, `first_factor`, `corrections_run`, `final_error`: Stages I and II and the ideal
  product; `wordLength_E1`, `rho_factor_le`, `e12_step`, `level_hyps`, `corrections_suffice`,
  `exists_blockSize`, `exists_levelCount`, `one_le_s0`: the arithmetic of App. E1–E2.
* the sanity theorems of `SanityPart3`.
* `statement`: the target, `Statement` (part 4, added 2026-12-14).
* `core`, `part3_explicit`: Theorem 4 for one `n`, `ε` and `U`; part 3 with its constants shown.
* `stage_bound`, `stage_compile`, `seg_piece`, `basis_piece`, `phase_piece`, `planProd_split`,
  `approxOp_range`, `approxOp_ordered`, `epsApprox_wrap`: the circuit (Stage III) and the error budget.
* `levels_sum_T`, `corr_sum_T`, `levels_T`, `corr_T`, `corr_queries`, `corr_theta`, `nseg_le`,
  `nrot_le`, `anc_le`, `sum_aL_le`, `sum_sqrt_aL_le`, `eventually_wordLength_le`, `level_main_le`,
  `level_b2_le`: the resources (E13) and the ancillas.
-/

#check (QAlgLib.LIUUSYN.statementPart1 : QAlgLib.LIUUSYN.StatementPart1)
#check (QAlgLib.LIUUSYN.catalystPrep :
  QAlgLib.FLAGGED.SingleQubitCliffordTApprox → QAlgLib.LIUUSYN.CatalystPrep)
#check (QAlgLib.LIUUSYN.segmentCompile :
  QAlgLib.FLAGGED.SingleQubitCliffordTApprox → QAlgLib.LIUUSYN.SegmentCompile)

#print axioms QAlgLib.LIUUSYN.statementPart1
#print axioms QAlgLib.LIUUSYN.residualData
#print axioms QAlgLib.LIUUSYN.expLipschitz
#print axioms QAlgLib.LIUUSYN.eq9
#print axioms QAlgLib.LIUUSYN.residualUpdate
#print axioms QAlgLib.LIUUSYN.catalystComparison
#print axioms QAlgLib.LIUUSYN.catalystPrep
#print axioms QAlgLib.LIUUSYN.segmentCompile
#print axioms QAlgLib.LIUUSYN.exactOp_place
#print axioms QAlgLib.LIUUSYN.approxOp_append
#print axioms QAlgLib.LIUUSYN.compile_circuit
#print axioms QAlgLib.LIUUSYN.prep_prod
#print axioms QAlgLib.LIUUSYN.theorem4_range
#print axioms QAlgLib.LIUUSYN.theorem4_range_small
#print axioms QAlgLib.LIUUSYN.residualData_hyps
#print axioms QAlgLib.LIUUSYN.expLipschitz_hyps
#print axioms QAlgLib.LIUUSYN.eq9_hyps
#print axioms QAlgLib.LIUUSYN.residualUpdate_hyps
#print axioms QAlgLib.LIUUSYN.catalystComparison_hyps
#print axioms QAlgLib.LIUUSYN.catalystPrep_range
#print axioms QAlgLib.LIUUSYN.segmentCompile_hyps

/-! ## Part 2 (added 2026-12-14) -/

#check (QAlgLib.LIUUSYN.statementPart2 : QAlgLib.LIUUSYN.StatementPart2)
#check (QAlgLib.LIUUSYN.levelStep : QAlgLib.LIUUSYN.LevelStep QAlgLib.LIUUSYN.cA QAlgLib.LIUUSYN.cc2)
#check (QAlgLib.LIUUSYN.correctionStep :
  QAlgLib.LIUUSYN.CorrectionStep QAlgLib.LIUUSYN.cA QAlgLib.LIUUSYN.cc2)

#print axioms QAlgLib.LIUUSYN.statementPart2
#print axioms QAlgLib.LIUUSYN.levelStep
#print axioms QAlgLib.LIUUSYN.correctionStep
#print axioms QAlgLib.LIUUSYN.levelStep_noSegment
#print axioms QAlgLib.LIUUSYN.levelStep_sampled
#print axioms QAlgLib.LIUUSYN.SanityPart2.levelStep_hyps
#print axioms QAlgLib.LIUUSYN.SanityPart2.levelStep_hyps_general
#print axioms QAlgLib.LIUUSYN.SanityPart2.correctionStep_hyps
#print axioms QAlgLib.LIUUSYN.SanityValues.residualData_hyps_Z
#print axioms QAlgLib.LIUUSYN.SanityValues.expLipschitz_hyps_Z
#print axioms QAlgLib.LIUUSYN.SanityValues.eq9_hyps_pos
#print axioms QAlgLib.LIUUSYN.SanityValues.residualUpdate_hyps_general
#print axioms QAlgLib.LIUUSYN.SanityValues.catalystComparison_hyps_catalyst
#print axioms QAlgLib.LIUUSYN.SanityValues.catalystPrep_range_paper
#print axioms QAlgLib.LIUUSYN.SanityValues.segmentCompile_hyps_lemma9

/-! ## Part 3 (added 2026-12-14) -/

#check (QAlgLib.LIUUSYN.statementPart3 : QAlgLib.LIUUSYN.StatementPart3)

#print axioms QAlgLib.LIUUSYN.statementPart3
#print axioms QAlgLib.LIUUSYN.levels_run
#print axioms QAlgLib.LIUUSYN.first_factor
#print axioms QAlgLib.LIUUSYN.corrections_run
#print axioms QAlgLib.LIUUSYN.final_error
#print axioms QAlgLib.LIUUSYN.wordLength_E1
#print axioms QAlgLib.LIUUSYN.rho_factor_le
#print axioms QAlgLib.LIUUSYN.e12_step
#print axioms QAlgLib.LIUUSYN.level_hyps
#print axioms QAlgLib.LIUUSYN.corrections_suffice
#print axioms QAlgLib.LIUUSYN.exists_blockSize
#print axioms QAlgLib.LIUUSYN.exists_levelCount
#print axioms QAlgLib.LIUUSYN.one_le_s0
#print axioms QAlgLib.LIUUSYN.SanityPart3.part3_hyps
#print axioms QAlgLib.LIUUSYN.SanityPart3.wordLength_ge
#print axioms QAlgLib.LIUUSYN.SanityPart3.epsL_pos
#print axioms QAlgLib.LIUUSYN.SanityPart3.epsL_le
#print axioms QAlgLib.LIUUSYN.SanityPart3.aL_pos
#print axioms QAlgLib.LIUUSYN.SanityPart3.aL_le
#print axioms QAlgLib.LIUUSYN.SanityPart3.bigL0_pos
#print axioms QAlgLib.LIUUSYN.SanityPart3.level_regime
#print axioms QAlgLib.LIUUSYN.SanityPart3.bigL_smallest
#print axioms QAlgLib.LIUUSYN.SanityPart3.corr_regime

/-! ## Part 4 and the target (added 2026-12-14) -/

#check (QAlgLib.LIUUSYN.statement : QAlgLib.LIUUSYN.Statement)

#print axioms QAlgLib.LIUUSYN.statement
#print axioms QAlgLib.LIUUSYN.core
#print axioms QAlgLib.LIUUSYN.part3_explicit
#print axioms QAlgLib.LIUUSYN.stage_bound
#print axioms QAlgLib.LIUUSYN.stage_compile
#print axioms QAlgLib.LIUUSYN.seg_piece
#print axioms QAlgLib.LIUUSYN.basis_piece
#print axioms QAlgLib.LIUUSYN.phase_piece
#print axioms QAlgLib.LIUUSYN.planProd_split
#print axioms QAlgLib.LIUUSYN.approxOp_range
#print axioms QAlgLib.LIUUSYN.approxOp_ordered
#print axioms QAlgLib.LIUUSYN.epsApprox_wrap
#print axioms QAlgLib.LIUUSYN.levels_sum_T
#print axioms QAlgLib.LIUUSYN.corr_sum_T
#print axioms QAlgLib.LIUUSYN.levels_T
#print axioms QAlgLib.LIUUSYN.corr_T
#print axioms QAlgLib.LIUUSYN.corr_queries
#print axioms QAlgLib.LIUUSYN.corr_theta
#print axioms QAlgLib.LIUUSYN.nseg_le
#print axioms QAlgLib.LIUUSYN.nrot_le
#print axioms QAlgLib.LIUUSYN.anc_le
#print axioms QAlgLib.LIUUSYN.sum_aL_le
#print axioms QAlgLib.LIUUSYN.sum_sqrt_aL_le
#print axioms QAlgLib.LIUUSYN.eventually_wordLength_le
#print axioms QAlgLib.LIUUSYN.level_main_le
#print axioms QAlgLib.LIUUSYN.level_b2_le
