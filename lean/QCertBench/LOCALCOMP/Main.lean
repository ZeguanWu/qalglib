import QCertBench.LOCALCOMP.Stab
import QCertBench.LOCALCOMP.Rule

/-!
# LOCALCOMP: the main theorem

`QCertBench.LOCALCOMP.statement : Statement`, assembled from `Graph` (`LocalComplement`,
`MatrixForm`, `BinaryTheorem2`), `Rot` (`QuarterRotations` and the local Clifford lemmas), `Conj`
(`LCOperator`, `Conjugation`), `Stab` (`StabilizerMap`) and `Rule` (`LCRule`, `LCSequence`).
-/

namespace QCertBench.LOCALCOMP

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

universe u

theorem quarterRotations : QuarterRotations := fun _ hj =>
  ⟨expPauli_quarter_sq hj, expPauli_neg_quarter_sq hj,
    exists_clifford_one (isLocalCliff_expPauli hj (Or.inl rfl)),
    exists_clifford_one (isLocalCliff_expPauli hj (Or.inr rfl))⟩

theorem lcOperator : LCOperator.{u} := fun _ _ _ G _ a =>
  ⟨lcOp_eq_siteProd G a, lcOp_mem_unitaryGroup G a, lcOp_sq G a, fun _ e => by
    rw [lcOp_eq_siteProd]
    exact exists_clifford_siteProd (isLocalCliff_lcFactor G a) e⟩

theorem conjugation : Conjugation.{u} := fun _ _ _ G _ a =>
  ⟨fun _ hc => conj_corrOp_of_not_adj G a hc, fun _ hb => conj_corrOp_of_adj G a hb⟩

theorem stabilizerMap : StabilizerMap.{u} := fun _ _ _ G _ a _ e U hU =>
  ⟨fun _ hc => conj_corrPauli_of_not_adj G a e U hU hc,
    fun _ hb => conj_corrPauli_of_adj G a e U hU hb, map_graphStabilizer G a e U hU⟩

theorem lcRule : LCRule.{u} := fun _ _ _ G _ a => by
  refine ⟨lcRule_vertex G a, fun _ e => lcRule_wires G a e, ?_⟩
  obtain ⟨B, hB, h⟩ := lcRule_exact G a
  exact ⟨B, fun v => exists_clifford_one (hB v), h⟩

theorem lcSequence : LCSequence.{u} := fun _ _ _ G _ l G' _ hG' => by
  obtain ⟨B, hB, h⟩ := lcSequence_aux l G G' hG'
  exact ⟨B, fun v => exists_clifford_one (hB v), h⟩

/-- **The main theorem of item `LOCALCOMP`.** -/
theorem statement : Statement.{u} :=
  ⟨localComplement, matrixForm, binaryTheorem2, quarterRotations, lcOperator, conjugation,
    stabilizerMap, lcRule, lcSequence⟩

end

end QCertBench.LOCALCOMP
