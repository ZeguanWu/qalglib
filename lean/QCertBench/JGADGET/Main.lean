import QCertBench.JGADGET.Valid

/-!
# JGADGET: the main theorem

`QCertBench.JGADGET.statement : Statement`: DKP07 (arXiv:0704.1263v1) Eq. (7), Proposition 8's proof
and footnote 4, p. 13, with `𝓗` of pp. 7 and 12: the pattern `𝔍(α) = X_j^{s_i} M_i^{-α} E_ij` is valid,
both its branch maps are exactly `(1/√2) J(α)`, it is strongly deterministic and realizes the
unitary `J(α)`; `𝓗` realizes `H`; and `J(α) = H P(α)`, `M^{-α} = M^0 P(α)`, `𝔍(α) = 𝓗 P(α)_i` on
branch maps.

DKP05 §2.1's identities for `J` are not part of the statement (issue JGADGET-1); they are proved as
helper lemmas in `QCertBench.JGADGET.Identities` for item JUNIV.
-/

namespace QCertBench.JGADGET

open Matrix QCertBench.PATTERNSEM

universe u

/-- **The claim `JValid`.** -/
theorem jValid : JValid.{u} := fun _ _ _ _ h α => ⟨jPattern_valid h α, hPattern_valid h⟩

/-- **The claim `JBranchMaps`.** -/
theorem jBranchMaps : JBranchMaps.{u} := fun _ _ _ _ h α s => branchMat_jPattern h α s

/-- **The claim `JRealizes`.** -/
theorem jRealizes : JRealizes.{u} := by
  refine ⟨jMat_mem_unitaryGroup, fun Q _ i j h α => ?_⟩
  have hsd := stronglyDeterministic_of_branchMat _ (branchMat_jPattern h α)
  exact ⟨hsd, deterministic_of_upToPhase _ (jPattern_valid h α) hsd.upToPhase,
    realize_of_branchMat (card_measured_jPattern h α) _ (branchMat_jPattern h α)⟩

/-- **The claim `HExample`.** -/
theorem hExample : HExample.{u} := by
  intro Q _ i j h
  have hsd := stronglyDeterministic_of_branchMat _ (branchMat_hPattern h)
  refine ⟨?_, branchMat_hPattern h, hsd,
    realize_of_branchMat (card_measured_hPattern h) _ (branchMat_hPattern h)⟩
  rw [runCmds_jPattern, runCmds_hPattern, neg_zero]

/-- **The claim `Footnote4`.** -/
theorem footnote4 : Footnote4.{u} := by
  refine ⟨jMat_eq_hadamard_mul_phase, star_ketPM_neg, fun Q _ i j h α s => ?_⟩
  rw [branchMat_jPattern h α s, branchMat_hPattern h s, Matrix.smul_mul, liftMat_mul,
    jMat_eq_hadamard_mul_phase]

/-- **The main theorem.** -/
theorem statement : Statement.{u} :=
  ⟨jValid, jBranchMaps, jRealizes, hExample, footnote4⟩

end QCertBench.JGADGET
