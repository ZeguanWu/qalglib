import QCertBench.COMPORACLE.Statement
import QCertBench.COMPORACLE.Collision

/-!
# COMPORACLE: main theorem

`QCertBench.COMPORACLE.statement` proves the item's frozen statement (`Statement.lean`): the
construction of the compressed oracle, Lemma 4.3 with Figure 1 as its proof derives it, inequality (8),
Lemma 4.1, Corollary 4.2 and Theorem 5.29 of `CFHL20`. The proofs are in the modules `Basic` (one
register), `Tensor`, `Query`, `Runs`, `Fourier`, `Decomp`, `Local`, `Block`, `Lemma41`, `Cor42`,
`Steps` and `Collision`.
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS

noncomputable section

theorem compUnitary_claim : CompUnitary := fun _ _ _ _ _ _ _ => comp_mem_unitaryGroup

theorem purifiedStart_claim : PurifiedStart := fun _ _ _ _ _ _ _ =>
  ⟨purStart_apply, comp_purStart⟩

theorem purification_claim : Purification := by
  intro X Y _ _ _ _ _ k Z _ _ A t
  refine ⟨fun H v => ?_, fun D v hD => purRun_bot A t v hD, trOracle_purRun A t⟩
  rw [purRun_eq, purMix_table]

theorem compressedRun_claim : CompressedRun := fun _ _ _ _ _ _ _ _ _ _ _ A t => compRun_eq A t

theorem fourierAction_claim : FourierAction := fun _ _ _ _ _ _ _ _ _ _ _ xs yh z Γ =>
  cO_fourierIn xs yh z Γ

theorem supportSize_claim : SupportSize := fun _ _ _ _ _ _ _ _ _ _ _ A _ ht p hp =>
  compRun_sizeLE A ht p hp

theorem lemma43_claim : Lemma43 := fun _ _ _ _ yh => ⟨fun h u r => cOreg_eq_gamma h u r, cOreg_zero⟩

theorem ineq8_claim : Ineq8 := fun _ _ _ _ yh L => ineq8 yh L

theorem lemma41_claim : Lemma41 := fun _ _ _ _ _ _ _ ℓ xs ys Pi hxs hPi =>
  lemma41 ℓ xs ys Pi hxs hPi

theorem corollary42_claim : Corollary42 := fun _ _ _ _ _ _ _ _ _ _ _ ℓ A out R _ =>
  corollary42 ℓ A out R

theorem theorem529_claim : Theorem529 := fun _ _ _ _ _ _ _ _ _ _ _ A out hk =>
  theorem529 out A hk

theorem theorem529BigO_claim : Theorem529BigO :=
  ⟨640 * Real.exp 1 ^ 2 + 4, by positivity, fun _ _ _ _ _ _ _ _ _ _ _ A out hk hq =>
    theorem529_bigO out A hk hq⟩

/-- **The item's statement.** -/
theorem statement : Statement :=
  ⟨compUnitary_claim, purifiedStart_claim, purification_claim, compressedRun_claim,
    fourierAction_claim, supportSize_claim, lemma43_claim, ineq8_claim, lemma41_claim,
    corollary42_claim, theorem529_claim, theorem529BigO_claim⟩

end

end QCertBench.COMPORACLE
