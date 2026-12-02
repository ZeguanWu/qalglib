import QCertBench.CZCNOTPAT.Rot

/-!
# CZCNOTPAT: the main theorem

`QCertBench.CZCNOTPAT.statement : Statement`, from the branch maps of the five printed patterns:
`∧𝒵` and CNOT in `Small`, the wire, `P(α)` and the general rotation in `Rot`.

## Lemmas for later items (not part of the statement)

Each of the five patterns is strongly deterministic up to a global phase (BKMP07's notion, item
PATTERNSEM's `StronglyDeterministicUpToPhase`): its branch maps are unit phases of one matrix. The
block lists this, but neither source states it for these patterns (`ITEM.md`, R7), so it is proved
here as lemmas, not claimed.
-/

namespace QCertBench.CZCNOTPAT

open Matrix QCertBench.PATTERNSEM

noncomputable section

/-- **The main theorem.** -/
theorem statement : Statement :=
  ⟨cz, wire, phase, rotation, cnot⟩

theorem czPattern_upToPhase : StronglyDeterministicUpToPhase czPattern :=
  upToPhase_of_branches (P := czPattern) czMat 1 (fun _ => 1) (fun _ => by simp) branchMat_cz

theorem wirePattern_upToPhase : StronglyDeterministicUpToPhase wirePattern :=
  upToPhase_of_branches (P := chain3 0) _ _ _ (fun _ => norm_chainSign _ _)
    (branchMat_chain3 0 wirePattern_valid)

theorem phasePattern_upToPhase (α : ℝ) : StronglyDeterministicUpToPhase (phasePattern α) :=
  upToPhase_of_branches (P := chain3 (-α)) _ _ _ (fun _ => norm_chainSign _ _)
    (branchMat_chain3 (-α) (phasePattern_valid α))

theorem rotationPattern_upToPhase (α β γ : ℝ) :
    StronglyDeterministicUpToPhase (rotationPattern α β γ) :=
  upToPhase_of_branches (P := rotationPattern α β γ) _ _ _ (fun _ => norm_rotPhase _ _ _ _ _ _)
    (branchMat_rotation α β γ)

theorem cnotPattern_upToPhase : StronglyDeterministicUpToPhase cnotPattern :=
  upToPhase_of_branches (P := cnotPattern) cnotMat _ cnotPhase norm_cnotPhase branchMat_cnot

end

end QCertBench.CZCNOTPAT
