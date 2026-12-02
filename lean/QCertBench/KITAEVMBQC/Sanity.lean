import QCertBench.KITAEVMBQC.Statement

/-!
# KITAEVMBQC: sanity checks of the statement

The hypotheses of the claims can hold together; the drawing of Fig. S3(a) and its placement are as
described; with no incoming byproduct the outcome sums are the printed (S39)–(S45); the step-to-step
joins put the outputs of one step on the inputs of the next; and the measurement rounds put the
`R_zz` centre after the open boxes it reads.
-/

namespace QCertBench.KITAEVMBQC

open QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.ZZPATTERN QCertBench.JORDANWIGNER

/-! ## The hypotheses can hold -/

/-- `w > 0`, `μ ≥ 0`, `M ≥ 1` hold together (for example `w = 1`, `μ = 0`, `M = 1`), for every `t`. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ 1 ≤ 1 :=
  ⟨one_pos, le_refl 0, le_refl 1⟩

/-! ## The drawing of Fig. S3(a) -/

/-- 28 sites, 24 of them in the body, 13 boxes with symbols, all in the body. -/
example : kSites.card = 28 ∧ kGate.CM.card = 24 ∧ kSymbols.card = 13 ∧
    kSymbols ⊆ kSites := by
  decide

/-- The `R_zz` pattern of Fig. S1(a) (item ZZPATTERN) sits on columns `5`–`9`: its sites moved four columns
to the right are sites of Fig. S3(a), with the centre `(2,2)` at `(6,2)`. -/
example : ∀ a ∈ sites₂, sq (a 0 + 4) (a 1) ∈ kSites := by
  decide

/-- Logical qubit `1` enters at `(1,1)` and leaves at `(13,3)`; qubit `2` enters at `(1,3)` and leaves at
`(13,1)` (the labels of Fig. S3(a)). -/
example : (kGate.inp 0 : Site 2) = sq 1 1 ∧ (kGate.inp 1 : Site 2) = sq 1 3 ∧
    (kGate.out 0 : Site 2) = sq 13 3 ∧ (kGate.out 1 : Site 2) = sq 13 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## The printed sums (S39)–(S45), with no incoming byproduct -/

section Printed

variable (s : Site 2 → Fin 2)

/-- (S39). -/
example : sPhi12 0 s =
    s (sq 2 1) + s (sq 2 3) + s (sq 4 1) + s (sq 4 3) + s (sq 6 1) + s (sq 6 3) + s (sq 7 2) := by
  simp [sPhi12]
  rfl

/-- (S40), qubit `1`. -/
example : sPsiM1 0 s 0 = s (sq 1 1) ∧
    sPhi 0 s 0 = sPsiM1 0 s 0 + s (sq 3 1) ∧
    sPsi3 0 s 0 = sPhi 0 s 0 + s (sq 5 1) + s (sq 6 2) + s (sq 7 3) + s (sq 9 3) ∧
    sPsi1 0 s 0 = sPsi3 0 s 0 + s (sq 11 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [sPsiM1, sPhi, sPsi3, sPsi1, rowA, rowB, show (0 : Exps).z = 0 from rfl]

/-- (S41), qubit `1`. -/
example : sPsiM2 0 s 0 = s (sq 2 1) ∧
    sPsi2 0 s 0 = sPsiM2 0 s 0 + s (sq 4 1) + s (sq 6 1) + s (sq 7 2) + s (sq 8 3) + s (sq 10 3) := by
  refine ⟨?_, ?_⟩ <;>
    simp [sPsiM2, sPsi2, rowA, rowB, show (0 : Exps).x = 0 from rfl]

/-- (S42), qubit `2`. -/
example : sPsiM1 0 s 1 = s (sq 1 3) ∧
    sPhi 0 s 1 = sPsiM1 0 s 1 + s (sq 3 3) ∧
    sPsi3 0 s 1 = sPhi 0 s 1 + s (sq 5 3) + s (sq 6 2) + s (sq 7 1) + s (sq 9 1) ∧
    sPsi1 0 s 1 = sPsi3 0 s 1 + s (sq 11 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [sPsiM1, sPhi, sPsi3, sPsi1, rowA, rowB, show (0 : Exps).z = 0 from rfl]

/-- (S43), qubit `2`. -/
example : sPsiM2 0 s 1 = s (sq 2 3) ∧
    sPsi2 0 s 1 = sPsiM2 0 s 1 + s (sq 4 3) + s (sq 6 3) + s (sq 7 2) + s (sq 8 1) + s (sq 10 1) := by
  refine ⟨?_, ?_⟩ <;>
    simp [sPsiM2, sPsi2, rowA, rowB, show (0 : Exps).x = 0 from rfl]

/-- (S45): `S_{Z_1} = S_{ψ̄_1^1}`, `S_{X_1} = S_{ψ̄_1^2} + s(12,3)`, `S_{Z_2} = S_{ψ̄_2^1}`,
`S_{X_2} = S_{ψ̄_2^2} + s(12,1)`. -/
example : (stepOut 0 s).z 0 = sPsi1 0 s 0 ∧ (stepOut 0 s).x 0 = sPsi2 0 s 0 + s (sq 12 3) ∧
    (stepOut 0 s).z 1 = sPsi1 0 s 1 ∧ (stepOut 0 s).x 1 = sPsi2 0 s 1 + s (sq 12 1) := by
  refine ⟨rfl, ?_, rfl, ?_⟩ <;> simp [stepOut, rowB]

end Printed

/-! ## `M` steps -/

/-- One step is Fig. S3(a) itself. -/
example : ladder 1 = kSites := by
  decide

/-- Step `1` is reflected: its inputs `(1,1)`, `(1,3)` are the outputs `(13,3)`, `(13,1)` of step `0` (qubit
`1` and qubit `2`), its centre is `(18,2)`, and after two steps qubit `1` is back on row `1`. -/
example : stepMap 1 (sq 1 1) = stepMap 0 (sq 13 3) ∧ stepMap 1 (sq 1 3) = stepMap 0 (sq 13 1) ∧
    stepMap 1 (sq 6 2) = sq 18 2 ∧ ladderOut 2 0 = sq 25 1 ∧ ladderOut 2 1 = sq 25 3 := by
  decide

/-- Two steps: 54 sites, two rows of 25 and four rungs. -/
example : (ladder 2).card = 54 := by
  decide

/-- The step of a site and its coordinates in that step: column `13` of step `0` is read as an output of
step `0`, column `14` as column `2` of step `1`. -/
example : stepIdx (sq 13 1) = 0 ∧ stepIdx (sq 14 3) = 1 ∧ stepUnmap 1 (sq 14 3) = sq 2 1 ∧
    stepIdx (sq 1 1) = 0 := by
  decide

/-- The `R_zz` centre is measured after the open boxes `(6,1)`, `(6,3)`, `(7,2)` that its sign reads, and
after the first legs; step `1` comes after step `0`. -/
example : measRank (sq 6 1) < measRank (sq 6 2) ∧ measRank (sq 7 2) < measRank (sq 6 2) ∧
    measRank (sq 4 3) < measRank (sq 6 2) ∧ measRank (sq 6 2) < measRank (sq 10 3) ∧
    measRank (sq 13 3) < measRank (sq 14 3) := by
  decide

/-- One step has the source's counts for `N = 2`: 24 and 13. -/
example : slcsCount kGate (fun a => (a : Site 2) ∈ ({sq 1 1, sq 1 3} : Finset (Site 2))) = 24 ∧
    ccsCount kGate (fun a => (a : Site 2) ∈ kSymbols) = 13 := by
  decide

end QCertBench.KITAEVMBQC
