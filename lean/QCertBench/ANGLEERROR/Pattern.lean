import QCertBench.ANGLEERROR.Symmetric

/-!
# ANGLEERROR: the error-prone pattern, (S98)–(S100)

The error-prone angles (S98)–(S99) are item KITAEVMBQC's pattern with leg angles
`errLegAngles` (the Kitaev chain's `α, β, 2gφ + γ` and `γ, β, α`, each plus its error), so its
`step_generic` gives one step and its `ladder_generic` the `M` steps. The step's operator with these
legs is `Ũ_ε† U_g U_ε` (`errStep_eq_ugL`, from `Legs.lean` and KITAEVMBQC's `mbqcForm`). In the
symmetric case the `M`-th power telescopes (`Symmetric.lean`).
-/

namespace QCertBench.ANGLEERROR

open Matrix QCertBench.CIRCUIT QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.JORDANWIGNER
  QCertBench.ZZPATTERN QCertBench.CLUSTER2DUNIV
open QCertBench.KITAEVMBQC (LegAngles kAngleG kDirG ugL legP legM pp pp_mul onWire_zero
  onWire_one step_generic ladderDirG ladder_generic gadgetOut_ne_zero uSigma_mem phiM gMu αE βE γE
  trotterStep kSites kGate kSymbols ladder ladderGate kExps stepOut uSigma Exps mbqcForm)

noncomputable section

/-- **The leg angles of the error-prone pattern** (S98)–(S99): item KITAEVMBQC's `kitaevLegs` with the
errors added, `a = (α + ε_{ψ̄^{−1}}, β + ε_{ψ̄^{−2}}, 2gφ + γ + ε_{φ̄})` and
`(b3, b2, b1) = (γ + ε_{ψ̄^3}, β + ε_{ψ̄^2}, α + ε_{ψ̄^1})`. -/
def errLegAngles (φ g : ℝ) (ε : Errs) : LegAngles :=
  ⟨fun q => αE + ε.psiM1 q, fun q => βE + ε.psiM2 q, fun q => 2 * g * φ + γE + ε.phi q,
    fun q => αE + ε.psi1 q, fun q => βE + ε.psi2 q, fun q => γE + ε.psi3 q⟩

/-- The error-prone angles are KITAEVMBQC's generic angles with `errLegAngles`. -/
lemma eAngle_eq_kAngleG (φ g : ℝ) (ε : Errs) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) :
    eAngle φ g ε e s p = kAngleG φ (errLegAngles φ g ε) e s p :=
  rfl

lemma eDir_eq_kDirG (φ g : ℝ) (ε : Errs) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) :
    eDir φ g ε e s p = kDirG φ (errLegAngles φ g ε) e s p :=
  rfl

lemma pp_eq_onWire (A B : Matrix (Fin 2) (Fin 2) ℂ) : pp A B = onWire 0 A * onWire 1 B := by
  rw [onWire_zero, onWire_one, pp_mul, Matrix.mul_one, Matrix.one_mul]

/-- **(S100)–(S102)**: the step's operator with the error-prone legs is `Ũ_ε† U_g U_ε`. -/
theorem errStep_eq_ugL (w μ t : ℝ) (M : ℕ) (ε : Errs) :
    errStep w μ t M ε = ugL (phiM w t M) (errLegAngles (phiM w t M) (gMu w μ) ε) := by
  rw [errStep_eq_legs mbqcForm]
  simp only [ugL, legP, legM, pp_eq_onWire, legAε, legBε, errLegAngles, Matrix.mul_assoc]

/-- **The claim `ErrorStep`**. -/
theorem errorStep : ErrorStep := by
  intro w μ t M _ _ _ ε e s
  have h := step_generic (phiM w t M) (errLegAngles (phiM w t M) (gMu w μ) ε) e s
  rw [← errStep_eq_ugL] at h
  exact h

/-- The outputs of a step are measured along `x̂` (they are not boxes with symbols). -/
lemma eDir_out (φ g : ℝ) (ε : Errs) (e : Exps) (s : Site 2 → Fin 2) :
    eDir φ g ε e s (sq 13 1) = xDir ∧ eDir φ g ε e s (sq 13 3) = xDir := by
  have h1 : sq 13 1 ∉ kSymbols := by decide
  have h3 : sq 13 3 ∉ kSymbols := by decide
  exact ⟨by simp only [eDir, h1, ↓reduceIte], by simp only [eDir, h3, ↓reduceIte]⟩

/-- **The claim `ErrorLadder`** ((S100)). -/
theorem errorLadder : ErrorLadder := by
  intro w μ t M hM hw hμ ε s
  have hR := ladder_generic (eDir (phiM w t M) (gMu w μ) ε) (errStep w μ t M ε)
    (fun e s => errorStep w μ t M hw hμ hM ε e s) (fun e s => eDir_out _ _ ε e s) s M hM
  exact ⟨hR, fun ψ hψ =>
    gadgetOut_ne_zero (mul_mem (uSigma_mem _) (pow_mem (errStep_mem w μ t M ε) M)) hR ψ hψ⟩

/-- **The claim `Symmetric`** ((S103), MBS-7 (i)). -/
theorem symmetric : Symmetric := by
  intro w μ t M ε h
  obtain ⟨h1, h2⟩ := symmetric_ops w μ t M ε h
  refine ⟨h1, h2, fun hM hw hμ s => ?_⟩
  have hL := (errorLadder w μ t M hM hw hμ ε s).1
  rwa [h1] at hL

end

end QCertBench.ANGLEERROR
