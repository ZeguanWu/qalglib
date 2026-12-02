import QCertBench.ANGLEERROR.Statement
import QCertBench.KITAEVMBQC.Statement
import QCertBench.JORDANWIGNER.OneQubit

/-!
# ANGLEERROR: sanity checks of the statement

The hypotheses of the claims can hold together, also in the symmetric case with nonzero errors;
with no error the pattern, its directions and the realized step are item KITAEVMBQC's, so `ErrorStep`
and `ErrorLadder` contain KITAEVMBQC's `Step` and `Ladder`; the symmetric protocol gives condition (i);
and the eigenbasis hypothesis of `Eigenphases` can hold.
-/

namespace QCertBench.ANGLEERROR.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.CLUSTER QCertBench.GADGETTHM
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC
  QCertBench.CLUSTER2DUNIV QCertBench.ANGLEERROR

noncomputable section

/-! ## The hypotheses can hold -/

/-- `w > 0`, `μ ≥ 0`, `M ≥ 1` hold together (for example `w = 1`, `μ = 0`, `M = 1`), for every `t` and
every error. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 ∧ 1 ≤ 1 :=
  ⟨one_pos, le_refl 0, le_refl 1⟩

/-- A nonzero error that follows the symmetric protocol: every error `1/10`. -/
def εSym : Errs :=
  ⟨fun _ => 1 / 10, fun _ => 1 / 10, fun _ => 1 / 10, fun _ => 1 / 10, fun _ => 1 / 10,
    fun _ => 1 / 10⟩

/-- The symmetric case holds for nonzero errors: `εSym` follows the protocol, is not zero, and has
`Ũ_ε = U_ε`. -/
example : SymmetricProtocol εSym ∧ εSym ≠ 0 ∧ uTilde εSym = uEps εSym := by
  refine ⟨⟨rfl, rfl, rfl⟩, fun h => ?_, rfl⟩
  have h1 := congrArg (fun ε : Errs => ε.psiM1 0) h
  change (1 / 10 : ℝ) = 0 at h1
  norm_num at h1

/-- The symmetric protocol gives condition (i) (the claim `Protocol`). -/
example : Protocol := by
  rintro ε ⟨h1, h2, h3⟩
  simp only [uTilde, uEps, h1, h2, h3]

/-! ## No error is item KITAEVMBQC's pattern -/

/-- With no error, the angles are item KITAEVMBQC's `kAngle`. -/
theorem eAngle_zero (φ g : ℝ) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) :
    eAngle φ g 0 e s p = kAngle φ g e s p := by
  have h1 : (0 : Errs).psiM1 = 0 := rfl
  have h2 : (0 : Errs).psiM2 = 0 := rfl
  have h3 : (0 : Errs).phi = 0 := rfl
  have h4 : (0 : Errs).psi3 = 0 := rfl
  have h5 : (0 : Errs).psi2 = 0 := rfl
  have h6 : (0 : Errs).psi1 = 0 := rfl
  simp only [eAngle, kAngle, h1, h2, h3, h4, h5, h6, Pi.zero_apply, add_zero, ← mul_neg]

/-- With no error, the directions are item KITAEVMBQC's `kDir`. -/
theorem eDir_zero (φ g : ℝ) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) :
    eDir φ g 0 e s p = kDir φ g e s p := by
  simp only [eDir, kDir, eAngle_zero]

/-- With no error, the directions of the `M`-step pattern are item KITAEVMBQC's `ladderDir`. -/
theorem eLadderDir_zero (φ g : ℝ) (s : Site 2 → Fin 2) (a : Site 2) :
    eLadderDir φ g 0 s a = ladderDir φ g s a := by
  simp only [eLadderDir, ladderDir, eDir_zero]

theorem onWire_one₂ (j : Fin 2) : onWire j (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp only [onWire, op1_one, embed_one]

/-- With no error, `U_ε = Ũ_ε = 1`. -/
theorem uEps_zero : uEps 0 = 1 ∧ uTilde 0 = 1 := by
  have h1 : (0 : Errs).psiM1 = 0 := rfl
  have h2 : (0 : Errs).psiM2 = 0 := rfl
  have h3 : (0 : Errs).phi = 0 := rfl
  have h4 : (0 : Errs).psi3 = 0 := rfl
  have h5 : (0 : Errs).psi2 = 0 := rfl
  have h6 : (0 : Errs).psi1 = 0 := rfl
  constructor <;>
    simp only [uEps, uTilde, h1, h2, h3, h4, h5, h6, Pi.zero_apply, neg_zero,
      QCertBench.JORDANWIGNER.rxMat_zero, QCertBench.EXACTUNIV.ryMat_zero,
      QCertBench.EXACTUNIV.rzMat_zero, onWire_one₂, mul_one]

/-- With no error, the realized step of (S100) is the Trotter step `U_g`. -/
theorem errStep_zero (w μ t : ℝ) (M : ℕ) : errStep w μ t M 0 = trotterStep 2 w μ t M := by
  simp only [errStep, uEps_zero.1, uEps_zero.2, conjTranspose_one, one_mul, mul_one]

/-- `ErrorStep` contains item KITAEVMBQC's `Step` (no error). -/
example (h : ErrorStep) : Step := by
  intro w μ t M hw hμ hM e s
  have := h w μ t M hw hμ hM 0 e s
  simpa only [eDir_zero, errStep_zero] using this

/-- `ErrorLadder` contains item KITAEVMBQC's `Ladder` (no error). -/
example (h : ErrorLadder) : Ladder := by
  intro w μ t M hM hw hμ s
  have := h w μ t M hM hw hμ 0 s
  simpa only [eLadderDir_zero, errStep_zero] using this

/-! ## The eigenbasis hypothesis can hold -/

/-- At `t = 0` the Trotter step is the identity. -/
theorem trotterStep_t0 (w μ : ℝ) (M : ℕ) : trotterStep 2 w μ 0 M = 1 := by
  simp [trotterStep, xxLayer, zLayer, phiM, pauliRot_zero, List.finRange_succ]

/-- The standard basis with all eigenphases `0` is an eigenbasis of the Trotter step at `t = 0`. -/
example (w μ : ℝ) (M : ℕ) :
    IsPhaseBasis (trotterStep 2 w μ 0 M) (EuclideanSpace.basisFun (Qubits 2) ℂ) 0 := by
  intro j
  simp [trotterStep_t0, act_one]

end

end QCertBench.ANGLEERROR.Sanity
