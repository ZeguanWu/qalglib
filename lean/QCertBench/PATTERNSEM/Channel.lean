import QCertBench.PATTERNSEM.Valid
import QCertBench.CPTP.Main

/-!
# PATTERNSEM: Proposition 5 (`Channel`)

Proof module. For a valid pattern, `Σ_𝐬 ⟨A_𝐬 u, A_𝐬 v⟩ = ⟨u, v⟩` (`sum_inner_branchMap`, from
`sum_inner_run` and `runCmds_facts`), so `Σ_𝐬 A_𝐬† A_𝐬 = I` (`sum_branchMat`), and item `CPTP`'s
Kraus criterion (TQI Corollary 2.27: `isCompletelyPositive_of_kraus`,
`isTracePreserving_of_kraus`) makes the realized map a channel (`channel`). Also: branch
probabilities (`branchProb_ketbra`, `branchProb_nonneg`, `sum_branchProb`), and the realized map on
pure states (`realize_ketbra`).
-/

namespace QCertBench.PATTERNSEM

open Matrix QCertBench.VREG QCertBench.DENSITY QCertBench.PATTERN QCertBench.CPTP
open scoped InnerProductSpace ComplexOrder

noncomputable section

universe u c

variable {Q : Type*} [DecidableEq Q]

/-- `castReg` between equal sets preserves inner products. -/
lemma inner_castReg {S T : Finset Q} (h : S = T) (u v : Reg S) :
    ⟪castReg S T u, castReg S T v⟫_ℂ = ⟪u, v⟫_ℂ := by
  subst h
  rw [castReg, dif_pos rfl]
  exact LinearIsometryEquiv.inner_map_map _ _ _

/-- **`Σ_𝐬 ⟨A_𝐬 u, A_𝐬 v⟩ = ⟨u, v⟩`** for a valid pattern. -/
theorem sum_inner_branchMap (P : Pattern Q) (hP : P.Valid) (u v : Reg P.I) :
    ∑ s : Outcomes P, ⟪branchMap P s u, branchMap P s v⟫_ℂ = ⟪u, v⟫_ℂ := by
  obtain ⟨hfit, hO, hM, hnd, hca⟩ := runCmds_facts P hP
  have h : ∀ (s : Outcomes P) (w : Reg P.I), branchMap P s w =
      castReg (liveAfter (runCmds P) P.I) P.O
        (run (override 0 (P.V \ P.O) s) (runCmds P) P.I w) := fun _ _ => rfl
  simp only [h, inner_castReg hO]
  exact sum_inner_run (runCmds P) P.I 0 (P.V \ P.O) hM hfit hnd hca u v

/-- **`Σ_𝐬 A_𝐬† A_𝐬 = I`** for a valid pattern (DKP07 Proposition 5's identity). -/
theorem sum_branchMat (P : Pattern Q) (hP : P.Valid) :
    ∑ s, (branchMat P s)ᴴ * branchMat P s = 1 := by
  ext x x'
  rw [Matrix.sum_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 orthonormal_vket x x',
    ← sum_inner_branchMap P hP]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, branchMat, linMat, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma isKrausRep_realize (P : Pattern Q) :
    IsKrausRep (realize P) (branchMat P) (branchMat P) :=
  fun _ => rfl

/-- **Proposition 5** (DKP07 pp. 10–11; DK06 §II; BKMP07 p. 4). -/
theorem channel : Channel.{u, c} := by
  intro Q _ P hP
  have hs := sum_branchMat P hP
  have hk := isKrausRep_realize P
  exact ⟨hs, hk, isCompletelyPositive_of_kraus hk, isTracePreserving_of_kraus hs hk⟩

/-! ## The realized map on pure states, and branch probabilities -/

/-- The realized map on `|q⟩⟨q|`: `Σ_𝐬 |A_𝐬 q⟩⟨A_𝐬 q|`. -/
lemma realize_ketbra (P : Pattern Q) (q : Reg P.I) :
    realize P (ketbra q) = ∑ s, ketbra (branchMap P s q) := by
  change ∑ s, branchMat P s * ketbra q * (branchMat P s)ᴴ = _
  exact Finset.sum_congr rfl fun s _ => linMat_mul_ketbra _ _

/-- DKP07 p. 9, "the probability of reaching a given state can be read off its norm":
`tr(A_𝐬 |q⟩⟨q| A_𝐬†) = ‖A_𝐬 q‖²`. -/
lemma branchProb_ketbra (P : Pattern Q) (s : Outcomes P) (q : Reg P.I) :
    branchProb P s (ketbra q) = ‖branchMap P s q‖ ^ 2 := by
  rw [branchProb, branchMat, linMat_mul_ketbra]
  have h : (ketbra (branchMap P s q)).trace = ((‖branchMap P s q‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    simp only [Matrix.trace, Matrix.diag, ketbra, Matrix.of_apply, RCLike.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, Complex.ofReal_re]

lemma branchProb_nonneg (P : Pattern Q) (s : Outcomes P)
    {ρ : Matrix (VQubits {a // a ∈ P.I}) (VQubits {a // a ∈ P.I}) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ branchProb P s ρ := by
  have h := (hρ.mul_mul_conjTranspose_same (branchMat P s)).trace_nonneg
  rw [branchProb]
  exact (Complex.nonneg_iff.1 h).1

/-- The branch probabilities of a valid pattern on a density operator sum to `1`. -/
lemma sum_branchProb (P : Pattern Q) (hP : P.Valid)
    {ρ : Matrix (VQubits {a // a ∈ P.I}) (VQubits {a // a ∈ P.I}) ℂ} (hρ : IsDensity ρ) :
    ∑ s, branchProb P s ρ = 1 := by
  have htp := isTracePreserving_of_kraus (sum_branchMat P hP) (isKrausRep_realize P)
  have h := htp ρ
  change (∑ s, branchMat P s * ρ * (branchMat P s)ᴴ).trace = ρ.trace at h
  rw [Matrix.trace_sum, hρ.2] at h
  simp only [branchProb]
  rw [← Complex.re_sum, h, Complex.one_re]

end

end QCertBench.PATTERNSEM
