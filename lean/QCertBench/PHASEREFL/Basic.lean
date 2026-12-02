import QCertBench.PHASEREFL.Statement
import QCertBench.AA.Main

/-!
# PHASEREFL: basic facts about the definitions

`e^{iθ}` at `±π`, the operators written out as formulas and on good and bad vectors, the inner
products of `ψ` with its good and bad parts, and the algebra of `ActsAs` (YLC's matrix notation).
-/

namespace QCertBench.PHASEREFL

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## `e^{iθ}` -/

lemma expI_pi : expI Real.pi = -1 := by
  rw [expI, Complex.exp_pi_mul_I]

lemma expI_neg_pi : expI (-Real.pi) = -1 := by
  rw [expI, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma expI_add (x y : ℝ) : expI (x + y) = expI x * expI y := by
  rw [expI, expI, expI, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma expI_zero : expI 0 = 1 := by
  simp [expI]

lemma expI_mul_expI_neg (x : ℝ) : expI x * expI (-x) = 1 := by
  rw [← expI_add, add_neg_cancel, expI_zero]

lemma norm_expI (x : ℝ) : ‖expI x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

lemma conj_expI (x : ℝ) : conj (expI x) = expI (-x) := by
  rw [expI, expI, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg]

lemma expI_pi_or {x : ℝ} (h : x = Real.pi ∨ x = -Real.pi) : expI x = -1 := by
  rcases h with rfl | rfl
  · exact expI_pi
  · exact expI_neg_pi

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## The operators as formulas -/

lemma phaseSub_apply (K : Submodule ℂ E) [K.HasOrthogonalProjection] (φ : ℝ) (x : E) :
    phaseSub K φ x = x + (expI φ - 1) • K.starProjection x := by
  simp [phaseSub]

lemma phaseState_apply (ψ : E) (φ₀ : ℝ) (x : E) :
    phaseState ψ φ₀ x = x + (expI φ₀ - 1) • (⟪ψ, x⟫_ℂ • ψ) := by
  simp [phaseState]

lemma phaseIter_apply (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) (φ₀ φ : ℝ)
    (x : E) : phaseIter K ψ φ₀ φ x = -phaseState ψ φ₀ (phaseSub K φ x) := by
  simp [phaseIter]

lemma ylcSs_eq (s : E) (α : ℝ) : ylcSs s α = phaseState s (-α) := by
  rw [ylcSs, phaseState]
  module

lemma ylcSt_eq (t : E) (β : ℝ) : ylcSt t β = phaseState t β := by
  rw [ylcSt, phaseState]
  module

/-- `S_K(φ)` multiplies vectors of `K` by `e^{iφ}`. -/
lemma phaseSub_of_mem {K : Submodule ℂ E} [K.HasOrthogonalProjection] (φ : ℝ) {g : E}
    (hg : g ∈ K) : phaseSub K φ g = expI φ • g := by
  rw [phaseSub_apply, Submodule.starProjection_eq_self_iff.mpr hg]
  module

/-- `S_K(φ)` fixes `Kᗮ`. -/
lemma phaseSub_of_mem_orthogonal {K : Submodule ℂ E} [K.HasOrthogonalProjection] (φ : ℝ) {b : E}
    (hb : b ∈ Kᗮ) : phaseSub K φ b = b := by
  rw [phaseSub_apply, (Submodule.starProjection_apply_eq_zero_iff K).mpr hb, smul_zero, add_zero]

/-! ## `ψ` and its good and bad parts -/

/-- `⟨Ψ|Ψ₁⟩ = a`. -/
lemma inner_good (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) :
    ⟪ψ, ROT2.good K ψ⟫_ℂ = (ROT2.succProb K ψ : ℂ) := by
  have h : ⟪ROT2.good K ψ + ROT2.bad K ψ, ROT2.good K ψ⟫_ℂ = (ROT2.succProb K ψ : ℂ) := by
    rw [inner_add_left, ROT2.inner_bad_good, add_zero, inner_self_eq_norm_sq_to_K, ROT2.succProb]
    push_cast
    rfl
  rwa [ROT2.good_add_bad] at h

/-- `⟨Ψ₁|Ψ⟩ = a`. -/
lemma inner_good_left (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) :
    ⟪ROT2.good K ψ, ψ⟫_ℂ = (ROT2.succProb K ψ : ℂ) := by
  rw [← inner_conj_symm, inner_good, Complex.conj_ofReal]

/-- `‖Ψ₀‖² = 1 − a` for a unit `ψ`. -/
lemma norm_bad_sq (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ψ : E} (hψ : ‖ψ‖ = 1) :
    ‖ROT2.bad K ψ‖ ^ 2 = 1 - ROT2.succProb K ψ := by
  have h := ROT2.norm_sq_eq K ψ
  rw [hψ, one_pow] at h
  linarith

/-- `⟨Ψ|Ψ₀⟩ = 1 − a` for a unit `ψ`. -/
lemma inner_bad (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ψ : E} (hψ : ‖ψ‖ = 1) :
    ⟪ψ, ROT2.bad K ψ⟫_ℂ = 1 - (ROT2.succProb K ψ : ℂ) := by
  have h := norm_bad_sq K hψ
  have h' : ((‖ROT2.bad K ψ‖ : ℝ) : ℂ) ^ 2 = ((1 - ROT2.succProb K ψ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, h]
  push_cast at h'
  have h2 : ⟪ROT2.good K ψ + ROT2.bad K ψ, ROT2.bad K ψ⟫_ℂ = 1 - (ROT2.succProb K ψ : ℂ) := by
    rw [inner_add_left, ROT2.inner_good_bad, zero_add, inner_self_eq_norm_sq_to_K]
    exact h'
  rwa [ROT2.good_add_bad] at h2

/-- `‖Ψ₁‖ = √a`. -/
lemma norm_good (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) :
    ‖ROT2.good K ψ‖ = Real.sqrt (ROT2.succProb K ψ) := by
  rw [ROT2.succProb, Real.sqrt_sq (norm_nonneg _)]

/-- `‖Ψ₀‖ = √(1 − a)` for a unit `ψ`. -/
lemma norm_bad (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ψ : E} (hψ : ‖ψ‖ = 1) :
    ‖ROT2.bad K ψ‖ = Real.sqrt (1 - ROT2.succProb K ψ) := by
  rw [← norm_bad_sq K hψ, Real.sqrt_sq (norm_nonneg _)]

/-! ## YLC's matrix notation -/

lemma onPlane_mulVec (tbar t : E) (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    onPlane tbar t (M *ᵥ v) = (M 0 0 * v 0 + M 0 1 * v 1) • tbar + (M 1 0 * v 0 + M 1 1 * v 1) • t := by
  simp [onPlane, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A map acts on the plane by `M` when it sends `|t̄⟩` and `|t⟩` to the columns of `M`. -/
lemma actsAs_of {tbar t : E} {T : E →L[ℂ] E} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h0 : T tbar = M 0 0 • tbar + M 1 0 • t) (h1 : T t = M 0 1 • tbar + M 1 1 • t) :
    ActsAs tbar t T M := by
  intro v
  rw [onPlane, map_add, map_smul, map_smul, h0, h1, onPlane_mulVec]
  module

lemma ActsAs.mul {tbar t : E} {T S : E →L[ℂ] E} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : ActsAs tbar t T M) (hS : ActsAs tbar t S N) : ActsAs tbar t (T * S) (M * N) := by
  intro v
  change T (S (onPlane tbar t v)) = _
  rw [hS, hT, Matrix.mulVec_mulVec]

lemma ActsAs.neg {tbar t : E} {T : E →L[ℂ] E} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : ActsAs tbar t T M) : ActsAs tbar t (-T) (-M) := by
  intro v
  rw [_root_.neg_apply, hT, Matrix.neg_mulVec, onPlane, onPlane]
  simp only [Pi.neg_apply, neg_smul]
  abel

end Abstract

end

end QCertBench.PHASEREFL
