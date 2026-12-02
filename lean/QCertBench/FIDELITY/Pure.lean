import QCertBench.FIDELITY.Basic
import QCertBench.TRACEDIST.Pure

/-!
# FIDELITY: pure states

TQI Proposition 3.13: `F(P, vv*) = √(v*Pv)` (3.80) and `F(uu*, vv*) = |⟨u, v⟩|` (3.81), through the
rank-one operator `√P vv* √P = ww*`, `w = √P v`, of TQI (3.82). TQI reads the trace of the square
root off the one nonzero eigenvalue; here the square root is written down, `√(ww*) = ww*/‖w‖`, which
is the same computation.
-/

namespace QCertBench.FIDELITY

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `ww* ww* = ‖w‖² ww*`. -/
lemma ketbra_mul_ketbra (w : EuclideanSpace ℂ ι) :
    ketbra w * ketbra w = ((‖w‖ ^ 2 : ℝ) : ℂ) • ketbra w := by
  have h : star (WithLp.ofLp w) ⬝ᵥ WithLp.ofLp w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← trace_ketbra, ketbra_eq_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [ketbra_eq_vecMulVec, vecMulVec_mul_vecMulVec, h]
  ext x y
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- `Tr √(ww*) = ‖w‖`: the square root is `ww*/‖w‖`. -/
lemma trace_sqrt_ketbra (w : EuclideanSpace ℂ ι) :
    trace (cfc Real.sqrt (ketbra w)) = (‖w‖ : ℂ) := by
  by_cases hw : ‖w‖ = 0
  · have h0 : ketbra w = 0 := by
      rw [norm_eq_zero.1 hw]
      ext x y
      simp [ketbra_apply]
    rw [h0, sqrt_zero, trace_zero, hw, Complex.ofReal_zero]
  · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hc : ((‖w‖⁻¹ : ℝ) : ℂ) * (‖w‖ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hw, Complex.ofReal_one]
    have hS : (((‖w‖⁻¹ : ℝ) : ℂ) • ketbra w).PosSemidef := by
      refine (posSemidef_ketbra w).smul ?_
      rw [Complex.zero_le_real]
      exact inv_nonneg.2 hpos.le
    have hmul : ((‖w‖⁻¹ : ℝ) : ℂ) • ketbra w * (((‖w‖⁻¹ : ℝ) : ℂ) • ketbra w) = ketbra w := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ketbra_mul_ketbra, smul_smul, smul_smul]
      have : ((‖w‖⁻¹ : ℝ) : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) = 1 := by
        push_cast at hc ⊢
        calc _ = ((‖w‖ : ℂ)⁻¹ * (‖w‖ : ℂ)) * ((‖w‖ : ℂ)⁻¹ * (‖w‖ : ℂ)) := by ring
          _ = 1 := by rw [hc, one_mul]
      rw [this, one_smul]
    rw [sqrt_eq_of_mul_self hS hmul, trace_smul, trace_ketbra, smul_eq_mul]
    push_cast at hc ⊢
    calc (‖w‖ : ℂ)⁻¹ * (‖w‖ : ℂ) ^ 2 = ((‖w‖ : ℂ)⁻¹ * (‖w‖ : ℂ)) * (‖w‖ : ℂ) := by ring
      _ = (‖w‖ : ℂ) := by rw [hc, one_mul]

omit [DecidableEq ι] in
/-- `v*Pv = Tr(P vv*)`. -/
lemma dotProduct_mulVec_eq_trace (P : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    star (WithLp.ofLp v) ⬝ᵥ (P *ᵥ WithLp.ofLp v) = trace (P * ketbra v) := by
  rw [ketbra_eq_vecMulVec, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- **TQI (3.82)**: `√P vv* √P = ww*` for `w = √P v`. -/
lemma sqrt_ketbra_sqrt {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (v : EuclideanSpace ℂ ι) :
    cfc Real.sqrt P * ketbra v * cfc Real.sqrt P =
      ketbra (WithLp.toLp 2 (cfc Real.sqrt P *ᵥ WithLp.ofLp v)) := by
  rw [ketbra_eq_vecMulVec, ketbra_eq_vecMulVec, mul_vecMulVec, vecMulVec_mul]
  simp only [star_mulVec, sqrt_conjTranspose hP]

/-- **TQI (3.80)**, Proposition 3.13: `F(P, vv*) = √(v*Pv)`. -/
theorem fidelity_ketbra {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (v : EuclideanSpace ℂ ι) :
    fidelity P (ketbra v) = √(star v.ofLp ⬝ᵥ (P *ᵥ v.ofLp)).re := by
  set w : EuclideanSpace ℂ ι := WithLp.toLp 2 (cfc Real.sqrt P *ᵥ WithLp.ofLp v) with hw
  have hketbra := sqrt_ketbra_sqrt hP v
  have h1 : (fidelity P (ketbra v) : ℂ) = (‖w‖ : ℂ) := by
    rw [fidelity_comm hP (posSemidef_ketbra v), ← trace_sqrt_conj (posSemidef_ketbra v) hP,
      hketbra, trace_sqrt_ketbra]
  have h2 : star v.ofLp ⬝ᵥ (P *ᵥ v.ofLp) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct_mulVec_eq_trace, ← trace_ketbra w, ← hketbra,
      trace_mul_comm (cfc Real.sqrt P * ketbra v), ← Matrix.mul_assoc, sqrt_mul_sqrt hP]
  rw [h2, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg w)]
  exact_mod_cast h1

/-- **TQI (3.81)**, Proposition 3.13: `F(uu*, vv*) = |⟨u, v⟩|` for all vectors. -/
theorem fidelity_ketbra_ketbra (u v : EuclideanSpace ℂ ι) :
    fidelity (ketbra u) (ketbra v) = ‖⟪u, v⟫_ℂ‖ := by
  rw [fidelity_ketbra (posSemidef_ketbra u), dotProduct_mulVec_eq_trace, trace_ketbra_mul_ketbra,
    Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

/-- **The claim `PureStates`** (TQI (3.80), (3.81); NC (9.60)). -/
theorem pureStates_claim : PureStates := fun _ _ _ =>
  ⟨fun _ v hP => fidelity_ketbra hP v, fidelity_ketbra_ketbra, fun ψ _ _ hρ => by
    rw [fidelity_comm (posSemidef_ketbra ψ) hρ.1, fidelity_ketbra hρ.1]⟩

end

end QCertBench.FIDELITY
