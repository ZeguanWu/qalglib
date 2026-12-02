import QCertBench.GENTLEMEAS.Statement
import QCertBench.TRACEDIST.Main
import QCertBench.FIDELITY.Main
import QCertBench.DENSITY.Basic

/-!
# GENTLEMEAS: pure states

* `winterF_ketbra`: `F(uu*, σ) = Re(u*σu)`; `winterF_ketbra_ketbra`: `F(uu*, vv*) = |⟨u, v⟩|²` (item
  TRACEDIST's `trace_ketbra_mul_ketbra`).
* `fidelityConvention`: `F(uu*, σ) = F_root(uu*, σ)²`, from item FIDELITY's `fidelity_ketbra`.
* `lemma7`: item TRACEDIST's `D(uu*, vv*) = √(1 − |⟨u, v⟩|²)` squared.
* `lemma8Sub`: for `‖φ‖ = r ≤ 1`, write `φ = r v` with `‖v‖ = 1`. Item TRACEDIST's (1.184) gives
  `‖uu* − r²vv*‖₁² = (1 + r²)² − 4r²|⟨u, v⟩|²`, and `(1 + r²)² ≤ 4` gives `D² ≤ 1 − r²|⟨u, v⟩|² = 1 − F`.
-/

namespace QCertBench.GENTLEMEAS

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.FIDELITY
open scoped InnerProductSpace ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `F(uu*, σ) = Re(u*σu)`. -/
lemma winterF_ketbra (u : EuclideanSpace ℂ ι) (σ : Matrix ι ι ℂ) :
    winterF (ketbra u) σ = (star u.ofLp ⬝ᵥ (σ *ᵥ u.ofLp)).re := by
  rw [winterF, trace_mul_comm, ← dotProduct_mulVec_eq_trace]

/-- `F(uu*, vv*) = |⟨u, v⟩|²`. -/
lemma winterF_ketbra_ketbra (u v : EuclideanSpace ℂ ι) :
    winterF (ketbra u) (ketbra v) = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  rw [winterF, trace_ketbra_mul_ketbra, Complex.ofReal_re]

/-- **`FidelityConvention`**: Winter's `F` is the squared root fidelity for pure `ρ`. -/
theorem fidelityConvention : FidelityConvention := by
  intro ι _ _ u σ hu hσ
  rw [fidelity_comm (posSemidef_ketbra u) hσ.1, fidelity_ketbra hσ.1 u, winterF_ketbra]
  exact (Real.sq_sqrt (hσ.1.re_dotProduct_nonneg u.ofLp)).symm

/-- **`Lemma7`**: `1 − F = D²` for pure states. -/
theorem lemma7 : Lemma7 := by
  intro ι _ _ u v hu hv
  rw [(pureStates_claim ι u v hu hv).2.2, winterF_ketbra_ketbra]
  have hc : ‖⟪u, v⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
      _ = 1 := by rw [hu, hv, one_mul]
  rw [Real.sq_sqrt (by nlinarith [norm_nonneg ⟪u, v⟫_ℂ])]

/-- `ketbra (r • v) = r² • ketbra v` for real `r`. -/
lemma ketbra_real_smul (r : ℝ) (v : EuclideanSpace ℂ ι) :
    ketbra (r • v) = ((r ^ 2 : ℝ) : ℂ) • ketbra v := by
  ext x y
  simp only [ketbra_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- **`Lemma8Sub`**: `D² ≤ 1 − F` for pure `ρ` and a rank-one `σ = φφ*` with `‖φ‖ ≤ 1`. -/
theorem lemma8Sub : Lemma8Sub := by
  intro ι _ _ u φ hu hφ
  by_cases h0 : φ = 0
  · subst h0
    have hk : ketbra (0 : EuclideanSpace ℂ ι) = 0 := by
      ext x y
      simp [ketbra_apply]
    rw [hk, traceDist, sub_zero, traceNorm_of_posSemidef (posSemidef_ketbra u),
      (isDensity_ketbra hu).2, winterF, Matrix.mul_zero, trace_zero]
    norm_num
  · set r := ‖φ‖ with hr
    have hr0 : 0 < r := norm_pos_iff.mpr h0
    set v : EuclideanSpace ℂ ι := r⁻¹ • φ with hvdef
    have hv : ‖v‖ = 1 := by
      rw [hvdef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_cancel₀ hr0.ne']
    have hφv : φ = r • v := by
      rw [hvdef, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hc : ‖⟪u, v⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
        _ = 1 := by rw [hu, hv, one_mul]
    have hF : winterF (ketbra u) (ketbra φ) = r ^ 2 * ‖⟪u, v⟫_ℂ‖ ^ 2 := by
      rw [winterF_ketbra_ketbra, hφv, inner_smul_right_eq_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr0]
      ring
    have hT : traceNorm (ketbra u - ketbra φ) =
        √((1 + r ^ 2) ^ 2 - 4 * 1 * r ^ 2 * ‖⟪u, v⟫_ℂ‖ ^ 2) := by
      rw [← traceNorm_pureDiff hu hv zero_le_one (sq_nonneg r), hφv, ketbra_real_smul]
      simp
    have hpos : 0 ≤ (1 + r ^ 2) ^ 2 - 4 * 1 * r ^ 2 * ‖⟪u, v⟫_ℂ‖ ^ 2 := by
      have : ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ⟪u, v⟫_ℂ]
      nlinarith [sq_nonneg (1 - r ^ 2), sq_nonneg r]
    have hr1 : r ^ 2 ≤ 1 := by nlinarith
    rw [traceDist, hT, div_pow, Real.sq_sqrt hpos, hF]
    nlinarith [sq_nonneg r, norm_nonneg ⟪u, v⟫_ℂ]

end QCertBench.GENTLEMEAS
