import QCertBench.DISCADIAB.Statement

/-!
# DISCADIAB: the functional calculus of a normal matrix on its finite spectrum

For a normal matrix `W` (here: unitary walk operators), `cfc f W = ∑_{μ ∈ σ(W)} f(μ) E_μ` with the
orthogonal eigenprojections `E_μ = cfc 1_{μ} W`. The resolvent `R(z) = cfc (x ↦ (x − z)⁻¹) W`
inverts `W − z` off the spectrum, with `‖R(z)‖ ≤ 1/dist(z, σ(W))` (CAS22 (B4)).
-/

namespace QCertBench.DISCADIAB

open Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The (finite) spectrum of a matrix as a `Finset`. -/
noncomputable def spec (W : Matrix ι ι ℂ) : Finset ℂ := (Matrix.finite_spectrum W).toFinset

theorem mem_spec {W : Matrix ι ι ℂ} {z : ℂ} : z ∈ spec W ↔ z ∈ spectrum ℂ W := by
  simp [spec]

theorem continuousOn_spectrum (W : Matrix ι ι ℂ) (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ W) :=
  (Matrix.finite_spectrum W).continuousOn f

/-- The orthogonal eigenprojection `E_μ = cfc 1_{μ} W`. -/
noncomputable def eproj (W : Matrix ι ι ℂ) (μ : ℂ) : Matrix ι ι ℂ :=
  cfc (fun x => if x = μ then (1 : ℂ) else 0) W

section Normal

variable (W : Matrix ι ι ℂ)

/-- `cfc f W = ∑_{μ ∈ σ(W)} f(μ) E_μ`. -/
theorem cfc_eq_sum [IsStarNormal W] (f : ℂ → ℂ) :
    cfc f W = ∑ μ ∈ spec W, f μ • eproj W μ := by
  have h1 : cfc f W = cfc (∑ μ ∈ spec W, fun x => f μ * (if x = μ then (1 : ℂ) else 0)) W := by
    refine cfc_congr fun x hx => ?_
    rw [Finset.sum_apply]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [mem_spec.mpr hx]
  rw [h1, cfc_sum (hf := fun μ _ => continuousOn_spectrum W _)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [cfc_const_mul (f μ) (fun x => if x = μ then (1 : ℂ) else 0) W (continuousOn_spectrum W _),
    eproj]

theorem eproj_mul (μ ν : ℂ) : eproj W μ * eproj W ν = if μ = ν then eproj W μ else 0 := by
  rw [eproj, eproj, ← cfc_mul (hf := continuousOn_spectrum W _)
    (hg := continuousOn_spectrum W _)]
  split_ifs with h
  · subst h; refine cfc_congr fun x _ => ?_; split_ifs <;> simp
  · rw [← cfc_zero ℂ W]; refine cfc_congr fun x _ => ?_
    split_ifs with h1 h2 <;> simp_all

theorem star_eproj (μ : ℂ) : star (eproj W μ) = eproj W μ := by
  rw [eproj, ← cfc_star]; refine cfc_congr fun x _ => ?_; split_ifs <;> simp

theorem sum_eproj [IsStarNormal W] : ∑ μ ∈ spec W, eproj W μ = 1 := by
  have := cfc_eq_sum W (fun _ => 1)
  simpa [cfc_const_one] using this.symm

theorem sum_smul_eproj [IsStarNormal W] : ∑ μ ∈ spec W, μ • eproj W μ = W := by
  rw [← cfc_eq_sum, cfc_id' ℂ W]

theorem eproj_of_notMem {μ : ℂ} (h : μ ∉ spectrum ℂ W) : eproj W μ = 0 := by
  rw [eproj, ← cfc_zero ℂ W]
  refine cfc_congr fun x hx => ?_
  have : x ≠ μ := fun e => h (e ▸ hx)
  simp [this]

theorem cfc_mul_eproj [IsStarNormal W] (f : ℂ → ℂ) (μ : ℂ) :
    cfc f W * eproj W μ = f μ • eproj W μ := by
  by_cases hμ : μ ∈ spec W
  · rw [cfc_eq_sum, Finset.sum_mul]
    simp_rw [smul_mul_assoc, eproj_mul]
    rw [Finset.sum_eq_single μ (fun b _ hb => by simp [hb]) (fun h => absurd hμ h)]
    simp
  · rw [eproj_of_notMem W (fun h => hμ (mem_spec.mpr h)), mul_zero, smul_zero]

theorem eproj_mul_cfc [IsStarNormal W] (f : ℂ → ℂ) (μ : ℂ) :
    eproj W μ * cfc f W = f μ • eproj W μ := by
  by_cases hμ : μ ∈ spec W
  · rw [cfc_eq_sum, Finset.mul_sum]
    simp_rw [mul_smul_comm, eproj_mul]
    rw [Finset.sum_eq_single μ (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd hμ h)]
    simp
  · rw [eproj_of_notMem W (fun h => hμ (mem_spec.mpr h)), zero_mul, smul_zero]

/-- `W E_μ = μ E_μ`. -/
theorem mul_eproj [IsStarNormal W] (μ : ℂ) : W * eproj W μ = μ • eproj W μ := by
  have := cfc_mul_eproj W (fun x => x) μ
  rwa [cfc_id' ℂ W] at this

/-- `E_μ W = μ E_μ`. -/
theorem eproj_mul' [IsStarNormal W] (μ : ℂ) : eproj W μ * W = μ • eproj W μ := by
  have := eproj_mul_cfc W (fun x => x) μ
  rwa [cfc_id' ℂ W] at this

end Normal

/-! ### The resolvent -/

/-- The resolvent `R(z) = (W − z)⁻¹`, through the functional calculus. -/
noncomputable def res (W : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ := cfc (fun x => (x - z)⁻¹) W

section Res

variable (W : Matrix ι ι ℂ) [IsStarNormal W]

theorem res_eq_sum (z : ℂ) : res W z = ∑ μ ∈ spec W, (μ - z)⁻¹ • eproj W μ := cfc_eq_sum W _

theorem sub_mul_res {z : ℂ} (hz : z ∉ spectrum ℂ W) : (W - z • 1) * res W z = 1 := by
  have : W - z • 1 = cfc (fun x => x - z) W := by
    rw [cfc_sub (hf := continuousOn_spectrum W _) (hg := continuousOn_spectrum W _), cfc_id' ℂ W,
      cfc_const z W, Algebra.algebraMap_eq_smul_one]
  rw [this, res, ← cfc_mul (hf := continuousOn_spectrum W _) (hg := continuousOn_spectrum W _),
    ← cfc_one ℂ W]
  refine cfc_congr fun x hx => ?_
  have : x - z ≠ 0 := sub_ne_zero.mpr fun e => hz (e ▸ hx)
  simp [this]

theorem res_mul_sub {z : ℂ} (hz : z ∉ spectrum ℂ W) : res W z * (W - z • 1) = 1 := by
  have : W - z • 1 = cfc (fun x => x - z) W := by
    rw [cfc_sub (hf := continuousOn_spectrum W _) (hg := continuousOn_spectrum W _), cfc_id' ℂ W,
      cfc_const z W, Algebra.algebraMap_eq_smul_one]
  rw [this, res, ← cfc_mul (hf := continuousOn_spectrum W _) (hg := continuousOn_spectrum W _),
    ← cfc_one ℂ W]
  refine cfc_congr fun x hx => ?_
  have : x - z ≠ 0 := sub_ne_zero.mpr fun e => hz (e ▸ hx)
  simp [this]

/-- `‖R(z)‖ ≤ 1/d` when every eigenvalue is at distance `≥ d > 0` from `z` (CAS22 (B4)). -/
theorem norm_res_le {z : ℂ} {d : ℝ} (hd : 0 < d) (h : ∀ μ ∈ spectrum ℂ W, d ≤ ‖μ - z‖) :
    ‖res W z‖ ≤ 1 / d := by
  refine norm_cfc_le (by positivity) fun x hx => ?_
  rw [norm_inv, one_div]
  exact inv_anti₀ hd (h x hx)

end Res

/-- Resolvent identity: `R'(z) − R(z) = −R'(z)(W' − W)R(z)` (CAS22 (B1)). -/
theorem res_sub_res (W W' : Matrix ι ι ℂ) [IsStarNormal W] [IsStarNormal W'] {z : ℂ}
    (hz : z ∉ spectrum ℂ W) (hz' : z ∉ spectrum ℂ W') :
    res W' z - res W z = -(res W' z * (W' - W) * res W z) := by
  have e1 := sub_mul_res W hz
  have e2 := res_mul_sub W' hz'
  calc res W' z - res W z = res W' z * ((W - z • 1) * res W z) - (res W' z * (W' - z • 1)) * res W z := by
        rw [e1, e2, mul_one, one_mul]
    _ = -(res W' z * (W' - W) * res W z) := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel

end QCertBench.DISCADIAB
