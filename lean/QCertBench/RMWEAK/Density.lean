import QCertBench.RMWEAK.Basic
import QCertBench.FIDELITY.Basic

/-!
# RMWEAK: positive semidefinite and density operators (route lemmas)

* `⟨v, ρv⟩` is real for Hermitian `ρ` and has nonnegative real part for positive semidefinite `ρ`;
* `Tr(M |u⟩⟨u|) = ⟨u, Mu⟩`, and `Re⟨u, Mu⟩ ≤ Re Tr M` for positive semidefinite `M` and unit `u`
  (through `Tr(P^⊥ M P^⊥) ≥ 0`);
* `‖Mw‖ ≤ Re Tr(M) ‖w‖` for positive semidefinite `M` (through FIDELITY's square root
  `√M`): the step of CXS14 App. C that uses "`ρ_j^⊥` is a density matrix" (`ITEM.md`, R9);
* the population `Pr = Re⟨u, ρu⟩` of a density operator lies in `[0, 1]`.
-/

namespace QCertBench.RMWEAK

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma inner_app_eq_dotProduct (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    ⟪v, app M v⟫_ℂ = star (WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, app_eq, dotProduct_comm]

lemma re_inner_app_nonneg {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (v : EuclideanSpace ℂ ι) :
    0 ≤ (⟪v, app M v⟫_ℂ).re := by
  rw [inner_app_eq_dotProduct]
  exact hM.re_dotProduct_nonneg _

/-- For Hermitian `M`, `⟨v, Mv⟩` is real. -/
lemma ofReal_re_inner_app {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v : EuclideanSpace ℂ ι) :
    (((⟪v, app M v⟫_ℂ).re : ℝ) : ℂ) = ⟪v, app M v⟫_ℂ := by
  have h : ⟪app M v, v⟫_ℂ = ⟪v, app M v⟫_ℂ := inner_app_herm hM v v
  rw [← inner_conj_symm] at h
  exact Complex.conj_eq_iff_re.1 h

/-- `Tr(M |u⟩⟨u|) = ⟨u, Mu⟩`. -/
lemma trace_mul_ketbra (M : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    trace (M * ketbra u) = ⟪u, app M u⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, app_apply, trace, diag_apply, mul_apply,
    ketbra_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [RCLike.star_def]
  ring

/-- `Tr(P^⊥ M P^⊥) = Tr M − ⟨u, Mu⟩` for unit `u`. -/
lemma trace_perp_mul_perp {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (M : Matrix ι ι ℂ) :
    trace (perp u * M * perp u) = trace M - ⟪u, app M u⟫_ℂ := by
  rw [trace_mul_cycle, perp_mul_self hu, perp, Matrix.sub_mul, Matrix.one_mul, trace_sub,
    trace_mul_comm (ketbra u), trace_mul_ketbra]

lemma posSemidef_perp_mul_perp {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (u : EuclideanSpace ℂ ι) :
    (perp u * M * perp u).PosSemidef := by
  have h := hM.mul_mul_conjTranspose_same (perp u)
  rwa [perp_conjTranspose] at h

omit [DecidableEq ι] in
lemma re_trace_nonneg {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : 0 ≤ (trace M).re :=
  (Complex.nonneg_iff.1 hM.trace_nonneg).1

/-- `Re⟨u, Mu⟩ ≤ Re Tr M` for positive semidefinite `M` and unit `u`. -/
lemma re_inner_app_le_trace {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {u : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) : (⟪u, app M u⟫_ℂ).re ≤ (trace M).re := by
  have h := re_trace_nonneg (posSemidef_perp_mul_perp hM u)
  rw [trace_perp_mul_perp hu, Complex.sub_re] at h
  linarith

omit [DecidableEq ι] in
/-- A nonzero vector is its norm times a unit vector. -/
lemma exists_unit_smul {x : EuclideanSpace ℂ ι} (hx : x ≠ 0) :
    ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ x = ((‖x‖ : ℝ) : ℂ) • u := by
  have hn : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  refine ⟨((‖x‖ : ℝ) : ℂ)⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- `‖Mw‖ ≤ Re Tr M` for positive semidefinite `M` and unit `w`, through `B = √M`:
`‖Mw‖ = Re⟨z, Mw⟩ = Re⟨Bz, Bw⟩ ≤ ‖Bz‖‖Bw‖` for the unit `z` along `Mw`, and
`‖Bx‖² = Re⟨x, Mx⟩ ≤ Re Tr M` for unit `x`. -/
lemma norm_app_le_trace_of_unit {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {w : EuclideanSpace ℂ ι}
    (hw : ‖w‖ = 1) : ‖app M w‖ ≤ (trace M).re := by
  set B := cfc Real.sqrt M with hBdef
  have hBh : Bᴴ = B := FIDELITY.sqrt_conjTranspose hM
  have hBB : B * B = M := FIDELITY.sqrt_mul_sqrt hM
  set t := (trace M).re with ht
  have ht0 : 0 ≤ t := re_trace_nonneg hM
  -- `‖Bx‖² ≤ t` for unit `x`
  have hB : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 → ‖app B x‖ ≤ √t := by
    intro x hx
    have h1 : ‖app B x‖ ^ 2 = (⟪x, app M x⟫_ℂ).re := by
      rw [← hBB, app_mul, ← inner_app, hBh]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    have h2 := re_inner_app_le_trace hM hx
    rw [← h1] at h2
    exact Real.le_sqrt_of_sq_le h2
  rcases eq_or_ne (app M w) 0 with h0 | h0
  · rw [h0, norm_zero]
    exact ht0
  obtain ⟨z, hz, hyz⟩ := exists_unit_smul h0
  have hnorm : ‖app M w‖ = (⟪z, app M w⟫_ℂ).re := by
    conv_rhs => rw [hyz]
    rw [inner_smul_right, inner_self_of_unit hz, mul_one, Complex.ofReal_re]
  have hinner : ⟪z, app M w⟫_ℂ = ⟪app B z, app B w⟫_ℂ := by
    rw [← hBB, app_mul, ← inner_app, hBh]
  calc ‖app M w‖ = (⟪z, app M w⟫_ℂ).re := hnorm
    _ ≤ ‖⟪z, app M w⟫_ℂ‖ := Complex.re_le_norm _
    _ = ‖⟪app B z, app B w⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖app B z‖ * ‖app B w‖ := norm_inner_le_norm _ _
    _ ≤ √t * √t := mul_le_mul (hB z hz) (hB w hw) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = t := Real.mul_self_sqrt ht0

/-- `‖Mw‖ ≤ Re Tr(M) ‖w‖` for positive semidefinite `M`. -/
lemma norm_app_le_trace {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (w : EuclideanSpace ℂ ι) :
    ‖app M w‖ ≤ (trace M).re * ‖w‖ := by
  rcases eq_or_ne w 0 with h0 | h0
  · simp [h0, app_zero]
  obtain ⟨u, hu, hwu⟩ := exists_unit_smul h0
  have h := norm_app_le_trace_of_unit hM hu
  rw [hwu, app_smul, norm_smul, Complex.norm_real, norm_norm, norm_smul, Complex.norm_real,
    norm_norm, hu, mul_one]
  have hn : 0 ≤ ‖w‖ := norm_nonneg _
  nlinarith

section DensityOp

variable {ρ : Matrix ι ι ℂ} {u : EuclideanSpace ℂ ι}

/-- `⟨u, ρu⟩ = Pr`, a real number, for a density operator. -/
lemma inner_eq_pop (hρ : IsDensity ρ) (u : EuclideanSpace ℂ ι) :
    ⟪u, app ρ u⟫_ℂ = ((pop u ρ : ℝ) : ℂ) :=
  (ofReal_re_inner_app hρ.1.isHermitian u).symm

lemma pop_nonneg (hρ : IsDensity ρ) (u : EuclideanSpace ℂ ι) : 0 ≤ pop u ρ :=
  re_inner_app_nonneg hρ.1 u

lemma pop_le_one (hρ : IsDensity ρ) (hu : ‖u‖ = 1) : pop u ρ ≤ 1 := by
  have h := re_inner_app_le_trace hρ.1 hu
  rwa [hρ.2, Complex.one_re] at h

lemma coh_nonneg (u : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) : 0 ≤ coh u ρ :=
  norm_nonneg _

/-- `Re Tr(P^⊥ ρ P^⊥) = 1 − Pr` for a density operator and unit `u`. -/
lemma re_trace_perp_mul_perp (hρ : IsDensity ρ) (hu : ‖u‖ = 1) :
    (trace (perp u * ρ * perp u)).re = 1 - pop u ρ := by
  rw [trace_perp_mul_perp hu, hρ.2, Complex.sub_re, Complex.one_re, pop]

/-- `‖P^⊥ ρ P^⊥ w‖ ≤ (1 − Pr) ‖w‖`. -/
lemma norm_perp_mul_perp_le (hρ : IsDensity ρ) (hu : ‖u‖ = 1) (w : EuclideanSpace ℂ ι) :
    ‖app (perp u * ρ * perp u) w‖ ≤ (1 - pop u ρ) * ‖w‖ := by
  have h := norm_app_le_trace (posSemidef_perp_mul_perp hρ.1 u) w
  rwa [re_trace_perp_mul_perp hρ hu] at h

/-- `ρu = Pr u + ξ` with `ξ = P^⊥ ρ u`, for a density operator. -/
lemma app_eq_pop_add (hρ : IsDensity ρ) (u : EuclideanSpace ℂ ι) :
    app ρ u = ((pop u ρ : ℝ) : ℂ) • u + app (perp u) (app ρ u) := by
  rw [← inner_eq_pop hρ u]
  exact decomp u (app ρ u)

end DensityOp

end

end QCertBench.RMWEAK
