import QCertBench.LTQLSP.Spectral
import QCertBench.ADIABATIC.Main
import QCertBench.ADIABATIC.Kato
import QCertBench.AA.Iterate

/-!
# LTQLSP: the AQC(3/2) bound (`AQC`)

LT20 §4.2 and App. C cite "[5, Theorem 1]" for `T = O(κ)`. Here it is derived from item `ADIABATIC`'s JRS07
Theorem 3 (`ITEM.md`, step 1). With `κ = r²` and `u(s) = 1 + s(r − 1) ∈ [1, r]`:
* the schedule (12) at `p = 3/2` is `f(s) = r²/(r² − 1)(1 − u⁻²)` (`schedule_eq`), with `f' = 2r²/((r + 1)u³)`,
  `f'' = −6r²(r − 1)/((r + 1)u⁴)` and `Δ_*(f(s)) = u⁻²` (`gapLB_fS`);
* `H(s) = H₀ + f(s)(H₁ − H₀)` with `‖H₁ − H₀‖ ≤ 1` (`norm_D_le`);
* the band `[−1/(2κ), 1/(2κ)]` holds only the eigenvalue `0` (JRS07's `m = 1`), whose gap is at least `u⁻²`
  (`PathSpectral`); so `A(1) ≤ (2κ + 2κ + 6κ + 28κ)/T = 38κ/T`;
* the projection at `s = 1` is the projection onto `span{|0⟩|x⟩, |1⟩|b⟩}` (`act_bandProjection_eq`), and
  `ψ_T(s) ⊥ |1⟩|b⟩` (p. 12; `orth_of_propagator`), so the transition probability is `1 − |⟨0, x|ψ_T(1)⟩|²`.
-/

namespace QCertBench.LTQLSP

open Matrix Set QCertBench.CIRCUIT QCertBench.StatePrep MeasureTheory
open QCertBench.QLSP (IsQLSPMatrix solState)
open QCertBench.ADIABATIC (realSpectrum IsPropagator bandCount bandGap bandProjection GeneralConditions
  IsC2On count gapAt projAt formP formH integrandP integrandH transition)
open QCertBench.DENSITY (kron ketbra)
open QCertBench.CAUCHY (hermFun)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

local instance (N : ℕ) : CompleteSpace (Op N) := FiniteDimensional.complete ℂ _

variable {n : ℕ}

/-! ### Eigenvalues, spectral subspaces, projections -/

theorem mem_realSpectrum_of_act {N : ℕ} {H : Op N} {x : State N} (hx : x ≠ 0) {μ : ℝ}
    (h : act H x = (μ : ℂ) • x) : μ ∈ realSpectrum H := by
  have h' : H *ᵥ x.ofLp = (μ : ℂ) • x.ofLp := by
    have := congrArg WithLp.ofLp h
    rwa [act_eq, WithLp.ofLp_toLp, WithLp.ofLp_smul] at this
  show (μ : ℂ) ∈ spectrum ℂ H
  rw [spectrum.mem_iff]
  intro hu
  have hinj := Matrix.mulVec_injective_iff_isUnit.2 hu
  apply hx
  apply WithLp.ofLp_injective 2
  apply hinj
  rw [WithLp.ofLp_zero, Matrix.mulVec_zero, Matrix.sub_mulVec, h', Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]

theorem zero_mem_realSpectrum {N : ℕ} {H : Op N} {x : State N} (hx : x ≠ 0) (h : act H x = 0) :
    (0 : ℝ) ∈ realSpectrum H :=
  mem_realSpectrum_of_act hx (by rw [h, Complex.ofReal_zero, zero_smul])

theorem spectralSubspace_eq_ker {N : ℕ} {H : Op N} {lo hi : ℝ} (h0 : (0 : ℝ) ∈ Icc lo hi)
    (hband : ∀ μ ∈ realSpectrum H, μ ∈ Icc lo hi → μ = 0) :
    RIESZ.spectralSubspace H (Icc lo hi) = LinearMap.ker (act H : State N →ₗ[ℂ] State N) := by
  apply le_antisymm
  · refine iSup₂_le fun μ hμ x hx => ?_
    rw [RIESZ.mem_eigenspace_iff_mulVec] at hx
    have hact : act H x = (μ : ℂ) • x := by
      apply WithLp.ofLp_injective 2
      rw [act_eq, WithLp.ofLp_toLp, WithLp.ofLp_smul, hx]
    rw [LinearMap.mem_ker]
    change act H x = 0
    by_cases hx0 : x = 0
    · rw [hx0, map_zero]
    · rw [hact, hband μ (mem_realSpectrum_of_act hx0 hact) hμ, Complex.ofReal_zero, zero_smul]
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    change act H x = 0 at hx
    refine Submodule.mem_iSup_of_mem (0 : ℝ) (Submodule.mem_iSup_of_mem h0 ?_)
    rw [RIESZ.mem_eigenspace_iff_mulVec]
    have := congrArg WithLp.ofLp hx
    rw [act_eq, WithLp.ofLp_toLp, WithLp.ofLp_zero] at this
    rw [this, Complex.ofReal_zero, zero_smul]

/-- The projection onto a band that holds only the eigenvalue `0`, whose eigenspace has the orthonormal
basis `e₁, e₂`: `Px = ⟨e₁, x⟩e₁ + ⟨e₂, x⟩e₂`. -/
theorem act_bandProjection_eq {N : ℕ} {H : Op N} {lo hi : ℝ} (h0 : (0 : ℝ) ∈ Icc lo hi)
    (hband : ∀ μ ∈ realSpectrum H, μ ∈ Icc lo hi → μ = 0) {e₁ e₂ : State N}
    (hker : LinearMap.ker (act H : State N →ₗ[ℂ] State N) = Submodule.span ℂ {e₁, e₂})
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℂ = 0) (x : State N) :
    act (bandProjection H lo hi) x = ⟪e₁, x⟫_ℂ • e₁ + ⟪e₂, x⟫_ℂ • e₂ := by
  have hP : act (bandProjection H lo hi) = (RIESZ.spectralSubspace H (Icc lo hi)).starProjection := by
    unfold bandProjection act
    exact StarAlgEquiv.apply_symm_apply _ _
  have h21 : ⟪e₂, e₁⟫_ℂ = 0 := by rw [inner_eq_zero_symm]; exact h12
  rw [hP, spectralSubspace_eq_ker h0 hband, hker]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro w hw
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hw
    simp only [inner_sub_left, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_self_one h1, inner_self_one h2, h12, h21, ← inner_conj_symm x e₁, ← inner_conj_symm x e₂]
    ring

/-! ### Bands with one eigenvalue -/

theorem bandCount_eq_one {N : ℕ} {H : Op N} {lo hi : ℝ} (h0 : (0 : ℝ) ∈ Icc lo hi)
    (hz : (0 : ℝ) ∈ realSpectrum H) (hband : ∀ μ ∈ realSpectrum H, μ ∈ Icc lo hi → μ = 0) :
    bandCount H lo hi = 1 := by
  have : realSpectrum H ∩ Icc lo hi = {0} := by
    ext μ
    constructor
    · rintro ⟨hμ, hμI⟩
      exact hband μ hμ hμI
    · rintro rfl
      exact ⟨hz, h0⟩
  rw [ADIABATIC.bandCount, this, Set.ncard_singleton]

theorem bandGap_cases {N : ℕ} {H : Op N} {lo hi d : ℝ} (h0 : (0 : ℝ) ∈ Icc lo hi)
    (hband : ∀ μ ∈ realSpectrum H, μ ∈ Icc lo hi → μ = 0)
    (hgap : ∀ μ ∈ realSpectrum H, μ ≠ 0 → d ≤ |μ|) :
    bandGap H lo hi = 0 ∨ d ≤ bandGap H lo hi := by
  unfold bandGap
  set S := {d | ∃ x ∈ realSpectrum H ∩ Icc lo hi, ∃ y ∈ realSpectrum H \ Icc lo hi, d = |x - y|}
  by_cases hne : S.Nonempty
  · right
    refine le_csInf hne ?_
    rintro _ ⟨x, ⟨hx, hxI⟩, y, ⟨hy, hyI⟩, rfl⟩
    rw [hband x hx hxI, zero_sub, abs_neg]
    exact hgap y hy fun hy0 => hyI (hy0 ▸ h0)
  · left
    rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]

theorem div_pow_le_of_gap {X g d : ℝ} (hX : 0 ≤ X) (hd : 0 < d) (hg : g = 0 ∨ d ≤ g) {k : ℕ}
    (hk : k ≠ 0) : X / g ^ k ≤ X / d ^ k := by
  rcases hg with rfl | hg
  · rw [zero_pow hk, div_zero]
    exact div_nonneg hX (pow_nonneg hd.le k)
  · exact div_le_div_of_nonneg_left hX (pow_pos hd k) (pow_le_pow_left₀ hd.le hg k)

/-! ### The schedule at `p = 3/2`, with `κ = r²` -/

/-- `u(s) = 1 + s(r − 1)`. -/
def uS (r s : ℝ) : ℝ :=
  1 + s * (r - 1)

/-- The schedule (12) at `p = 3/2` and `κ = r²`: `r²/(r² − 1)(1 − u⁻²)`. -/
def fS (r s : ℝ) : ℝ :=
  r ^ 2 / (r ^ 2 - 1) * (1 - (uS r s ^ 2)⁻¹)

/-- `f' = 2r²/((r + 1)u³)`. -/
def fS1 (r s : ℝ) : ℝ :=
  2 * r ^ 2 / ((r + 1) * uS r s ^ 3)

/-- `f'' = −6r²(r − 1)/((r + 1)u⁴)`. -/
def fS2 (r s : ℝ) : ℝ :=
  -(6 * r ^ 2 * (r - 1)) / ((r + 1) * uS r s ^ 4)

section Schedule

variable {r s : ℝ}

theorem uS_ge (hr : 1 < r) (hs : 0 ≤ s) : 1 ≤ uS r s := by
  unfold uS
  nlinarith

theorem uS_le (hr : 1 < r) (hs : s ≤ 1) : uS r s ≤ r := by
  unfold uS
  nlinarith

theorem schedule_eq (hr : 1 < r) (hs : 0 ≤ s) : schedule (3 / 2) (r ^ 2) s = fS r s := by
  have hu : 0 < uS r s := lt_of_lt_of_le one_pos (uS_ge hr hs)
  have h1 : (r ^ 2) ^ ((3 : ℝ) / 2 - 1) = r := by
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
  have h2 : (uS r s) ^ ((1 : ℝ) / (1 - 3 / 2)) = (uS r s ^ 2)⁻¹ := by
    rw [show (1 : ℝ) / (1 - 3 / 2) = -2 by norm_num, Real.rpow_neg hu.le, Real.rpow_two]
  rw [schedule, h1, fS, ← h2]
  rfl

theorem hasDerivAt_uS (r s : ℝ) : HasDerivAt (uS r) (r - 1) s := by
  exact (((hasDerivAt_id s).mul_const (r - 1)).const_add 1).congr_deriv (by simp)

theorem hasDerivAt_fS (hr : 1 < r) (hu : uS r s ≠ 0) : HasDerivAt (fS r) (fS1 r s) s := by
  have h := (((hasDerivAt_uS r s).pow 2).inv (pow_ne_zero 2 hu)).const_sub 1 |>.const_mul (r ^ 2 / (r ^ 2 - 1))
  refine h.congr_deriv ?_
  have hr1 : r - 1 ≠ 0 := by linarith
  have hr2 : r + 1 ≠ 0 := by linarith
  have hr3 : r ^ 2 - 1 ≠ 0 := by nlinarith
  simp only [Pi.pow_apply]
  unfold fS1
  field_simp
  ring

theorem hasDerivAt_fS1 (hr : 1 < r) (hu : uS r s ≠ 0) : HasDerivAt (fS1 r) (fS2 r s) s := by
  have hr2 : r + 1 ≠ 0 := by linarith
  have h := (((hasDerivAt_uS r s).pow 3).const_mul (r + 1)).inv (mul_ne_zero hr2 (pow_ne_zero 3 hu))
    |>.const_mul (2 * r ^ 2)
  have he : fS1 r = fun x => 2 * r ^ 2 * ((r + 1) * uS r x ^ 3)⁻¹ := by
    funext x
    rw [fS1, div_eq_mul_inv]
  rw [he]
  refine h.congr_deriv ?_
  unfold fS2
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem fS_zero (_hr : 1 < r) : fS r 0 = 0 := by
  simp [fS, uS]

theorem fS_one (hr : 1 < r) : fS r 1 = 1 := by
  have hr3 : r ^ 2 - 1 ≠ 0 := by nlinarith
  have hr0 : r ≠ 0 := by linarith
  unfold fS uS
  field_simp
  try ring

theorem fS_mem (hr : 1 < r) (hs : s ∈ Icc (0 : ℝ) 1) : fS r s ∈ Icc (0 : ℝ) 1 := by
  have hu1 := uS_ge hr hs.1
  have hur := uS_le hr hs.2
  have hu0 : 0 < uS r s := by linarith
  have hr3 : 0 < r ^ 2 - 1 := by nlinarith
  have hinv1 : (uS r s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hinv2 : (r ^ 2)⁻¹ ≤ (uS r s ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  constructor
  · unfold fS
    exact mul_nonneg (div_nonneg (by positivity) hr3.le) (by linarith)
  · unfold fS
    rw [div_mul_eq_mul_div, div_le_one hr3]
    have : r ^ 2 * (1 - (uS r s ^ 2)⁻¹) ≤ r ^ 2 * (1 - (r ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : r ^ 2 * (1 - (r ^ 2)⁻¹) = r ^ 2 - 1 := by field_simp
    linarith

theorem gapLB_fS (hr : 1 < r) (hs : 0 ≤ s) : gapLB (r ^ 2) (fS r s) = (uS r s ^ 2)⁻¹ := by
  have hu : uS r s ≠ 0 := by linarith [uS_ge hr hs]
  have hr3 : r ^ 2 - 1 ≠ 0 := by nlinarith
  have hr0 : r ≠ 0 := by linarith
  unfold gapLB fS
  field_simp
  try ring

theorem fS1_nonneg (hr : 1 < r) (hs : 0 ≤ s) : 0 ≤ fS1 r s := by
  have hu : 0 < uS r s := by linarith [uS_ge hr hs]
  unfold fS1
  positivity

/-- `f'/Δ_*² ≤ 2κ`. -/
theorem bound1 (hr : 1 < r) (hs : s ∈ Icc (0 : ℝ) 1) : fS1 r s / ((uS r s ^ 2)⁻¹) ^ 2 ≤ 2 * r ^ 2 := by
  have hu1 := uS_ge hr hs.1
  have hur := uS_le hr hs.2
  have hu : uS r s ≠ 0 := by linarith
  have e : fS1 r s / ((uS r s ^ 2)⁻¹) ^ 2 = 2 * r ^ 2 * uS r s / (r + 1) := by
    unfold fS1
    field_simp
  rw [e, div_le_iff₀ (by linarith)]
  nlinarith

/-- `|f''|/Δ_*² ≤ 6κ`. -/
theorem bound2 (hr : 1 < r) (hs : s ∈ Icc (0 : ℝ) 1) : |fS2 r s| / ((uS r s ^ 2)⁻¹) ^ 2 ≤ 6 * r ^ 2 := by
  have hu1 := uS_ge hr hs.1
  have hu : uS r s ≠ 0 := by linarith
  have hneg : fS2 r s ≤ 0 := by
    unfold fS2
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have e : |fS2 r s| / ((uS r s ^ 2)⁻¹) ^ 2 = 6 * r ^ 2 * (r - 1) / (r + 1) := by
    rw [abs_of_nonpos hneg]
    unfold fS2
    field_simp
  rw [e, div_le_iff₀ (by linarith)]
  nlinarith

/-- `7f'²/Δ_*³ ≤ 28κ`. -/
theorem bound3 (hr : 1 < r) (hs : s ∈ Icc (0 : ℝ) 1) :
    7 * fS1 r s ^ 2 / ((uS r s ^ 2)⁻¹) ^ 3 ≤ 28 * r ^ 2 := by
  have hu1 := uS_ge hr hs.1
  have hu : uS r s ≠ 0 := by linarith
  have e : 7 * fS1 r s ^ 2 / ((uS r s ^ 2)⁻¹) ^ 3 = 28 * r ^ 4 / (r + 1) ^ 2 := by
    unfold fS1
    field_simp
    try ring
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

end Schedule

/-! ### `H(s) = H₀ + f(s)(H₁ − H₀)` -/

theorem kron_sub_right {m : ℕ} (A : Op m) (B C : Op n) : kron A (B - C) = kron A B - kron A C := by
  ext i j
  simp [kron, Matrix.kroneckerMap_apply, mul_sub]

theorem H0_eq (b : State n) : H0 b = Hgen 1 (Qb b) := by
  have h := Hf_eq (1 : Op n) b 0
  simp only [Hf, Af] at h
  simpa using h

theorem D_eq (A : Op n) (b : State n) : H1 A b - H0 b = Hgen (A - 1) (Qb b) := by
  rw [H1_eq, H0_eq, Hgen, Hgen, Hgen, sub_mul, mul_sub, kron_sub_right, kron_sub_right]
  abel

theorem Hf_eq_D (A : Op n) (b : State n) (f : ℝ) :
    Hf A b f = H0 b + (f : ℂ) • (H1 A b - H0 b) := by
  rw [Hf, smul_sub]
  push_cast
  rw [sub_smul, one_smul]
  abel

theorem Qb_mul_Qb {b : State n} (hb : ‖b‖ = 1) : Qb b * Qb b = Qb b := by
  apply Matrix.toEuclideanCLM.injective
  apply ContinuousLinearMap.ext
  intro x
  rw [map_mul]
  exact act_Qb_Qb hb x

theorem norm_Qb_le {b : State n} (hb : ‖b‖ = 1) : ‖Qb b‖ ≤ 1 :=
  ADIABATIC.norm_le_one_of_proj (Qb_isHermitian b).eq (Qb_mul_Qb hb)

theorem norm_parts_sq (a c : State n) :
    ‖tensor (ket (0 : Qubits 1)) a + tensor (ket 1) c‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_tensor01 a c)
  rw [norm_tensor, norm_tensor, norm_ket, norm_ket, one_mul, one_mul] at h
  nlinarith [h]

theorem norm_Hgen_le {M : Op n} {b : State n} (hb : ‖b‖ = 1) : ‖Hgen M (Qb b)‖ ≤ ‖M‖ := by
  refine ADIABATIC.norm_le_of_forall_apply (norm_nonneg M) fun ψ => ?_
  have hQ := norm_Qb_le hb
  change ‖act (Hgen M (Qb b)) ψ‖ ≤ ‖M‖ * ‖ψ‖
  rw [decomp ψ, act_Hgen, act_mul, act_mul]
  set u := top ψ
  set v := bot ψ
  have h1 : ‖act M (act (Qb b) v)‖ ≤ ‖M‖ * ‖v‖ :=
    (ADIABATIC.norm_op_apply_le _ _).trans (by
      have := ADIABATIC.norm_op_apply_le (Qb b) v
      calc ‖M‖ * ‖act (Qb b) v‖ ≤ ‖M‖ * (‖Qb b‖ * ‖v‖) := by gcongr; exact this
        _ ≤ ‖M‖ * (1 * ‖v‖) := by gcongr
        _ = ‖M‖ * ‖v‖ := by rw [one_mul])
  have h2 : ‖act (Qb b) (act M u)‖ ≤ ‖M‖ * ‖u‖ :=
    (ADIABATIC.norm_op_apply_le _ _).trans (by
      have := ADIABATIC.norm_op_apply_le M u
      calc ‖Qb b‖ * ‖act M u‖ ≤ 1 * ‖act M u‖ := by gcongr
        _ ≤ ‖M‖ * ‖u‖ := by rw [one_mul]; exact this)
  have hsq : ‖tensor (ket (0 : Qubits 1)) (act M (act (Qb b) v)) + tensor (ket 1) (act (Qb b) (act M u))‖ ^ 2 ≤
      (‖M‖ * ‖tensor (ket (0 : Qubits 1)) u + tensor (ket 1) v‖) ^ 2 := by
    rw [norm_parts_sq, mul_pow, norm_parts_sq]
    nlinarith [norm_nonneg (act M (act (Qb b) v)), norm_nonneg (act (Qb b) (act M u)), norm_nonneg M,
      norm_nonneg u, norm_nonneg v, mul_nonneg (norm_nonneg M) (norm_nonneg v),
      mul_nonneg (norm_nonneg M) (norm_nonneg u)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

theorem norm_A_sub_one_le {κ : ℝ} {A : Op n} (hA : IsPDQLSPMatrix κ A) : ‖A - 1‖ ≤ 1 := by
  have hH := hA.1.2.1
  have e : A - 1 = hermFun hH fun u => u - 1 := by
    rw [CAUCHY.hermFun_sub hH (fun u => u) (fun _ => 1), CAUCHY.hermFun_id, CAUCHY.hermFun_one]
  rw [e]
  refine ADIABATIC.norm_hermFun_le hH _ zero_le_one fun j => ?_
  have hm := hA.2 (eigenvalues_mem_spectrum hH j)
  have hκ : 0 < κ := by linarith [hA.1.1]
  have hval : (hH.eigenvalues j : ℂ) - 1 = ((hH.eigenvalues j - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hm.1, hm.2, inv_nonneg.2 hκ.le]

theorem norm_D_le {κ : ℝ} {A : Op n} {b : State n} (hA : IsPDQLSPMatrix κ A) (hb : ‖b‖ = 1) :
    ‖H1 A b - H0 b‖ ≤ 1 := by
  rw [D_eq]
  exact (norm_Hgen_le hb).trans (norm_A_sub_one_le hA)

/-! ### The propagator: unitarity and orthogonality to `|1⟩|b⟩` -/

theorem ketbra_mul_eq_zero {N : ℕ} {H : Op N} {e : State N} (hH : H.IsHermitian) (he : act H e = 0) :
    ketbra e * H = 0 := by
  apply Matrix.toEuclideanCLM.injective
  apply ContinuousLinearMap.ext
  intro x
  rw [map_mul, map_zero]
  change act (ketbra e) (act H x) = 0
  rw [act_ketbra, ← hH.eq, inner_act_conj, he, inner_zero_left, zero_smul]

theorem mul_ketbra_eq_zero {N : ℕ} {H : Op N} {e : State N} (he : act H e = 0) : H * ketbra e = 0 := by
  apply Matrix.toEuclideanCLM.injective
  apply ContinuousLinearMap.ext
  intro x
  rw [map_mul, map_zero]
  change act H (act (ketbra e) x) = 0
  rw [act_ketbra, map_smul, he, smul_zero]

/-- **p. 12**: `⟨1, b|ψ_T(s)⟩ = 0` for every `s ∈ [0, 1]`, since `H(f(s))|1⟩|b⟩ = 0`. With `K = |e⟩⟨e|`,
`K U(s)` and `K` both solve `X' = G X` (`KG = GK = 0`) with the value `K` at `0`. -/
theorem orth_of_propagator {N : ℕ} {G U : ℝ → Op N} {e ψ₀ : State N} (hG : ContinuousOn G (Icc 0 1))
    (hKG : ∀ s ∈ Icc (0 : ℝ) 1, ketbra e * G s = 0) (hGK : ∀ s ∈ Icc (0 : ℝ) 1, G s * ketbra e = 0)
    (hU0 : U 0 = 1) (hU : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (G s * U s) (Icc 0 1) s)
    (he : ‖e‖ = 1) (hψ : ⟪e, ψ₀⟫_ℂ = 0) : ∀ s ∈ Icc (0 : ℝ) 1, ⟪e, act (U s) ψ₀⟫_ℂ = 0 := by
  set K := ketbra e
  have hX : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => K * U t) (G s * (K * U s)) (Icc 0 1) s := by
    intro s hs
    have h := (hU s hs).const_mul K
    convert h using 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGK s hs, hKG s hs]
  have hY : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun _ => K) (G s * K) (Icc 0 1) s := by
    intro s hs
    rw [hGK s hs]
    exact hasDerivWithinAt_const _ _ _
  have heq := ADIABATIC.eq_of_solves one_pos hG (by simp only [hU0, Matrix.mul_one]) hX hY
  intro s hs
  have hKU : K * U s = K := heq s hs
  have key : ∀ y, ⟪e, act K y⟫_ℂ = ⟪e, y⟫_ℂ := fun y => by
    rw [act_ketbra, inner_smul_right, inner_self_one he, mul_one]
  calc ⟪e, act (U s) ψ₀⟫_ℂ = ⟪e, act K (act (U s) ψ₀)⟫_ℂ := (key _).symm
    _ = ⟪e, act (K * U s) ψ₀⟫_ℂ := by rw [act_mul]; rfl
    _ = ⟪e, ψ₀⟫_ℂ := by rw [hKU, key]
    _ = 0 := hψ


theorem norm_act_unitary {N : ℕ} {V : Op N} (hV : star V * V = 1) (x : State N) : ‖act V x‖ = ‖x‖ := by
  have hU : V ∈ unitaryGroup (Qubits N) ℂ := (mem_unitaryGroup_iff').2 hV
  have h := AA.inner_act_unitary hU x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖act V x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

theorem transition_eq {N : ℕ} (V P : Op N) (ψ : State N) :
    transition V P ψ = (⟪act V ψ, act V ψ - act P (act V ψ)⟫_ℂ).re := by
  have h : act ((1 - P) * V) ψ = act V ψ - act P (act V ψ) := by
    rw [act_mul]
    show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits N) (1 - P) (act V ψ) = _
    rw [map_sub, map_one]
    rfl
  show (⟪act V ψ, act ((1 - P) * V) ψ⟫_ℂ).re = _
  rw [h]

/-! ### The main bound -/

/-- The spectral facts along the path, at `f(s)`, `s ∈ [0, 1]`. -/
theorem spec_at {r : ℝ} (hr : 1 < r) {A : Op n} {b : State n} (hA : IsPDQLSPMatrix (r ^ 2) A) (hb : ‖b‖ = 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (Hf A b (fS r s)).IsHermitian ∧ act (Hf A b (fS r s)) (tensor (ket 1) b) = 0 ∧
      ∀ μ ∈ realSpectrum (Hf A b (fS r s)), μ ≠ 0 → (r ^ 2)⁻¹ ≤ |μ| ∧ (uS r s ^ 2)⁻¹ ≤ |μ| := by
  obtain ⟨hH, hker, -, hgap⟩ := pathSpectral n (r ^ 2) (fS r s) A b hA hb (fS_mem hr hs)
  refine ⟨hH, ?_, fun μ hμ hμ0 => ?_⟩
  · have hmem : tensor (ket 1) b ∈
        LinearMap.ker (act (Hf A b (fS r s)) : State (1 + n) →ₗ[ℂ] State (1 + n)) := by
      rw [hker]
      exact Submodule.subset_span (by simp)
    exact hmem
  · have h := hgap μ hμ hμ0
    rw [gapLB_fS hr hs.1] at h
    refine ⟨le_trans ?_ h, h⟩
    have hu1 := uS_ge hr hs.1
    have hur := uS_le hr hs.2
    exact inv_anti₀ (by positivity) (by nlinarith)

/-- **`AQC`**, with `C = 38`. -/
theorem aqc : AQC := by
  refine ⟨38, by norm_num, ?_⟩
  intro n κ T A b hκ hT hA hb U hU
  obtain ⟨r, hr, rfl⟩ : ∃ r, 1 < r ∧ κ = r ^ 2 :=
    ⟨√κ, by
      have := Real.sqrt_lt_sqrt zero_le_one hκ
      rwa [Real.sqrt_one] at this, (Real.sq_sqrt (by linarith)).symm⟩
  have hr0 : 0 < r := by linarith
  have hk : 0 < r ^ 2 := by positivity
  set Hs : ℝ → Op (1 + n) := fun s => Hf A b (schedule (3 / 2) (r ^ 2) s) with hHs
  set D := H1 A b - H0 b with hD
  have hDn : ‖D‖ ≤ 1 := norm_D_le hA hb
  have hHs_eq : ∀ s ∈ Icc (0 : ℝ) 1, Hs s = Hf A b (fS r s) := fun s hs => by
    simp only [hHs, schedule_eq hr hs.1]
  have hHs_lin : ∀ s ∈ Icc (0 : ℝ) 1, Hs s = H0 b + fS r s • D := fun s hs => by
    rw [hHs_eq s hs, Hf_eq_D, Complex.coe_smul]
  set H' : ℝ → Op (1 + n) := fun s => fS1 r s • D with hH'
  set H'' : ℝ → Op (1 + n) := fun s => fS2 r s • D with hH''
  set bm : ℝ → ℝ := fun _ => -(1 / (2 * r ^ 2)) with hbm
  set bp : ℝ → ℝ := fun _ => 1 / (2 * r ^ 2) with hbp
  set g₀ : ℝ := 1 / (4 * r ^ 2) with hg₀
  have hspec : ∀ s ∈ Icc (0 : ℝ) 1, (Hs s).IsHermitian ∧ act (Hs s) (tensor (ket 1) b) = 0 ∧
      ∀ μ ∈ realSpectrum (Hs s), μ ≠ 0 → (r ^ 2)⁻¹ ≤ |μ| ∧ (uS r s ^ 2)⁻¹ ≤ |μ| := fun s hs => by
    rw [hHs_eq s hs]
    exact spec_at hr hA hb hs
  have he0 : tensor (ket (1 : Qubits 1)) b ≠ 0 := tensor01_ne_zero (b_ne_zero hb) 1
  have hhalf : 0 < 1 / (2 * r ^ 2) := by positivity
  have hband : ∀ s ∈ Icc (0 : ℝ) 1, ∀ μ ∈ realSpectrum (Hs s), μ ∈ Icc (bm s) (bp s) → μ = 0 := by
    intro s hs μ hμ hμI
    by_contra hμ0
    have h := ((hspec s hs).2.2 μ hμ hμ0).1
    have h2 : |μ| ≤ 1 / (2 * r ^ 2) := abs_le.2 ⟨hμI.1, hμI.2⟩
    have h3 : (r ^ 2)⁻¹ ≤ 1 / (2 * r ^ 2) := h.trans h2
    have h4 : 1 / (2 * r ^ 2) < (r ^ 2)⁻¹ := by
      rw [one_div]
      exact inv_strictAnti₀ hk (by linarith)
    linarith
  have h0mem : ∀ s, (0 : ℝ) ∈ Icc (bm s) (bp s) := fun s => by
    simp only [hbm, hbp, Set.mem_Icc]
    exact ⟨by linarith, hhalf.le⟩
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, (0 : ℝ) ∈ realSpectrum (Hs s) := fun s hs =>
    zero_mem_realSpectrum he0 (hspec s hs).2.1
  have hderiv1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Hs (H' s) (Icc 0 1) s := by
    intro s hs
    have hu : uS r s ≠ 0 := by linarith [uS_ge hr hs.1]
    have h := ((hasDerivAt_fS hr hu).smul_const D).const_add (H0 b)
    exact h.hasDerivWithinAt.congr (fun t ht => hHs_lin t ht) (hHs_lin s hs)
  have hderiv2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H' (H'' s) (Icc 0 1) s := by
    intro s hs
    have hu : uS r s ≠ 0 := by linarith [uS_ge hr hs.1]
    exact ((hasDerivAt_fS1 hr hu).smul_const D).hasDerivWithinAt
  have hcont2 : ContinuousOn H'' (Icc 0 1) := by
    have hc : ContinuousOn (fS2 r) (Icc 0 1) := by
      unfold fS2 uS
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun s hs => ?_
      have h1 := uS_ge hr hs.1
      unfold uS at h1
      have h2 : 0 < 1 + s * (r - 1) := by linarith
      positivity
    exact hc.smul continuousOn_const
  have hcond : GeneralConditions 1 g₀ Hs H' H'' bm bp := by
    refine ⟨one_pos, by positivity, fun s hs => (hspec s hs).1, ⟨hderiv1, hderiv2, hcont2⟩,
      continuousOn_const, continuousOn_const, fun s _ => ?_, fun s hs μ hμ => ?_⟩
    · simp only [hbm, hbp]
      linarith
    · have hq : 1 / (4 * r ^ 2) < 1 / (2 * r ^ 2) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      by_cases hμ0 : μ = 0
      · subst hμ0
        simp only [hbm, hbp, hg₀, sub_zero, abs_neg]
        rw [abs_of_pos hhalf]
        exact ⟨hq, hq⟩
      · have h := ((hspec s hs).2.2 μ hμ hμ0).1
        have hi : (r ^ 2)⁻¹ = 2 * (1 / (2 * r ^ 2)) := by field_simp
        simp only [hbm, hbp, hg₀]
        constructor
        · have h5 := abs_sub_abs_le_abs_sub μ (1 / (2 * r ^ 2))
          rw [abs_of_pos hhalf, abs_sub_comm] at h5
          linarith
        · have h5 := abs_sub_abs_le_abs_sub μ (-(1 / (2 * r ^ 2)))
          rw [abs_neg, abs_of_pos hhalf, abs_sub_comm] at h5
          linarith
  obtain ⟨P', P'', -, hint, hmain⟩ :=
    (ADIABATIC.statement (Qubits (1 + n))).1 Hs H' H'' bm bp 1 g₀ hcond
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨htrans, -, hPH⟩ := hmain T hT U hU 1 h1mem
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, count Hs bm bp s = 1 := fun s hs => by
    rw [count, bandCount_eq_one (h0mem s) (hzero s hs) (hband s hs)]
    norm_num
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, gapAt Hs bm bp s = 0 ∨ (uS r s ^ 2)⁻¹ ≤ gapAt Hs bm bp s :=
    fun s hs => bandGap_cases (h0mem s) (hband s hs) fun μ hμ hμ0 => ((hspec s hs).2.2 μ hμ hμ0).2
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (uS r s ^ 2)⁻¹ := fun s hs => by
    have := uS_ge hr hs.1
    positivity
  have hnH' : ∀ s ∈ Icc (0 : ℝ) 1, ‖H' s‖ ≤ fS1 r s := fun s hs => by
    rw [hH', norm_smul, Real.norm_eq_abs, abs_of_nonneg (fS1_nonneg hr hs.1)]
    exact mul_le_of_le_one_right (fS1_nonneg hr hs.1) hDn
  have hnH'' : ∀ s ∈ Icc (0 : ℝ) 1, ‖H'' s‖ ≤ |fS2 r s| := fun s hs => by
    rw [hH'', norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hDn
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, count Hs bm bp s * ‖H' s‖ / gapAt Hs bm bp s ^ 2 ≤ 2 * r ^ 2 := by
    intro s hs
    rw [hm s hs, one_mul]
    calc ‖H' s‖ / gapAt Hs bm bp s ^ 2 ≤ ‖H' s‖ / ((uS r s ^ 2)⁻¹) ^ 2 :=
          div_pow_le_of_gap (norm_nonneg _) (hd s hs) (hg s hs) two_ne_zero
      _ ≤ fS1 r s / ((uS r s ^ 2)⁻¹) ^ 2 := by gcongr; exact hnH' s hs
      _ ≤ 2 * r ^ 2 := bound1 hr hs
  have hih : ∀ s ∈ Icc (0 : ℝ) 1,
      integrandH H' H'' (count Hs bm bp) (gapAt Hs bm bp) s ≤ 34 * r ^ 2 := by
    intro s hs
    rw [integrandH, hm s hs, one_mul, Real.sqrt_one, mul_one, mul_one]
    have e1 : ‖H'' s‖ / gapAt Hs bm bp s ^ 2 ≤ 6 * r ^ 2 :=
      calc ‖H'' s‖ / gapAt Hs bm bp s ^ 2 ≤ ‖H'' s‖ / ((uS r s ^ 2)⁻¹) ^ 2 :=
            div_pow_le_of_gap (norm_nonneg _) (hd s hs) (hg s hs) two_ne_zero
        _ ≤ |fS2 r s| / ((uS r s ^ 2)⁻¹) ^ 2 := by gcongr; exact hnH'' s hs
        _ ≤ 6 * r ^ 2 := bound2 hr hs
    have e2 : 7 * ‖H' s‖ ^ 2 / gapAt Hs bm bp s ^ 3 ≤ 28 * r ^ 2 :=
      calc 7 * ‖H' s‖ ^ 2 / gapAt Hs bm bp s ^ 3 ≤ 7 * ‖H' s‖ ^ 2 / ((uS r s ^ 2)⁻¹) ^ 3 :=
            div_pow_le_of_gap (by positivity) (hd s hs) (hg s hs) three_ne_zero
        _ ≤ 7 * fS1 r s ^ 2 / ((uS r s ^ 2)⁻¹) ^ 3 := by
            gcongr
            exact hnH' s hs
        _ ≤ 28 * r ^ 2 := bound3 hr hs
    linarith
  have hint1 := (hint 1 h1mem).2
  have hI : ∫ u in (0 : ℝ)..1, integrandH H' H'' (count Hs bm bp) (gapAt Hs bm bp) u ≤ 34 * r ^ 2 := by
    have h5 := intervalIntegral.integral_mono_on zero_le_one hint1 intervalIntegrable_const
      (fun u hu => hih u hu)
    simpa using h5
  have hformH : formH H' H'' (count Hs bm bp) (gapAt Hs bm bp) T 1 ≤ 38 * r ^ 2 / T := by
    rw [formH]
    have h0' := hbd 0 ⟨le_rfl, zero_le_one⟩
    have h1' := hbd 1 h1mem
    have hT' : 0 < 1 / T := by positivity
    calc 1 / T * (count Hs bm bp 0 * ‖H' 0‖ / gapAt Hs bm bp 0 ^ 2 +
            count Hs bm bp 1 * ‖H' 1‖ / gapAt Hs bm bp 1 ^ 2) +
          1 / T * ∫ u in (0 : ℝ)..1, integrandH H' H'' (count Hs bm bp) (gapAt Hs bm bp) u
        ≤ 1 / T * (2 * r ^ 2 + 2 * r ^ 2) + 1 / T * (34 * r ^ 2) := by gcongr
      _ = 38 * r ^ 2 / T := by ring
  have hgnn : ∀ s, 0 ≤ gapAt Hs bm bp s := fun s => ADIABATIC.bandGap_nonneg _ _ _
  have hmnn : ∀ s, 0 ≤ count Hs bm bp s := fun s => Nat.cast_nonneg _
  have hformP : 0 ≤ formP H' (projAt Hs bm bp) P' P'' (count Hs bm bp) (gapAt Hs bm bp) T 1 := by
    rw [formP]
    have hip : 0 ≤ ∫ u in (0 : ℝ)..1, integrandP H' (projAt Hs bm bp) P' P'' (count Hs bm bp)
        (gapAt Hs bm bp) u := by
      refine intervalIntegral.integral_nonneg zero_le_one fun u _ => ?_
      rw [integrandP]
      exact add_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) (hgnn u))
        (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (hmnn u)) (by positivity)) (pow_nonneg (hgnn u) 2))
    have h1 : 0 ≤ √(count Hs bm bp 0) * ‖P' 0‖ / gapAt Hs bm bp 0 +
        √(count Hs bm bp 1) * ‖P' 1‖ / gapAt Hs bm bp 1 :=
      add_nonneg (div_nonneg (by positivity) (hgnn 0)) (div_nonneg (by positivity) (hgnn 1))
    have hT' : 0 ≤ 1 / T := by positivity
    exact add_nonneg (mul_nonneg hT' h1) (mul_nonneg hT' hip)
  set G : ℝ → Op (1 + n) := fun s => (-(Complex.I * (T : ℂ))) • Hs s with hG
  have hGc : ContinuousOn G (Icc 0 1) :=
    (ADIABATIC.continuousOn_of_isC2 hcond.isC2).const_smul (-(Complex.I * (T : ℂ)))
  have hUd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt U (G s * U s) (Icc 0 1) s := fun s hs => by
    have h := hU.2 s hs
    simpa only [Pi.zero_apply, add_zero] using h
  have hanti : ∀ s ∈ Icc (0 : ℝ) 1, star (G s) = -G s := fun s hs => by
    simp only [hG, star_smul, Matrix.star_eq_conjTranspose, (hspec s hs).1.eq]
    simp [Complex.conj_ofReal]
  have hunit := ADIABATIC.unitary_of_solves one_pos hGc hanti hU.1 hUd
  have hψ0 : ‖tensor (ket (0 : Qubits 1)) b‖ = 1 := by rw [norm_tensor, norm_ket, hb, one_mul]
  have he1 : ‖tensor (ket (1 : Qubits 1)) b‖ = 1 := by rw [norm_tensor, norm_ket, hb, one_mul]
  have horth := orth_of_propagator hGc
    (fun s hs => by rw [hG, Matrix.mul_smul, ketbra_mul_eq_zero (hspec s hs).1 (hspec s hs).2.1, smul_zero])
    (fun s hs => by rw [hG, Matrix.smul_mul, mul_ketbra_eq_zero (hspec s hs).2.1, smul_zero])
    hU.1 hUd he1 (by rw [inner_eq_zero_symm]; exact inner_tensor01 b b)
  refine ⟨fun s hs => ⟨by rw [norm_act_unitary (hunit s hs).1, hψ0], horth s hs⟩, ?_⟩
  have hψ0mem : tensor (ket (0 : Qubits 1)) b ∈ RIESZ.spectralSubspace (Hs 0) (Icc (bm 0) (bp 0)) := by
    rw [spectralSubspace_eq_ker (h0mem 0) (hband 0 ⟨le_rfl, zero_le_one⟩), LinearMap.mem_ker]
    change act (Hs 0) (tensor (ket 0) b) = 0
    rw [hHs_eq 0 ⟨le_rfl, zero_le_one⟩, fS_zero hr, Hf_eq, act_Hgen_top]
    have hA0 : Af A 0 = 1 := by simp [Af]
    rw [hA0, Matrix.mul_one, act_Qb_self hb, tensor_zero_right]
  have htr := htrans _ hψ0 hψ0mem
  have hH1 : Hs 1 = H1 A b := by
    rw [hHs_eq 1 h1mem, fS_one hr]
    simp [Hf]
  obtain ⟨-, hker1, -, -⟩ := h1Spectral n (r ^ 2) A b hA.1 hb
  have hx1 : ‖tensor (ket (0 : Qubits 1)) (solState A b)‖ = 1 := by
    rw [norm_tensor, norm_ket, one_mul,
      QLSP.targetUnit n A b (QLSP.invertible n (r ^ 2) A hA.1) (b_ne_zero hb)]
  have hband1 := hband 1 h1mem
  rw [hH1] at hband1
  have hP := act_bandProjection_eq (h0mem 1) hband1 hker1 hx1 he1 (inner_tensor01 _ _)
  set φ := act (U 1) (tensor (ket 0) b) with hφ
  have hφ1 : ‖φ‖ = 1 := by rw [hφ, norm_act_unitary (hunit 1 h1mem).1, hψ0]
  set c := ⟪tensor (ket (0 : Qubits 1)) (solState A b), φ⟫_ℂ with hc
  have htrans_eq : transition (U 1) (projAt Hs bm bp 1) (tensor (ket 0) b) = 1 - ‖c‖ ^ 2 := by
    rw [transition_eq]
    have hproj : projAt Hs bm bp 1 = bandProjection (H1 A b) (bm 1) (bp 1) := by
      rw [ADIABATIC.projAt, hH1]
    rw [← hφ, hproj, hP, horth 1 h1mem, zero_smul, add_zero, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hφ1, ← hc, ← inner_conj_symm φ, ← hc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    simp
    norm_cast
  have hfin : 1 - ‖c‖ ^ 2 ≤ (38 * r ^ 2 / T) ^ 2 := by
    rw [← htrans_eq]
    calc _ ≤ formP H' (projAt Hs bm bp) P' P'' (count Hs bm bp) (gapAt Hs bm bp) T 1 ^ 2 := htr
      _ ≤ formH H' H'' (count Hs bm bp) (gapAt Hs bm bp) T 1 ^ 2 := pow_le_pow_left₀ hformP hPH 2
      _ ≤ (38 * r ^ 2 / T) ^ 2 := pow_le_pow_left₀ (hformP.trans hPH) hformH 2
  exact hfin

end

end QCertBench.LTQLSP
