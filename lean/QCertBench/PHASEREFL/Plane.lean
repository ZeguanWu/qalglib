import QCertBench.PHASEREFL.Lemma5

/-!
# PHASEREFL: YLC's basis and matrices on the plane

`plane_proof : Plane E`. First, for any orthonormal `|t̄⟩`, `|t⟩` and `ψ = c|t̄⟩ + d|t⟩` with real
`c`, `d`: YLC's `S_s(α)` acts by `[[1 − (1 − e^{−iα})c², −(1 − e^{−iα})cd], [·, 1 − (1 − e^{−iα})d²]]`
and `S_t(β)` by `diag(1, e^{iβ})` (YLC Eqs. (6)–(7)). Then, for a unit `ψ` with `0 < a < 1`,
`|t̄⟩ = Ψ₀/√(1 − a)` and `|t⟩ = Ψ₁/√a` are such a pair with `c = √(1 − a)`, `d = √a` (Eq. (4)), so
`c² = 1 − λ`, `d² = λ`, `cd = √(λλ̄)` give YLC's matrix (6).
-/

namespace QCertBench.PHASEREFL

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## Any orthonormal pair -/

lemma ylcSs_apply (s : E) (α : ℝ) (x : E) :
    ylcSs s α x = x - (1 - expI (-α)) • (⟪s, x⟫_ℂ • s) := by
  simp [ylcSs]

lemma ylcSt_apply (t : E) (β : ℝ) (x : E) :
    ylcSt t β x = x - (1 - expI β) • (⟪t, x⟫_ℂ • t) := by
  simp [ylcSt]

/-- YLC Eq. (6) for any orthonormal `|t̄⟩`, `|t⟩` and `ψ = c|t̄⟩ + d|t⟩`. -/
lemma ylcSs_actsAs {tbar t ψ : E} {c d : ℝ} (hψ : ψ = (c : ℂ) • tbar + (d : ℂ) • t)
    (h1 : ⟪tbar, tbar⟫_ℂ = 1) (h2 : ⟪t, t⟫_ℂ = 1) (h3 : ⟪tbar, t⟫_ℂ = 0) (α : ℝ) :
    ActsAs tbar t (ylcSs ψ α)
      !![1 - (1 - expI (-α)) * ((c : ℂ) * c), -((1 - expI (-α)) * ((c : ℂ) * d));
        -((1 - expI (-α)) * ((c : ℂ) * d)), 1 - (1 - expI (-α)) * ((d : ℂ) * d)] := by
  have h4 : ⟪t, tbar⟫_ℂ = 0 := by rw [← inner_conj_symm, h3, map_zero]
  subst hψ
  apply actsAs_of
  · rw [ylcSs_apply, inner_add_left, inner_smul_left, inner_smul_left, h1, h4,
      Complex.conj_ofReal]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    module
  · rw [ylcSs_apply, inner_add_left, inner_smul_left, inner_smul_left, h3, h2,
      Complex.conj_ofReal, Complex.conj_ofReal]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    module

/-- YLC Eq. (7) for any orthonormal `|t̄⟩`, `|t⟩`. -/
lemma ylcSt_actsAs {tbar t : E} (h2 : ⟪t, t⟫_ℂ = 1) (h3 : ⟪tbar, t⟫_ℂ = 0) (β : ℝ) :
    ActsAs tbar t (ylcSt t β) (matSt β) := by
  have h4 : ⟪t, tbar⟫_ℂ = 0 := by rw [← inner_conj_symm, h3, map_zero]
  apply actsAs_of
  · rw [ylcSt_apply, h4]
    simp [matSt]
  · rw [ylcSt_apply, h2]
    simp only [matSt, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    module

/-- `S_K(φ)` acts by `diag(1, e^{iφ})` when `|t̄⟩ ∈ Kᗮ` and `|t⟩ ∈ K`. -/
lemma phaseSub_actsAs {K : Submodule ℂ E} [K.HasOrthogonalProjection] {tbar t : E}
    (htb : tbar ∈ Kᗮ) (ht : t ∈ K) (φ : ℝ) : ActsAs tbar t (phaseSub K φ) (matSt φ) := by
  apply actsAs_of
  · rw [phaseSub_of_mem_orthogonal φ htb]
    simp [matSt]
  · rw [phaseSub_of_mem φ ht]
    simp [matSt]

/-! ## YLC's basis -/

variable (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ψ : E}

lemma sqrt_succProb_pos (h0 : 0 < ROT2.succProb K ψ) : 0 < Real.sqrt (ROT2.succProb K ψ) :=
  Real.sqrt_pos.mpr h0

lemma sqrt_one_sub_pos (h1 : ROT2.succProb K ψ < 1) :
    0 < Real.sqrt (1 - ROT2.succProb K ψ) :=
  Real.sqrt_pos.mpr (sub_pos.mpr h1)

lemma good_eq_smul (h0 : 0 < ROT2.succProb K ψ) :
    ROT2.good K ψ = (Real.sqrt (ROT2.succProb K ψ) : ℂ) • tVec K ψ := by
  have hd : (Real.sqrt (ROT2.succProb K ψ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_succProb_pos K h0).ne'
  rw [tVec, smul_smul, mul_inv_cancel₀ hd, one_smul]

lemma bad_eq_smul (h1 : ROT2.succProb K ψ < 1) :
    ROT2.bad K ψ = (Real.sqrt (1 - ROT2.succProb K ψ) : ℂ) • tbarVec K ψ := by
  have hc : (Real.sqrt (1 - ROT2.succProb K ψ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_one_sub_pos K h1).ne'
  rw [tbarVec, smul_smul, mul_inv_cancel₀ hc, one_smul]

lemma norm_tVec (h0 : 0 < ROT2.succProb K ψ) : ‖tVec K ψ‖ = 1 := by
  rw [tVec, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sqrt_succProb_pos K h0), norm_good, inv_mul_cancel₀ (sqrt_succProb_pos K h0).ne']

lemma norm_tbarVec (hψ : ‖ψ‖ = 1) (h1 : ROT2.succProb K ψ < 1) : ‖tbarVec K ψ‖ = 1 := by
  rw [tbarVec, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sqrt_one_sub_pos K h1), norm_bad K hψ,
    inv_mul_cancel₀ (sqrt_one_sub_pos K h1).ne']

lemma inner_tbarVec_tVec : ⟪tbarVec K ψ, tVec K ψ⟫_ℂ = 0 := by
  rw [tbarVec, tVec, inner_smul_left, inner_smul_right, ROT2.inner_bad_good, mul_zero, mul_zero]

lemma inner_self_of_norm {x : E} (h : ‖x‖ = 1) : ⟪x, x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, h]
  norm_num

lemma tVec_mem : tVec K ψ ∈ K :=
  K.smul_mem _ (ROT2.good_mem K ψ)

lemma tbarVec_mem : tbarVec K ψ ∈ Kᗮ :=
  Kᗮ.smul_mem _ (ROT2.bad_mem K ψ)

/-- YLC Eq. (4): `|s⟩ = √(1 − λ)|t̄⟩ + √λ|t⟩`. -/
lemma psi_eq (h0 : 0 < ROT2.succProb K ψ) (h1 : ROT2.succProb K ψ < 1) :
    ψ = (Real.sqrt (1 - ROT2.succProb K ψ) : ℂ) • tbarVec K ψ +
      (Real.sqrt (ROT2.succProb K ψ) : ℂ) • tVec K ψ := by
  rw [← good_eq_smul K h0, ← bad_eq_smul K h1, add_comm, ROT2.good_add_bad]

end Abstract

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **`Plane`**: YLC Eqs. (4), (6), (7) and BHMT's factors on the plane. -/
theorem plane_proof : Plane E := by
  intro K _ ψ hψ h0 h1
  set a := ROT2.succProb K ψ with ha
  set c := Real.sqrt (1 - a) with hc
  set d := Real.sqrt a with hd
  have hpsi : ψ = (c : ℂ) • tbarVec K ψ + (d : ℂ) • tVec K ψ := psi_eq K h0 h1
  have i1 : ⟪tbarVec K ψ, tbarVec K ψ⟫_ℂ = 1 := inner_self_of_norm (norm_tbarVec K hψ h1)
  have i2 : ⟪tVec K ψ, tVec K ψ⟫_ℂ = 1 := inner_self_of_norm (norm_tVec K h0)
  have i3 : ⟪tbarVec K ψ, tVec K ψ⟫_ℂ = 0 := inner_tbarVec_tVec K
  have i4 : ⟪tVec K ψ, tbarVec K ψ⟫_ℂ = 0 := by rw [← inner_conj_symm, i3, map_zero]
  have htpsi : ⟪tVec K ψ, ψ⟫_ℂ = (d : ℂ) := by
    have e : ⟪tVec K ψ, ψ⟫_ℂ = ⟪tVec K ψ, (c : ℂ) • tbarVec K ψ + (d : ℂ) • tVec K ψ⟫_ℂ :=
      congrArg (fun x => ⟪tVec K ψ, x⟫_ℂ) hpsi
    rw [e, inner_add_right, inner_smul_right, inner_smul_right, i4, i2]
    ring
  -- YLC's matrix (6) is the matrix of `ylcSs_actsAs` with `c = √(1 − λ)`, `d = √λ`.
  have hcc : (c : ℂ) * c = ((1 - a : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hc, Real.mul_self_sqrt (by linarith)]
  have hdd : (d : ℂ) * d = (a : ℂ) := by
    rw [← Complex.ofReal_mul, hd, Real.mul_self_sqrt h0.le]
  have hcd : (c : ℂ) * d = (Real.sqrt (a * (1 - a)) : ℂ) := by
    rw [← Complex.ofReal_mul, hc, hd, Real.sqrt_mul h0.le, mul_comm]
  have hS : ∀ α : ℝ, ActsAs (tbarVec K ψ) (tVec K ψ) (ylcSs ψ α) (matSs a α) := by
    intro α
    have h := ylcSs_actsAs hpsi i1 i2 i3 α
    rwa [hcc, hdd, hcd] at h
  have hT : ∀ β : ℝ, ActsAs (tbarVec K ψ) (tVec K ψ) (ylcSt (tVec K ψ) β) (matSt β) :=
    fun β => ylcSt_actsAs i2 i3 β
  have hP : ∀ φ : ℝ, ActsAs (tbarVec K ψ) (tVec K ψ) (phaseSub K φ) (matSt φ) :=
    fun φ => phaseSub_actsAs (tbarVec_mem K) (tVec_mem K) φ
  have hR : ∀ φ₀ : ℝ, ActsAs (tbarVec K ψ) (tVec K ψ) (phaseState ψ φ₀) (matSs a (-φ₀)) := by
    intro φ₀
    have h := hS (-φ₀)
    rwa [ylcSs_eq, neg_neg] at h
  refine ⟨⟨norm_tbarVec K hψ h1, norm_tVec K h0, i3, tVec_mem K, tbarVec_mem K, ?_, htpsi, ?_⟩,
    hS, hT, fun α β => ((hS α).mul (hT β)).neg, fun φ₀ φ => ⟨hR φ₀, hP φ, ((hR φ₀).mul (hP φ)).neg⟩⟩
  · rw [onPlane]
    simpa using hpsi
  · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_one_sub_pos K h1).ne'
    have e : ψ - (d : ℂ) • tVec K ψ = (c : ℂ) • tbarVec K ψ := by
      rw [sub_eq_iff_eq_add]
      exact hpsi
    rw [htpsi, e, smul_smul, inv_mul_cancel₀ hc0, one_smul]

end

end QCertBench.PHASEREFL
