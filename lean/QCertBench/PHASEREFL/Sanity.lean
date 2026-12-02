import QCertBench.PHASEREFL.Main
import QCertBench.AA.Sanity
import QCertBench.ROT2.Sanity

/-!
# PHASEREFL: sanity checks of the statement

* The hypotheses can hold together, over the whole range the sources cover:
  * `Lemma5Qubits`: for every `a ∈ (0, 1)`, with item `AA`'s example `𝒜 = R_y(2θ)` on one qubit
    and `χ` true on `|1⟩`;
  * `Lemma5`, `Invariant`, `Plane`: for every `a ∈ (0, 1)`, with item `ROT2`'s unit states of `ℂ²`
    and `K = span{e₀}`;
  * `Eq8`: for every `λ ∈ (0, 1)`, the Bloch angle `φ = 2 arcsin √λ`.
* `Generalizes`, `Factors`, `Eq9` and `SU2` have no hypotheses beyond the unitarity of `𝒜`.
* `ϕ = φ = π` gives back item `AA`'s round of `Q`, and Lemma 5's coefficients become item `ROT2`'s
  Lemma 1.
* One explicit example on a qubit: `Q|0⟩` at `ϕ = φ = π/2` for `(|0⟩ + |1⟩)/√2`, computed from the
  definitions, agrees with Lemma 5.
* The degenerate cases `a = 0` and `a = 1`: the plane is a line, `ψ` is an eigenvector of `Q`.
* `S_χ(φ)`, `S₀(ϕ)` and `Q` are unitary (outside the statement, reading 11).
* The source issues: YLC's printed Eq. (4) is false (PHASEREFL-1), and the matrix of Eq. (7) is not
  in `SU(2)` (PHASEREFL-2).
-/

namespace QCertBench.PHASEREFL.Sanity

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## The hypotheses can hold together -/

/-- `Lemma5Qubits` is not vacuous: every `a ∈ (0, 1)` is the `a` of a unitary `𝒜` on one qubit. -/
theorem lemma5Qubits_hyps (a : ℝ) (h0 : 0 < a) (h1 : a < 1) :
    ∃ θ : ℝ, AA.Sanity.exU θ ∈ unitaryGroup (Qubits 1) ℂ ∧
      0 < ROT2.succProb (AA.goodSub AA.Sanity.exχ) (act (AA.Sanity.exU θ) (ket 0)) ∧
      ROT2.succProb (AA.goodSub AA.Sanity.exχ) (act (AA.Sanity.exU θ) (ket 0)) < 1 ∧
      ROT2.succProb (AA.goodSub AA.Sanity.exχ) (act (AA.Sanity.exU θ) (ket 0)) = a := by
  obtain ⟨θ, hU, -, -, -, -, -, hp⟩ := AA.Sanity.measureAfter_hyps a h0 h1
  rw [AA.goodProb_eq_succProb] at hp
  exact ⟨θ, hU, hp ▸ h0, hp ▸ h1, hp⟩

/-- `Lemma5`, `Invariant` and `Plane` are not vacuous: every `a ∈ (0, 1)` is the `a` of a unit
state of `ℂ²` with `K = span{e₀}`. -/
theorem plane_hyps (a : ℝ) (h0 : 0 < a) (h1 : a < 1) :
    ∃ ψ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 ∧ 0 < ROT2.succProb (ROT2.K2 ℂ) ψ ∧
      ROT2.succProb (ROT2.K2 ℂ) ψ < 1 ∧ ROT2.succProb (ROT2.K2 ℂ) ψ = a := by
  obtain ⟨ψ, -, hn, ha, h0', h1', -⟩ := ROT2.eq8_hyps ℂ a h0 h1
  exact ⟨ψ, hn, h0', h1', ha⟩

/-- `Eq8` is not vacuous: for every `λ ∈ (0, 1)`, `φ = 2 arcsin √λ` is in `[0, π]` and has
`sin(φ/2) = √λ`. -/
theorem eq8_hyps (lam : ℝ) (h1 : lam < 1) :
    0 ≤ 2 * Real.arcsin (Real.sqrt lam) ∧ 2 * Real.arcsin (Real.sqrt lam) ≤ Real.pi ∧
      Real.sin (2 * Real.arcsin (Real.sqrt lam) / 2) = Real.sqrt lam := by
  have hs1 : Real.sqrt lam ≤ 1 := Real.sqrt_le_one.mpr h1.le
  refine ⟨by linarith [Real.arcsin_nonneg.mpr (Real.sqrt_nonneg lam)],
    by linarith [Real.arcsin_le_pi_div_two (Real.sqrt lam)], ?_⟩
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg lam]) hs1]

/-! ## `ϕ = φ = π` gives back amplitude amplification -/

/-- At `ϕ = φ = π`, `Q(𝒜, χ, ϕ, φ)` is item `AA`'s round of `Q` (one conjunct of `Generalizes`). -/
theorem genQ_pi_pi {n : ℕ} (U : Op n) (χ : Qubits n → Fin 2) :
    genQ U χ Real.pi Real.pi = (AA.iterProg n).eval (AA.boxes U χ) :=
  genQ_pi U χ

/-- At `ϕ = φ = π`, Lemma 5's coefficients are item `ROT2`'s Lemma 1: `1 − 2a`, `−2a`, `2(1 − a)`
and `1 − 2a`. -/
theorem lemma5_coeffs_pi (a : ℂ) :
    expI Real.pi * ((1 - expI Real.pi) * a - 1) = 1 - 2 * a ∧
      expI Real.pi * (1 - expI Real.pi) * a = -(2 * a) ∧
      (1 - expI Real.pi) * (1 - a) = 2 * (1 - a) ∧
      -((1 - expI Real.pi) * a + expI Real.pi) = 1 - 2 * a := by
  rw [expI_pi]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-! ## An explicit example of the action on the plane -/

lemma expI_pi_div_two : expI (Real.pi / 2) = Complex.I := by
  rw [expI, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- The state `(|0⟩ + |1⟩)/√2` of one qubit (`ℂ²`); with `K = span{|0⟩}` its `a` is `1/2`. -/
def psiH : EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt 2 : ℂ))⁻¹ • (ROT2.e0 ℂ + ROT2.e1 ℂ)

/-- The action of `Q` at `ϕ = φ = π/2` on `|0⟩`, computed from the definitions alone:
`Q|0⟩ = ((1 − i)/2)|0⟩ + ((1 + i)/2)|1⟩`. With `Ψ₁ = |0⟩/√2`, `Ψ₀ = |1⟩/√2` and `a = 1/2`,
BHMT Lemma 5 predicts `QΨ₁ = i((1 − i)/2 − 1)Ψ₁ + i(1 − i)/2·Ψ₀ = ((1 − i)/2)Ψ₁ + ((1 + i)/2)Ψ₀`,
the same vector. -/
theorem example_action :
    phaseIter (ROT2.K2 ℂ) psiH (Real.pi / 2) (Real.pi / 2) (ROT2.e0 ℂ) =
      ((1 - Complex.I) / 2) • ROT2.e0 ℂ + ((1 + Complex.I) / 2) • ROT2.e1 ℂ := by
  set r : ℂ := ((Real.sqrt 2 : ℂ))⁻¹ with hr
  have hrr : r * r = 1 / 2 := by
    rw [hr, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hconj : (starRingEnd ℂ) r = r := by
    rw [hr, map_inv₀, Complex.conj_ofReal]
  have h00 : ⟪ROT2.e0 ℂ, ROT2.e0 ℂ⟫_ℂ = 1 := inner_self_of_norm (ROT2.norm_e0 ℂ)
  have h10 : ⟪ROT2.e1 ℂ, ROT2.e0 ℂ⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' (ROT2.K2 ℂ) _).mp (ROT2.e1_mem ℂ) _ (ROT2.e0_mem ℂ)
  have hin : ⟪psiH, Complex.I • ROT2.e0 ℂ⟫_ℂ = r * Complex.I := by
    rw [psiH, inner_smul_left, inner_smul_right, inner_add_left, h00, h10, ← hr, hconj]
    ring
  rw [phaseIter_apply, phaseSub_of_mem _ (ROT2.e0_mem ℂ), expI_pi_div_two, phaseState_apply,
    expI_pi_div_two, hin, psiH, ← hr]
  match_scalars <;> linear_combination (1 + Complex.I) * hrr - r * r * hII

/-! ## The degenerate cases `a = 0` and `a = 1` -/

/-- Lemma 5's identities need no condition on `a` (`lemma5_all`); the statement keeps BHMT's
`0 < a < 1` (reading 3). At `a = 1` the plane is the line through `ψ`, and `Q ψ = −e^{i(ϕ + φ)} ψ`. -/
theorem degenerate_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ψ : E} (hψ : ‖ψ‖ = 1) (hK : ψ ∈ K)
    (φ₀ φ : ℝ) :
    ROT2.succProb K ψ = 1 ∧ ROT2.bad K ψ = 0 ∧
      phaseIter K ψ φ₀ φ ψ = -(expI φ₀ * expI φ) • ψ := by
  have hg : ROT2.good K ψ = ψ := Submodule.starProjection_eq_self_iff.mpr hK
  refine ⟨by rw [ROT2.succProb, hg, hψ, one_pow], ?_, ?_⟩
  · have h := ROT2.good_add_bad K ψ
    rw [hg] at h
    exact (add_eq_left.mp h)
  · rw [phaseIter_apply, phaseSub_of_mem φ hK, phaseState_apply, inner_smul_right,
      inner_self_of_norm hψ]
    module

/-- At `a = 0` the plane is the line through `ψ`, and `Q ψ = −e^{iϕ} ψ`. -/
theorem degenerate_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ψ : E} (hψ : ‖ψ‖ = 1) (hK : ψ ∈ Kᗮ)
    (φ₀ φ : ℝ) :
    ROT2.succProb K ψ = 0 ∧ ROT2.good K ψ = 0 ∧ phaseIter K ψ φ₀ φ ψ = -expI φ₀ • ψ := by
  have hg : ROT2.good K ψ = 0 := (Submodule.starProjection_apply_eq_zero_iff K).mpr hK
  refine ⟨by rw [ROT2.succProb, hg, norm_zero]; norm_num, hg, ?_⟩
  rw [phaseIter_apply, phaseSub_of_mem_orthogonal φ hK, phaseState_apply, inner_self_of_norm hψ]
  module

/-- Both degenerate cases occur: `|0⟩` (`a = 1`) and `|1⟩` (`a = 0`) of `ℂ²` with `K = span{|0⟩}`. -/
theorem degenerate_occur :
    ROT2.succProb (ROT2.K2 ℂ) (ROT2.e0 ℂ) = 1 ∧ ROT2.succProb (ROT2.K2 ℂ) (ROT2.e1 ℂ) = 0 :=
  ⟨(degenerate_one _ (ROT2.norm_e0 ℂ) (ROT2.e0_mem ℂ) 0 0).1,
    (degenerate_zero _ (ROT2.norm_e1 ℂ) (ROT2.e1_mem ℂ) 0 0).1⟩

/-! ## The operators are unitary (not part of the statement, reading 11) -/

theorem unitary_checks {n : ℕ} (U : Op n) (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (χ : Qubits n → Fin 2) (φ₀ φ : ℝ) :
    phaseChi χ φ ∈ unitaryGroup (Qubits n) ℂ ∧ phaseZero n φ₀ ∈ unitaryGroup (Qubits n) ℂ ∧
      genQ U χ φ₀ φ ∈ unitaryGroup (Qubits n) ℂ :=
  ⟨phaseChi_mem χ φ, phaseZero_mem n φ₀, genQ_mem hU χ φ₀ φ⟩

/-! ## Source issues -/

/-- **PHASEREFL-1** (YLC Eq. (4) as printed is false). In `ℂ²` take `|T⟩ = |0⟩` and
`|s⟩ = (i|0⟩ + |1⟩)/√2`, a unit vector with `⟨T|s⟩ = i/√2 = √λ e^{iξ}` for `λ = 1/2`, `ξ = π/2`.
YLC's `|t⟩ = e^{−iξ}|T⟩` and `|t̄⟩ = (|s⟩ − ⟨t|s⟩|t⟩)/√(1 − λ)` do not give
`|s⟩ = √(1 − λ)|t̄⟩ + √λ|t⟩`: that equation forces `⟨t|s⟩ = √λ`, but `⟨t|s⟩ = −1/√2`. -/
def sEx : EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt 2 : ℂ))⁻¹ • (Complex.I • ROT2.e0 ℂ + ROT2.e1 ℂ)

/-- YLC's printed `|t⟩ = e^{−iξ}|T⟩` with `ξ = π/2`, `|T⟩ = |0⟩`. -/
def tPrinted : EuclideanSpace ℂ (Fin 2) :=
  expI (-(Real.pi / 2)) • ROT2.e0 ℂ

theorem sEx_spec :
    ‖sEx‖ = 1 ∧ ⟪ROT2.e0 ℂ, sEx⟫_ℂ = (Real.sqrt (2⁻¹) : ℂ) * expI (Real.pi / 2) := by
  have h00 : ⟪ROT2.e0 ℂ, ROT2.e0 ℂ⟫_ℂ = 1 := inner_self_of_norm (ROT2.norm_e0 ℂ)
  have h01 : ⟪ROT2.e0 ℂ, ROT2.e1 ℂ⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal (ROT2.K2 ℂ) _).mp (ROT2.e1_mem ℂ) _ (ROT2.e0_mem ℂ)
  refine ⟨?_, ?_⟩
  · have hinner : ⟪Complex.I • ROT2.e0 ℂ, ROT2.e1 ℂ⟫_ℂ = 0 := by
      rw [inner_smul_left, h01, mul_zero]
    rw [sEx, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr two_pos)]
    have hsq : ‖Complex.I • ROT2.e0 ℂ + ROT2.e1 ℂ‖ ^ 2 = 2 := by
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner, norm_smul,
        Complex.norm_I, ROT2.norm_e0, ROT2.norm_e1]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne']
  · rw [sEx, inner_smul_right, inner_add_right, inner_smul_right, h00, h01, expI_pi_div_two,
      Real.sqrt_inv]
    push_cast
    ring

theorem eq4_printed_false :
    ¬ sEx = (Real.sqrt (1 - 2⁻¹) : ℂ) • (((Real.sqrt (1 - 2⁻¹) : ℂ))⁻¹ •
        (sEx - ⟪tPrinted, sEx⟫_ℂ • tPrinted)) + (Real.sqrt (2⁻¹) : ℂ) • tPrinted := by
  intro h
  have hc : (Real.sqrt (1 - 2⁻¹) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul] at h
  -- So `(√λ − ⟨t|s⟩)|t⟩ = 0`, and `|t⟩ ≠ 0`.
  have h' : ((Real.sqrt (2⁻¹) : ℂ) - ⟪tPrinted, sEx⟫_ℂ) • tPrinted = 0 := by
    rw [sub_smul]
    have := congrArg (fun x => x - sEx) h
    simp only [sub_self] at this
    rw [this]
    abel
  have ht : tPrinted ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [tPrinted, norm_smul, norm_expI, ROT2.norm_e0, norm_zero] at this
    norm_num at this
  have hz : ⟪tPrinted, sEx⟫_ℂ = -(Real.sqrt (2⁻¹) : ℂ) := by
    have h00 : ⟪ROT2.e0 ℂ, ROT2.e0 ℂ⟫_ℂ = 1 := inner_self_of_norm (ROT2.norm_e0 ℂ)
    have h01 : ⟪ROT2.e0 ℂ, ROT2.e1 ℂ⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (ROT2.K2 ℂ) _).mp (ROT2.e1_mem ℂ) _ (ROT2.e0_mem ℂ)
    rw [tPrinted, sEx, inner_smul_left, conj_expI, neg_neg, expI_pi_div_two, inner_smul_right,
      inner_add_right, inner_smul_right, h00, h01, Real.sqrt_inv]
    push_cast
    linear_combination ((Real.sqrt 2 : ℂ))⁻¹ * Complex.I_mul_I
  rw [hz, sub_neg_eq_add, smul_eq_zero] at h'
  rcases h' with h' | h'
  · have hpos : (0 : ℝ) < Real.sqrt (2⁻¹) + Real.sqrt (2⁻¹) := by
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2⁻¹ by norm_num)
      linarith
    have : ((Real.sqrt (2⁻¹) + Real.sqrt (2⁻¹) : ℝ) : ℂ) = 0 := by push_cast; exact h'
    exact hpos.ne' (Complex.ofReal_eq_zero.mp this)
  · exact ht h'

/-- **PHASEREFL-2** (YLC "SU(2) representations"): the matrix of Eq. (7) at `β = π` has
determinant `−1`, so it is not in `SU(2)`; only `R_0(π) = e^{−iπ/2}·diag(1, −1)` is (Eq. (9)). -/
theorem matSt_pi_not_su2 : matSt Real.pi ∉ specialUnitaryGroup (Fin 2) ℂ := by
  intro h
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp h).2
  rw [matSt, det_fin_two_of, expI_pi] at hd
  norm_num at hd

end

end QCertBench.PHASEREFL.Sanity
