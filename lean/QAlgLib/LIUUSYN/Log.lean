import QAlgLib.LIUUSYN.StatementPart1
import QAlgLib.LIUQDRIFT.ExpBounds
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

/-!
# LIUUSYN, part 1: the principal logarithm and the residual data

`residualData : ResidualData` (§VI, p. 10; App. D, p. 19; App. E1, p. 21; App. E2, p. 22).

* `pLog R = arg(R)` by the continuous functional calculus is a principal Hermitian logarithm of a
  unitary `R`: Hermitian (`pLog_isHermitian`), its spectrum in `(−π, π]` (`principalRange_pLog`),
  and `e^{i pLog R} = R` (`exp_pLog`). The spectrum of a matrix is finite, so `arg` is continuous
  on it.
* For every Hermitian `H` with spectrum in `(−π, π]`: Jordan's inequality gives
  `|θ| ≤ (π/2)|e^{iθ} − 1|` on `(−π, π]` (`abs_le_pi_div_two_mul_norm`), hence
  `‖H‖ ≤ (π/2)‖e^{iH} − I‖` and `‖H‖ ≤ π` (`norm_le_of_principal`), since `e^{iθ} − 1` lies in the
  spectrum of `e^{iH} − I` for every eigenvalue `θ`.
* `φ = tr H/N`: the trace is the sum of the eigenvalues, so `|φ| ≤ ‖H‖` (`abs_scalarPhase_le`);
  `H₀ = H − φI` is Hermitian and traceless, `e^{iH} = e^{iφ}e^{iH₀}` (`I` commutes with `H₀`) and
  `‖H₀‖ ≤ ‖H‖ + |φ| ≤ 2‖H‖`.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-! ## Jordan's inequality on `(−π, π]` -/

/-- `|θ| ≤ (π/2)|e^{iθ} − 1|` for `θ ∈ (−π, π]`, from `|e^{iθ} − 1| = 2|sin(θ/2)|` and Jordan's
inequality `sin x ≥ (2/π)x` on `[0, π/2]`. -/
lemma abs_le_pi_div_two_mul_norm (θ : ℝ) (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    |θ| ≤ Real.pi / 2 * ‖Complex.exp (Complex.I * θ) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  have hpi := Real.pi_pos
  have key : 2 / Real.pi * |θ / 2| ≤ |Real.sin (θ / 2)| := by
    rcases le_total 0 θ with h | h
    · have hx0 : 0 ≤ θ / 2 := by linarith
      have hx1 : θ / 2 ≤ Real.pi / 2 := by linarith
      rw [abs_of_nonneg hx0]
      exact (Real.mul_le_sin hx0 hx1).trans (le_abs_self _)
    · have hx0 : 0 ≤ -(θ / 2) := by linarith
      have hx1 : -(θ / 2) ≤ Real.pi / 2 := by linarith
      rw [abs_of_nonpos (by linarith : θ / 2 ≤ 0)]
      have h3 := Real.mul_le_sin hx0 hx1
      rw [Real.sin_neg] at h3
      exact h3.trans (neg_le_abs _)
  have habs : |θ| = 2 * |θ / 2| := by
    rw [abs_div, abs_two]
    ring
  have h4 : 2 * |θ / 2| = Real.pi * (2 / Real.pi * |θ / 2|) := by
    field_simp
  rw [habs, h4]
  calc Real.pi * (2 / Real.pi * |θ / 2|) ≤ Real.pi * |Real.sin (θ / 2)| :=
        mul_le_mul_of_nonneg_left key hpi.le
    _ = Real.pi / 2 * (2 * |Real.sin (θ / 2)|) := by ring

/-! ## The principal logarithm exists -/

/-- `e^{isK}` at `s = 1` is `e^{iK}`. -/
lemma expI_one (H : Op n) : QDRIFT.expI H 1 = NormedSpace.exp (Complex.I • H) := by
  rw [LIUQDRIFT.expI_eq_exp_I_smul, one_smul]

/-- **The principal Hermitian logarithm** `arg(R)`, by the continuous functional calculus. -/
def pLog (R : Op n) : Op n :=
  cfc (Complex.ofReal ∘ Complex.arg) R

lemma pLog_isHermitian (R : Op n) : (pLog R).IsHermitian :=
  (IsSelfAdjoint.cfc_arg R).isHermitian

/-- Every function is continuous on the spectrum of a matrix, which is finite. -/
lemma continuousOn_spectrum (R : Op n) (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ R) :=
  (Matrix.finite_spectrum R).continuousOn f

lemma exp_pLog {R : Op n} (hR : R ∈ unitaryGroup (Qubits n) ℂ) :
    NormedSpace.exp (Complex.I • pLog R) = R := by
  have hn : IsStarNormal R := isStarNormal_of_mem_unitary hR
  have hsa : IsSelfAdjoint (pLog R) := IsSelfAdjoint.cfc_arg R
  have hn' : IsStarNormal (Complex.I • pLog R) :=
    ⟨by rw [star_smul, hsa.star_eq]; exact ((Commute.refl _).smul_left _).smul_right _⟩
  rw [← CFC.complex_exp_eq_normedSpace_exp (ha := hn')]
  unfold pLog
  rw [← cfc_comp_smul Complex.I Complex.exp (cfc (Complex.ofReal ∘ Complex.arg) R)
      (ha := hsa.isStarNormal)]
  rw [← cfc_comp' (fun z => Complex.exp (Complex.I • z)) (Complex.ofReal ∘ Complex.arg) R
      (hf := continuousOn_spectrum R _) (ha := hn)]
  conv_rhs => rw [← cfc_id' ℂ R]
  refine cfc_congr fun y hy => ?_
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary hR hy
  have h := Complex.norm_mul_exp_arg_mul_I y
  rw [hy₁, Complex.ofReal_one, one_mul] at h
  simp only [Function.comp, smul_eq_mul]
  rw [mul_comm]
  exact h

lemma principalRange_pLog {R : Op n} (hR : R ∈ unitaryGroup (Qubits n) ℂ) :
    PrincipalRange (pLog R) := by
  have hn : IsStarNormal R := isStarNormal_of_mem_unitary hR
  intro x hx
  have hx' : algebraMap ℝ ℂ x ∈ spectrum ℂ (pLog R) := (spectrum.algebraMap_mem_iff ℂ).2 hx
  unfold pLog at hx'
  rw [cfc_map_spectrum (Complex.ofReal ∘ Complex.arg) R (hf := continuousOn_spectrum R _)
    (ha := hn)] at hx'
  obtain ⟨z, -, hzx⟩ := hx'
  have h : Complex.arg z = x := by
    simp only [Function.comp, Complex.coe_algebraMap] at hzx
    exact_mod_cast hzx
  rw [← h]
  exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩

/-- **A principal Hermitian logarithm exists** for every unitary. -/
lemma exists_principal_log {R : Op n} (hR : R ∈ unitaryGroup (Qubits n) ℂ) :
    ∃ H : Op n, H.IsHermitian ∧ PrincipalRange H ∧ QDRIFT.expI H 1 = R :=
  ⟨pLog R, pLog_isHermitian R, principalRange_pLog hR, by rw [expI_one, exp_pLog hR]⟩

/-! ## The bounds -/

/-- The eigenvalues of a Hermitian `H` with spectrum in `(−π, π]`, seen in `ℂ`. -/
lemma spectrum_principal {H : Op n} (hH : H.IsHermitian) (hP : PrincipalRange H) {y : ℂ}
    (hy : y ∈ spectrum ℂ H) : ∃ θ : ℝ, y = θ ∧ -Real.pi < θ ∧ θ ≤ Real.pi := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  have h1 := hsa.mem_spectrum_eq_re hy
  refine ⟨y.re, h1, ?_⟩
  have h2 : y.re ∈ spectrum ℝ H := by
    rw [← spectrum.algebraMap_mem_iff ℂ, Complex.coe_algebraMap, ← h1]
    exact hy
  exact hP h2

/-- `e^{iH} − I = f(H)` with `f(z) = e^{iz} − 1`, for Hermitian `H`. -/
lemma exp_sub_one_eq_cfc {H : Op n} (hH : H.IsHermitian) :
    NormedSpace.exp (Complex.I • H) - 1 = cfc (fun z => Complex.exp (Complex.I * z) - 1) H := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  have : IsStarNormal H := hsa.isStarNormal
  rw [LIUQDRIFT.exp_I_smul_eq_cfc hH, ← cfc_const_one ℂ H,
    ← cfc_sub (fun z => Complex.exp (Complex.I * z)) (fun _ => (1 : ℂ)) H]

/-- **`‖H‖ ≤ (π/2)‖e^{iH} − I‖` and `‖H‖ ≤ π`** for Hermitian `H` with spectrum in `(−π, π]`
(§VI, p. 10; App. D, p. 19). -/
lemma norm_le_of_principal {H : Op n} (hH : H.IsHermitian) (hP : PrincipalRange H) :
    ‖H‖ ≤ Real.pi / 2 * ‖NormedSpace.exp (Complex.I • H) - 1‖ ∧ ‖H‖ ≤ Real.pi := by
  have hsa : IsSelfAdjoint H := hH.isSelfAdjoint
  have : IsStarNormal H := hsa.isStarNormal
  have hpi := Real.pi_pos
  constructor
  · conv_lhs => rw [← cfc_id' ℂ H]
    refine norm_cfc_le (by positivity) fun y hy => ?_
    obtain ⟨θ, rfl, h1, h2⟩ := spectrum_principal hH hP hy
    have hmem : Complex.exp (Complex.I * θ) - 1 ∈
        spectrum ℂ (NormedSpace.exp (Complex.I • H) - 1) := by
      rw [exp_sub_one_eq_cfc hH, cfc_map_spectrum (fun z => Complex.exp (Complex.I * z) - 1) H]
      exact ⟨θ, hy, rfl⟩
    have hle := spectrum.norm_le_norm_of_mem hmem
    have hj := abs_le_pi_div_two_mul_norm θ h1 h2
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |θ| ≤ Real.pi / 2 * ‖Complex.exp (Complex.I * θ) - 1‖ := hj
      _ ≤ Real.pi / 2 * ‖NormedSpace.exp (Complex.I • H) - 1‖ :=
        mul_le_mul_of_nonneg_left hle (by positivity)
  · conv_lhs => rw [← cfc_id' ℂ H]
    refine norm_cfc_le hpi.le fun y hy => ?_
    obtain ⟨θ, rfl, h1, h2⟩ := spectrum_principal hH hP hy
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, h2⟩

/-! ## The scalar phase and the traceless part -/

lemma card_qubits (n : ℕ) : Fintype.card (Qubits n) = 2 ^ n := by
  simp [Qubits]

/-- The trace of a Hermitian matrix is real. -/
lemma trace_re_eq {H : Op n} (hH : H.IsHermitian) : ((H.trace.re : ℝ) : ℂ) = H.trace := by
  rw [hH.trace_eq_sum_eigenvalues]
  simp

/-- **`|φ| ≤ ‖H‖`** for Hermitian `H`: the trace is the sum of the eigenvalues, each at most `‖H‖`
in absolute value. -/
lemma abs_scalarPhase_le {H : Op n} (hH : H.IsHermitian) : |scalarPhase H| ≤ ‖H‖ := by
  unfold scalarPhase
  have hsum : H.trace.re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues]
    simp
  have heig : ∀ i, |hH.eigenvalues i| ≤ ‖H‖ := by
    intro i
    have h1 := hH.eigenvalues_mem_spectrum_real i
    have h2 : algebraMap ℝ ℂ (hH.eigenvalues i) ∈ spectrum ℂ H :=
      (spectrum.algebraMap_mem_iff ℂ).2 h1
    have h3 := spectrum.norm_le_norm_of_mem h2
    rwa [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs] at h3
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [abs_div, abs_of_pos h2n, div_le_iff₀ h2n, hsum]
  calc |∑ i, hH.eigenvalues i| ≤ ∑ i, |hH.eigenvalues i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Qubits n, ‖H‖ := Finset.sum_le_sum fun i _ => heig i
    _ = ‖H‖ * 2 ^ n := by
      rw [Finset.sum_const, Finset.card_univ, card_qubits, nsmul_eq_mul]
      push_cast
      ring

lemma traceless_isHermitian {H : Op n} (hH : H.IsHermitian) : (traceless H).IsHermitian := by
  unfold traceless
  exact IsSelfAdjoint.isHermitian
    (hH.isSelfAdjoint.sub (IsSelfAdjoint.smul (Complex.conj_ofReal _) (IsSelfAdjoint.one _)))

lemma trace_traceless {H : Op n} (hH : H.IsHermitian) : (traceless H).trace = 0 := by
  unfold traceless scalarPhase
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, card_qubits, smul_eq_mul]
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  rw [div_mul_cancel₀ _ h2n, trace_re_eq hH, sub_self]

/-- `e^{iH} = e^{iφ} e^{iH₀}`: `H = H₀ + φI`, and `φI` commutes with `H₀`. -/
lemma exp_eq_phase_smul (H : Op n) :
    NormedSpace.exp (Complex.I • H) =
      eI (scalarPhase H) • NormedSpace.exp (Complex.I • traceless H) := by
  have hsplit : Complex.I • H = Complex.I • traceless H +
      algebraMap ℂ (Op n) (Complex.I * (scalarPhase H : ℂ)) := by
    unfold traceless
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, mul_smul, sub_add_cancel]
  rw [hsplit, Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _),
    ← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, mul_smul_one]
  unfold eI
  rw [Complex.exp_eq_exp_ℂ, mul_comm]

/-- `‖H₀‖ ≤ 2‖H‖`. -/
lemma norm_traceless_le {H : Op n} (hH : H.IsHermitian) : ‖traceless H‖ ≤ 2 * ‖H‖ := by
  unfold traceless
  have h1 : ‖((scalarPhase H : ℝ) : ℂ) • (1 : Op n)‖ = |scalarPhase H| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, CStarRing.norm_one, mul_one]
  calc ‖H - ((scalarPhase H : ℝ) : ℂ) • (1 : Op n)‖
        ≤ ‖H‖ + ‖((scalarPhase H : ℝ) : ℂ) • (1 : Op n)‖ := norm_sub_le _ _
    _ ≤ ‖H‖ + ‖H‖ := by rw [h1]; linarith [abs_scalarPhase_le hH]
    _ = 2 * ‖H‖ := by ring

/-- **`ResidualData`** (§VI, p. 10; App. D, p. 19; App. E1, p. 21; App. E2, p. 22). -/
theorem residualData : ResidualData := by
  intro n R hR
  refine ⟨exists_principal_log hR, fun H hH hP hexp => ?_⟩
  rw [expI_one] at hexp
  obtain ⟨hb1, hb2⟩ := norm_le_of_principal hH hP
  refine ⟨?_, hb2, traceless_isHermitian hH, trace_traceless hH, ?_, abs_scalarPhase_le hH,
    norm_traceless_le hH⟩
  · rw [← hexp]
    exact hb1
  · rw [expI_one, ← hexp]
    exact exp_eq_phase_smul H

end

end QAlgLib.LIUUSYN
