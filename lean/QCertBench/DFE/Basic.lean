import QCertBench.DFE.Statement
import QCertBench.PAULI.Strings
import QCertBench.DENSITY.Basic
import QCertBench.FIDELITY.Pure

/-!
# DFE: basic facts

* The Pauli projectors `(I ± W_k)/2` are orthogonal projections; `tr(σP) ≥ 0` for a positive
  semidefinite `σ` and an orthogonal projection `P`; hence `|tr(σW_k)| ≤ 1` for a state, and
  `⟨x|σ|x⟩ ≤ 1` for a unit vector, and `tr(σ²) ≤ 1` (the local step behind FL11 (14)).
* `χ` is real for Hermitian operators; `√d χ_σ(k) = tr(σW_k)`.
* The sampling law `kLaw` is a probability measure, and integrals against it are finite sums.
* FL11 (1), (2), (3): `Eq1` (from item FIDELITY's pure-state form), `Eq2` (from item PAULI's
  expansion), `Eq3` (item PAULI's `sum_chi_sq`).
-/

namespace QCertBench.DFE

open Matrix MeasureTheory QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

/-! ## Projections and traces -/

theorem outVal_sq (b : Bool) : (outVal b : ℂ) * (outVal b : ℂ) = 1 := by
  cases b <;> simp [outVal]

theorem pauliProj_isHermitian (k : PauliIndex n) (b : Bool) : (pauliProj k b).IsHermitian := by
  rw [IsHermitian, pauliProj, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
    conjTranspose_smul, pauliString_conjTranspose]
  cases b <;> simp [outVal]

theorem pauliProj_mul_self (k : PauliIndex n) (b : Bool) :
    pauliProj k b * pauliProj k b = pauliProj k b := by
  have hW := pauliString_mul_self k
  have hs := outVal_sq b
  have hsW : ((outVal b : ℂ) • pauliString k) * ((outVal b : ℂ) • pauliString k) = 1 := by
    rw [smul_mul_smul_comm, hW, hs, one_smul]
  set a := (outVal b : ℂ) • pauliString k
  simp only [pauliProj]
  calc ((1 / 2 : ℂ) • ((1 : Op n) + a)) * ((1 / 2 : ℂ) • (1 + a))
      = (1 / 4 : ℂ) • ((1 + a) * (1 + a)) := by rw [smul_mul_smul_comm]; norm_num
    _ = (1 / 4 : ℂ) • ((1 + a) + (1 + a)) := by
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hsW]; abel_nf
    _ = (1 / 2 : ℂ) • (1 + a) := by rw [← two_smul ℂ, smul_smul]; norm_num

/-- `tr(σP) ≥ 0` (real part) for positive semidefinite `σ` and an orthogonal projection `P`. -/
theorem trace_mul_proj_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {σ P : Matrix ι ι ℂ}
    (hσ : σ.PosSemidef) (hP : P.IsHermitian) (hPP : P * P = P) : 0 ≤ (σ * P).trace.re := by
  have h1 : (σ * P).trace = (Pᴴ * σ * P).trace := by
    rw [hP.eq, Matrix.trace_mul_cycle, hPP, Matrix.trace_mul_comm]
  have h2 := (hσ.conjTranspose_mul_mul_same P).trace_nonneg
  rw [h1]
  exact (Complex.nonneg_iff.1 h2).1

theorem trace_pauliProj {σ : Op n} (hσ : IsDensity σ) (k : PauliIndex n) (b : Bool) :
    (σ * pauliProj k b).trace.re = (1 + outVal b * (σ * pauliString k).trace.re) / 2 := by
  simp only [pauliProj, mul_smul_comm, mul_add, mul_one, trace_smul, trace_add, hσ.2,
    smul_eq_mul]
  cases b <;> simp [outVal] <;> ring

/-- `|tr(σW_k)| ≤ 1` for a state `σ`. -/
theorem abs_trace_pauli_le {σ : Op n} (hσ : IsDensity σ) (k : PauliIndex n) :
    |(σ * pauliString k).trace.re| ≤ 1 := by
  have h1 := trace_mul_proj_re_nonneg hσ.1 (pauliProj_isHermitian k true) (pauliProj_mul_self k true)
  have h2 := trace_mul_proj_re_nonneg hσ.1 (pauliProj_isHermitian k false)
    (pauliProj_mul_self k false)
  rw [trace_pauliProj hσ] at h1 h2
  simp only [outVal, if_true, Bool.false_eq_true, if_false] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem pauliProj_prob_nonneg {σ : Op n} (hσ : IsDensity σ) (k : PauliIndex n) (b : Bool) :
    0 ≤ (σ * pauliProj k b).trace.re :=
  trace_mul_proj_re_nonneg hσ.1 (pauliProj_isHermitian k b) (pauliProj_mul_self k b)

/-- `tr(|ψ⟩⟨ψ| A) = ⟨ψ|A|ψ⟩`. -/
theorem trace_ketbra_mul {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    (ketbra ψ * A).trace = star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp) := by
  simp only [Matrix.trace, diag_apply, mul_apply, ketbra, of_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- `⟨x|σ|x⟩ ≤ 1` for a state `σ` and a unit vector `x`. -/
theorem quad_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Matrix ι ι ℂ} (hσ : IsDensity σ)
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) : (star x.ofLp ⬝ᵥ (σ *ᵥ x.ofLp)).re ≤ 1 := by
  have hK : (ketbra x * ketbra x) = ketbra x := ketbra_mul_self' hx
  have hP : (1 - ketbra x).IsHermitian := isHermitian_one.sub (ketbra_isHermitian' x)
  have hPP : (1 - ketbra x) * (1 - ketbra x) = 1 - ketbra x := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hK]; abel
  have h := trace_mul_proj_re_nonneg hσ.1 hP hPP
  rw [mul_sub, mul_one, trace_sub, hσ.2, Complex.sub_re, Complex.one_re, Matrix.trace_mul_comm,
    trace_ketbra_mul] at h
  linarith
where
  ketbra_mul_self' {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) : ketbra x * ketbra x = ketbra x := by
    ext a c
    simp only [mul_apply, ketbra, of_apply]
    have h1 : ∑ y, x y * star (x y) = 1 := by
      have := EuclideanSpace.norm_eq x
      rw [hx] at this
      have h2 : ∑ y, ‖x y‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) this
        simp only [one_pow] at this
        rw [this, Real.sq_sqrt (by positivity)]
      have : ∑ y, x y * star (x y) = ((∑ y, ‖x y‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [this, h2]; simp
    calc ∑ y, x a * star (x y) * (x y * star (x c))
        = x a * star (x c) * ∑ y, x y * star (x y) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; ring
      _ = x a * star (x c) := by rw [h1, mul_one]
  ketbra_isHermitian' (x : EuclideanSpace ℂ ι) : (ketbra x).IsHermitian := by
    ext a c
    simp [ketbra, conjTranspose_apply, mul_comm]

/-- `tr(σ²) ≤ 1` for a state `σ`: with `σ = ∑ λ_k |x_k⟩⟨x_k|`, `tr(σ²) = ∑ λ_k ⟨x_k|σ|x_k⟩`. -/
theorem trace_sq_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Matrix ι ι ℂ}
    (hσ : IsDensity σ) : (σ * σ).trace.re ≤ 1 := by
  obtain ⟨hl0, hl1, hdec⟩ := hσ.eq_sum_ketbra
  set lam := hσ.1.isHermitian.eigenvalues
  set x := hσ.1.isHermitian.eigenvectorBasis
  have hx : ∀ k, ‖x k‖ = 1 := fun k => x.orthonormal.1 k
  have h : (σ * σ).trace = ∑ k, (lam k : ℂ) * (star (x k).ofLp ⬝ᵥ (σ *ᵥ (x k).ofLp)) := by
    conv_lhs => rw [hdec]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, trace_smul, trace_ketbra_mul, smul_eq_mul, ← hdec]
  rw [h, Complex.re_sum]
  calc ∑ k, ((lam k : ℂ) * (star (x k).ofLp ⬝ᵥ (σ *ᵥ (x k).ofLp))).re
      = ∑ k, lam k * (star (x k).ofLp ⬝ᵥ (σ *ᵥ (x k).ofLp)).re := by
        refine Finset.sum_congr rfl fun k _ => ?_; rw [Complex.re_ofReal_mul]
    _ ≤ ∑ k, lam k * 1 := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (quad_le_one hσ (hx k)) (hl0 k)
    _ = 1 := by simp [hl1]

/-! ## The characteristic function -/

theorem chi_eq_chiR {ρ : Op n} (hρ : ρ.IsHermitian) (k : PauliIndex n) :
    chi ρ k = (chiR ρ k : ℂ) := by
  apply Complex.ext <;> simp [chiR, chi_im_of_isHermitian hρ k]

theorem sqrt_dim_pos (n : ℕ) : 0 < Real.sqrt (dim n) := Real.sqrt_pos.2 (by positivity)

/-- `√d χ_σ(k) = tr(σW_k)` (real parts). -/
theorem sqrt_mul_chiR (σ : Op n) (k : PauliIndex n) :
    Real.sqrt (dim n) * chiR σ k = (σ * pauliString k).trace.re := by
  have h := sqrt_dim_pos n
  simp only [dim] at h
  simp only [chiR, chi, dim]
  rw [Complex.div_ofReal_re]
  field_simp

theorem abs_chiR_le {σ : Op n} (hσ : IsDensity σ) (k : PauliIndex n) :
    |chiR σ k| ≤ 1 / Real.sqrt (dim n) := by
  have h := abs_trace_pauli_le hσ k
  rw [← sqrt_mul_chiR, abs_mul, abs_of_pos (sqrt_dim_pos n)] at h
  rw [le_div_iff₀ (sqrt_dim_pos n), mul_comm]; exact h

/-- FL11 (14)'s step: `∑_k χ_σ(k)² = tr(σ²) ≤ 1`. -/
theorem sum_chiR_sq_le_one {σ : Op n} (hσ : IsDensity σ) : ∑ k, chiR σ k ^ 2 ≤ 1 := by
  have h := trace_mul_eq_sum_chi σ σ
  have hσH := hσ.1.isHermitian
  have : (σ * σ).trace.re = ∑ k, chiR σ k ^ 2 := by
    rw [h, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [chi_eq_chiR hσH, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  rw [← this]; exact trace_sq_le_one hσ

/-! ## The sampling law -/

theorem samplingProb_nonneg (ρ : Op n) (k : PauliIndex n) : 0 ≤ samplingProb ρ k := sq_nonneg _

theorem sum_samplingProb {ψ : State n} (hψ : ‖ψ‖ = 1) : ∑ k, samplingProb (ketbra ψ) k = 1 :=
  sum_chi_sq hψ

theorem kLaw_univ {ψ : State n} (hψ : ‖ψ‖ = 1) : kLaw (ketbra ψ) Set.univ = 1 := by
  simp only [kLaw, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => samplingProb_nonneg _ k, sum_samplingProb hψ,
    ENNReal.ofReal_one]

instance kLaw_isProb {ψ : State n} [Fact (‖ψ‖ = 1)] : IsProbabilityMeasure (kLaw (ketbra ψ)) :=
  ⟨kLaw_univ Fact.out⟩

theorem kLaw_isProbabilityMeasure {ψ : State n} (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (kLaw (ketbra ψ)) := ⟨kLaw_univ hψ⟩

theorem kLaw_finite (ρ : Op n) : IsFiniteMeasure (kLaw ρ) := by
  constructor
  simp only [kLaw, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.2 fun k _ => ENNReal.ofReal_lt_top

theorem integral_kLaw (ρ : Op n) (f : PauliIndex n → ℝ) :
    ∫ k, f k ∂(kLaw ρ) = ∑ k, samplingProb ρ k * f k := by
  rw [kLaw, integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (samplingProb_nonneg ρ k), smul_eq_mul]
  · intro k _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem kLaw_real_singleton (ρ : Op n) (k : PauliIndex n) :
    (kLaw ρ).real {k} = samplingProb ρ k := by
  have h := integral_kLaw ρ (Set.indicator {k} 1)
  rw [integral_indicator_one (measurableSet_singleton k)] at h
  rw [h, Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem kLaw_zero_set (ρ : Op n) : kLaw ρ {k | chiR ρ k = 0} = 0 := by
  simp only [kLaw, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : chiR ρ k = 0
  · simp [samplingProb, h]
  · rw [Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
    simp [h]

/-! ## FL11 (1)–(3) -/

/-- **FL11 (1).** -/
theorem eq1 : Eq1 := by
  intro n ψ σ hψ hσ
  have hpos := hσ.1.dotProduct_mulVec_nonneg ψ.ofLp
  rw [trace_ketbra_mul]
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hpos
  refine ⟨Complex.ext rfl (by simp [← him]), ?_⟩
  have hF := (FIDELITY.pureStates_claim (Qubits n)).2.2 ψ σ hψ hσ
  rw [hF, Real.sq_sqrt hre]

/-- **FL11 (2).** -/
theorem eq2 : Eq2 := by
  intro n ρ σ hρ hσ
  rw [trace_mul_eq_sum_chi, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chi_eq_chiR hρ, chi_eq_chiR hσ, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **FL11 (3).** -/
theorem eq3 : Eq3 := fun _ _ hψ =>
  ⟨fun k => samplingProb_nonneg _ k, sum_samplingProb hψ, kLaw_isProbabilityMeasure hψ⟩

end

end QCertBench.DFE
