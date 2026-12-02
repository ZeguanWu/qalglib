import QCertBench.PATTERN.Statement
import QCertBench.CIRCUIT.Gates
import QCertBench.DENSITY.Basic
import QCertBench.PAULI.Strings
import QCertBench.PAULI.Stabilizer

/-!
# PATTERN: the measurement `M^α` (proofs of `MeasBasis`, `PauliMeasurements`, `AnglesMod2Pi`,
`Actions`, `DependentMeasurement`)

One-qubit computations on CIRCUIT's `State 1`. The key facts are the actions on the basis vectors,
`X|b_α⟩ = (-1)^b e^{iα} |b_{-α}⟩` (`act_X_ketPM`) and `Z|b_α⟩ = |b_{α+π}⟩` (`act_Z_ketPM`), and that
`|b_α⟩` depends on `α` modulo `2π` (`ketPM_congr_angle`). The projection identities follow from
`|Uφ⟩⟨Uφ| = U |φ⟩⟨φ| U†` (`ketbra_act`) and `|μφ⟩⟨μφ| = |φ⟩⟨φ|` for `|μ| = 1`; the bra identities
from `⟨φ|U ψ⟩ = ⟨U†φ|ψ⟩` (`inner_act`).
-/

namespace QCertBench.PATTERN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## Scalars -/

lemma c2_mul_c2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 :=
  inv_sqrt_two_mul_self

lemma conj_c2 : conj ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [map_inv₀, Complex.conj_ofReal]

lemma conj_exp_mul_I (α : ℝ) :
    conj (Complex.exp (α * Complex.I)) = (Complex.exp (α * Complex.I))⁻¹ := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]

lemma exp_neg_mul_I (α : ℝ) :
    Complex.exp (-(α : ℂ) * Complex.I) = (Complex.exp (α * Complex.I))⁻¹ := by
  rw [neg_mul, Complex.exp_neg]

lemma conj_neg_one_pow (b : ℕ) : conj ((-1 : ℂ) ^ b) = (-1) ^ b := by
  rw [map_pow, map_neg, map_one]

/-- The phase `(-1)^b e^{iα}` of the X-action has modulus one. -/
lemma phase_mul_conj (α : ℝ) (b : Fin 2) :
    ((-1 : ℂ) ^ (b : ℕ) * Complex.exp (α * Complex.I)) *
      conj ((-1 : ℂ) ^ (b : ℕ) * Complex.exp (α * Complex.I)) = 1 := by
  rw [map_mul, conj_neg_one_pow, conj_exp_mul_I]
  have hE := Complex.exp_ne_zero (α * Complex.I)
  have hb : ((-1 : ℂ) ^ (b : ℕ)) * (-1) ^ (b : ℕ) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc (-1 : ℂ) ^ (b : ℕ) * Complex.exp (α * Complex.I) *
        ((-1) ^ (b : ℕ) * (Complex.exp (α * Complex.I))⁻¹)
      = ((-1 : ℂ) ^ (b : ℕ) * (-1) ^ (b : ℕ)) *
          (Complex.exp (α * Complex.I) * (Complex.exp (α * Complex.I))⁻¹) := by ring
    _ = 1 := by rw [hb, mul_inv_cancel₀ hE, one_mul]

/-! ## One-qubit vectors -/

lemma state1_ext {u v : State 1} (h0 : u ![0] = v ![0]) (h1 : u ![1] = v ![1]) : u = v := by
  ext x
  rw [qubits1_eq x]
  generalize x 0 = a
  fin_cases a
  · exact h0
  · exact h1

lemma act_op1_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : State 1) (a : Fin 2) :
    act (op1 A) ψ ![a] = A a 0 * ψ ![0] + A a 1 * ψ ![1] := by
  rw [act_apply, ← qubit1Equiv.sum_comp, Fin.sum_univ_two]
  simp [qubit1Equiv_apply, op1_apply]

lemma inner_state1 (u v : State 1) :
    ⟪u, v⟫_ℂ = conj (u ![0]) * v ![0] + conj (u ![1]) * v ![1] := by
  rw [PiLp.inner_apply, ← qubit1Equiv.sum_comp, Fin.sum_univ_two]
  simp [qubit1Equiv_apply, mul_comm]

lemma ketPM_apply_zero (α : ℝ) (b : Fin 2) : ketPM α b ![0] = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [ketPM, ket_apply]

lemma ketPM_apply_one (α : ℝ) (b : Fin 2) :
    ketPM α b ![1] =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((-1) ^ (b : ℕ) * Complex.exp (α * Complex.I)) := by
  simp [ketPM, ket_apply]

/-- `⟨b_α|ψ⟩ = (ψ₀ + (-1)^b e^{-iα} ψ₁)/√2`. -/
lemma inner_ketPM (α : ℝ) (b : Fin 2) (ψ : State 1) :
    ⟪ketPM α b, ψ⟫_ℂ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ψ ![0] +
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((-1) ^ (b : ℕ) * (Complex.exp (α * Complex.I))⁻¹) * ψ ![1] := by
  rw [inner_state1, ketPM_apply_zero, ketPM_apply_one, map_mul, map_mul, conj_c2, conj_neg_one_pow,
    conj_exp_mul_I]

/-! ## The X- and Z-actions on the basis vectors -/

lemma pauliZMat_conjTranspose' : pauliZMatᴴ = pauliZMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMat, conjTranspose_apply]

/-- `X|b_α⟩ = (-1)^b e^{iα} |b_{-α}⟩`. -/
lemma act_X_ketPM (α : ℝ) (b : Fin 2) :
    act (op1 pauliXMat) (ketPM α b) =
      ((-1 : ℂ) ^ (b : ℕ) * Complex.exp (α * Complex.I)) • ketPM (-α) b := by
  have hE := Complex.exp_ne_zero (α * Complex.I)
  apply state1_ext
  · rw [act_op1_apply, PiLp.smul_apply, ketPM_apply_zero, ketPM_apply_zero, ketPM_apply_one]
    simp [pauliXMat]
    ring
  · rw [act_op1_apply, PiLp.smul_apply, ketPM_apply_zero, ketPM_apply_one, ketPM_apply_one,
      Complex.ofReal_neg, exp_neg_mul_I]
    fin_cases b <;> simp [pauliXMat] <;> field_simp

/-- `Z|b_α⟩ = |b_{α+π}⟩`. -/
lemma act_Z_ketPM (α : ℝ) (b : Fin 2) :
    act (op1 pauliZMat) (ketPM α b) = ketPM (α + Real.pi) b := by
  apply state1_ext
  · rw [act_op1_apply, ketPM_apply_zero, ketPM_apply_zero, ketPM_apply_one]
    simp [pauliZMat]
  · rw [act_op1_apply, ketPM_apply_zero, ketPM_apply_one, ketPM_apply_one]
    simp [pauliZMat, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]

/-- `|b_{α+2πk}⟩ = |b_α⟩`. -/
lemma ketPM_add_two_pi_mul (α : ℝ) (k : ℤ) (b : Fin 2) :
    ketPM (α + 2 * Real.pi * k) b = ketPM α b := by
  have h : Complex.exp (((α + 2 * Real.pi * k : ℝ) : ℂ) * Complex.I) =
      Complex.exp (α * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add,
      show 2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I = k * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [ketPM, h]

/-- The basis depends on the angle only modulo `2π`. -/
lemma ketPM_congr_angle {α β : ℝ} (h : (α : Real.Angle) = β) : ketPM α = ketPM β := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  funext b
  rw [show α = β + 2 * Real.pi * k by linarith, ketPM_add_two_pi_mul]

lemma ketPM_add_pi_eq_sub_pi (α : ℝ) (b : Fin 2) :
    ketPM (α + Real.pi) b = ketPM (α - Real.pi) b := by
  exact congrFun (ketPM_congr_angle (α := α + Real.pi) (β := α - Real.pi)
    (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨1, by push_cast; ring⟩)) b

/-! ## Projections and bras -/

lemma ketbra_act {n : ℕ} (U : Op n) (φ : State n) : ketbra (act U φ) = U * ketbra φ * Uᴴ := by
  rw [ketbra_eq_vecMulVec, ketbra_eq_vecMulVec, act_eq, WithLp.ofLp_toLp, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.star_mulVec]

lemma ketbra_smul_of_unit {n : ℕ} {μ : ℂ} (hμ : μ * conj μ = 1) (φ : State n) :
    ketbra (μ • φ) = ketbra φ := by
  ext x y
  simp only [ketbra_apply, PiLp.smul_apply, smul_eq_mul, star_mul', Complex.star_def]
  linear_combination (φ x * conj (φ y)) * hμ

lemma inner_act {n : ℕ} (U : Op n) (φ ψ : State n) : ⟪φ, act U ψ⟫_ℂ = ⟪act Uᴴ φ, ψ⟫_ℂ := by
  rw [← star_act, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma measPM_apply (α : ℝ) (b : Fin 2) (ψ : State 1) :
    measPM α b ψ = ⟪ketPM α b, ψ⟫_ℂ • ketPM α b := by
  rw [measPM, act_ketbra, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [mul_comm]

/-! ## `MeasBasis` -/

lemma orthonormal_ketPM (α : ℝ) : Orthonormal ℂ (ketPM α) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_ketPM, ketPM_apply_zero, ketPM_apply_one]
  have hc := c2_mul_c2
  have hE : (Complex.exp (α * Complex.I))⁻¹ * Complex.exp (α * Complex.I) = 1 :=
    inv_mul_cancel₀ (Complex.exp_ne_zero _)
  generalize ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = c at hc ⊢
  generalize Complex.exp (α * Complex.I) = E at hE ⊢
  fin_cases i <;> fin_cases j <;> simp
  all_goals first
    | linear_combination 2 * hc + c * c * hE
    | linear_combination (-(c * c)) * hE

lemma sum_inner_ketPM (α : ℝ) (ψ : State 1) :
    ψ = ∑ b : Fin 2, ⟪ketPM α b, ψ⟫_ℂ • ketPM α b := by
  have hc := c2_mul_c2
  have hE : (Complex.exp (α * Complex.I))⁻¹ * Complex.exp (α * Complex.I) = 1 :=
    inv_mul_cancel₀ (Complex.exp_ne_zero _)
  rw [Fin.sum_univ_two]
  apply state1_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_ketPM, ketPM_apply_zero,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    linear_combination (-2 * ψ ![0]) * hc
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_ketPM, ketPM_apply_one,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    linear_combination (-2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ψ ![1]) * hE +
      (-2 * ψ ![1]) * hc

lemma isProjMeas_measPM (α : ℝ) : IsProjMeas (measPM α) := by
  have hon := orthonormal_ketPM α
  refine ⟨fun b => ?_, ?_⟩
  · apply isStarProjection_act
    rw [isStarProjection_iff]
    exact ⟨ketbra_mul_self (hon.1 b), ketbra_isHermitian _⟩
  · ext1 ψ
    simpa [measPM_apply] using (sum_inner_ketPM α ψ).symm

/-- **The claim `MeasBasis`.** -/
theorem measBasis : MeasBasis :=
  fun α => ⟨orthonormal_ketPM α, sum_inner_ketPM α, isProjMeas_measPM α, measPM_apply α⟩

/-! ## `PauliMeasurements` -/

/-- **The claim `PauliMeasurements`.** -/
theorem pauliMeasurements : PauliMeasurements := by
  refine ⟨fun b => ?_, fun b => ?_, ?_⟩
  · rw [act_X_ketPM]
    simp
  · apply state1_ext
    · rw [act_op1_apply, PiLp.smul_apply, ketPM_apply_zero, ketPM_apply_one]
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      fin_cases b <;> simp [pauliYMat] <;> ring_nf <;> simp [Complex.I_sq]
    · rw [act_op1_apply, PiLp.smul_apply, ketPM_apply_zero, ketPM_apply_one]
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      fin_cases b <;> simp [pauliYMat] <;> ring
  · simp [ketPM]

/-! ## `AnglesMod2Pi` -/

/-- **The claim `AnglesMod2Pi`.** -/
theorem anglesMod2Pi : AnglesMod2Pi := by
  intro α β h
  have hk := ketPM_congr_angle h
  refine ⟨hk, by funext b; simp [measPM, hk], fun s t => ?_⟩
  simp only [depAngle, Real.Angle.coe_add]
  congr 1
  fin_cases s <;> simp [h]

/-! ## `Actions` -/

/-- **The claim `Actions`.** -/
theorem actions : Actions := by
  intro α b
  have hμ := phase_mul_conj α b
  refine ⟨?_, ?_, fun ψ => ?_, fun ψ => ?_, ?_⟩
  · calc op1 pauliXMat * ketbra (ketPM α b) * op1 pauliXMat
        = op1 pauliXMat * ketbra (ketPM α b) * (op1 pauliXMat)ᴴ := by
          rw [← op1_conjTranspose, pauliXMat_conjTranspose]
      _ = ketbra (ketPM (-α) b) := by
          rw [← ketbra_act, act_X_ketPM, ketbra_smul_of_unit hμ]
  · calc op1 pauliZMat * ketbra (ketPM α b) * op1 pauliZMat
        = op1 pauliZMat * ketbra (ketPM α b) * (op1 pauliZMat)ᴴ := by
          rw [← op1_conjTranspose, pauliZMat_conjTranspose']
      _ = ketbra (ketPM (α + Real.pi) b) := by
          rw [← ketbra_act, act_Z_ketPM]
  · rw [inner_act, ← op1_conjTranspose, pauliXMat_conjTranspose, act_X_ketPM, inner_smul_left,
      map_mul, conj_neg_one_pow, conj_exp_mul_I, exp_neg_mul_I]
  · rw [inner_act, ← op1_conjTranspose, pauliZMat_conjTranspose', act_Z_ketPM,
      ketPM_add_pi_eq_sub_pi]
  · exact congrFun (ketPM_congr_angle (α := -(α + Real.pi)) (β := -α + Real.pi)
      (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-1, by push_cast; ring⟩)) b

/-! ## `DependentMeasurement` -/

/-- `(X^s Z^t)† |b_α⟩ = ((-1)^b e^{iα})^s |b_{α'}⟩` with `α' = (-1)^s α + tπ`. -/
lemma act_dep_ketPM (α : ℝ) (s t b : Fin 2) :
    act (op1 (pauliXMat ^ (s : ℕ) * pauliZMat ^ (t : ℕ)))ᴴ (ketPM α b) =
      ((-1 : ℂ) ^ (b : ℕ) * Complex.exp (α * Complex.I)) ^ (s : ℕ) •
        ketPM (depAngle α s t) b := by
  rw [← op1_conjTranspose, conjTranspose_mul, op1_mul, act_mul_apply]
  fin_cases s <;> fin_cases t <;>
    simp [depAngle, op1_one, act_one, pauliXMat_conjTranspose, pauliZMat_conjTranspose',
      act_X_ketPM, act_Z_ketPM]

/-- **The claim `DependentMeasurement`.** -/
theorem dependentMeasurement : DependentMeasurement := by
  intro α s t b
  have hμ : ((-1 : ℂ) ^ (b : ℕ) * Complex.exp (α * Complex.I)) ^ (s : ℕ) *
      conj (((-1 : ℂ) ^ (b : ℕ) * Complex.exp (α * Complex.I)) ^ (s : ℕ)) = 1 := by
    rw [map_pow, ← mul_pow, phase_mul_conj, one_pow]
  refine ⟨?_, fun ψ => ?_⟩
  · have h := ketbra_act (op1 (pauliXMat ^ (s : ℕ) * pauliZMat ^ (t : ℕ)))ᴴ (ketPM α b)
    rw [conjTranspose_conjTranspose, act_dep_ketPM, ketbra_smul_of_unit hμ] at h
    exact h.symm
  · rw [inner_act, act_dep_ketPM, inner_smul_left, map_pow, map_mul, conj_neg_one_pow,
      conj_exp_mul_I, exp_neg_mul_I]

end

end QCertBench.PATTERN
