import QCertBench.OPENGRAPH.Statement
import QCertBench.CIRCUIT.Main
import QCertBench.VREG.Main

/-!
# OPENGRAPH: the measurement planes (proofs)

Proofs of the claims `PlaneBases`, `PlaneObservables`, `XYPlane` and `PlaneAngles` about BKMP07's
states `|±_{θ,φ}⟩` (`ketTP`), the plane bases (`ketPlane`) and the measurements (`measPlane`).
Everything is computed entry by entry on CIRCUIT's one-qubit register (`State 1`, labels `![0]`,
`![1]`).
-/

namespace QCertBench.OPENGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.PAULI QCertBench.VREG
  QCertBench.GRAPHSTATE QCertBench.PATTERN
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## One qubit, entry by entry -/

lemma q1_ne : (![1] : Qubits 1) ≠ ![0] := by
  decide

lemma qubits1_cases (x : Qubits 1) : x = ![0] ∨ x = ![1] := by
  rw [qubits1_eq x]
  generalize x 0 = a
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma state1_ext {φ ψ : State 1} (h0 : φ ![0] = ψ ![0]) (h1 : φ ![1] = ψ ![1]) : φ = ψ := by
  ext x
  rcases qubits1_cases x with rfl | rfl
  · exact h0
  · exact h1

lemma op1_ext {A B : Op 1} (h00 : A ![0] ![0] = B ![0] ![0]) (h01 : A ![0] ![1] = B ![0] ![1])
    (h10 : A ![1] ![0] = B ![1] ![0]) (h11 : A ![1] ![1] = B ![1] ![1]) : A = B := by
  ext x y
  rcases qubits1_cases x with rfl | rfl <;> rcases qubits1_cases y with rfl | rfl <;> assumption

@[simp] lemma ket0_at0 : (ket ![0] : State 1) ![0] = 1 := by
  simp [ket_apply]

@[simp] lemma ket0_at1 : (ket ![0] : State 1) ![1] = 0 := by
  simp [ket_apply]

@[simp] lemma ket1_at0 : (ket ![1] : State 1) ![0] = 0 := by
  simp [ket_apply, q1_ne.symm]

@[simp] lemma ket1_at1 : (ket ![1] : State 1) ![1] = 1 := by
  simp [ket_apply]

lemma one_op1_apply (a b : Fin 2) : (1 : Op 1) ![a] ![b] = if a = b then 1 else 0 := by
  rw [Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrFun h 0
    simpa using this
  · rintro rfl
    rfl

lemma inner_state1 (u v : State 1) :
    ⟪u, v⟫_ℂ = conj (u ![0]) * v ![0] + conj (u ![1]) * v ![1] := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [sum_qubits_one, Fin.sum_univ_two]
  ring

lemma act_ketbra (φ ψ : State 1) : act (ketbra φ) ψ = ⟪φ, ψ⟫_ℂ • φ := by
  apply state1_ext <;>
  · rw [act_apply, sum_qubits_one, Fin.sum_univ_two, inner_state1]
    simp only [ketbra, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Complex.star_def]
    ring

lemma act_add1 (A B : Op 1) : act (A + B) = act A + act B :=
  map_add (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits 1)) A B

lemma act_one1 : act (1 : Op 1) = 1 :=
  map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits 1))

/-! ## The entries of `|±_{θ,φ}⟩` -/

section Entries

variable (θ φ : ℝ)

/-- `e^{iφ}`. -/
abbrev eφ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)

lemma conj_eφ : conj (eφ φ) = Complex.exp (-(φ : ℂ) * Complex.I) := by
  rw [eφ, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma eφ_mul_conj : eφ φ * conj (eφ φ) = 1 := by
  rw [conj_eφ, ← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

lemma eφ_eq : eφ φ = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
  rw [eφ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma conj_eφ_eq : conj (eφ φ) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
  rw [conj_eφ, neg_mul, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  have h : ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) *
      ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I) = 1 := by
    have h1 : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
        Complex.ofReal_one]
    linear_combination h1 - (Real.sin φ : ℂ) ^ 2 * Complex.I_sq
  exact inv_eq_of_mul_eq_one_right h

@[simp] lemma ketTP0_at0 : ketTP θ φ 0 ![0] = (Real.cos (θ / 2) : ℂ) := by
  simp [ketTP]

@[simp] lemma ketTP0_at1 : ketTP θ φ 0 ![1] = eφ φ * (Real.sin (θ / 2) : ℂ) := by
  simp [ketTP]

@[simp] lemma ketTP1_at0 : ketTP θ φ 1 ![0] = (Real.sin (θ / 2) : ℂ) := by
  simp [ketTP]

@[simp] lemma ketTP1_at1 : ketTP θ φ 1 ![1] = -(eφ φ * (Real.cos (θ / 2) : ℂ)) := by
  simp [ketTP]

lemma cos_sin_half_sq : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq,
    Complex.ofReal_one]

lemma cos_eq_half (θ : ℝ) :
    (Real.cos θ : ℂ) = 2 * (Real.cos (θ / 2) : ℂ) ^ 2 - 1 := by
  have h : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    ring_nf
  rw [h]
  push_cast
  ring

lemma sin_eq_half (θ : ℝ) :
    (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
  have h : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]
    ring_nf
  rw [h]
  push_cast
  ring

end Entries

/-! ## `PlaneBases` -/

theorem orthonormal_ketTP (θ φ : ℝ) : Orthonormal ℂ (ketTP θ φ) := by
  rw [orthonormal_iff_ite]
  have hcs := cos_sin_half_sq θ
  have he := eφ_mul_conj φ
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [inner_state1, ketTP0_at0, ketTP0_at1, ketTP1_at0, ketTP1_at1, map_mul, map_neg,
      Complex.conj_ofReal, Fin.zero_eta, Fin.mk_one, h01, h10, ite_true, ite_false] <;>
    first
    | linear_combination hcs + (Real.sin (θ / 2) : ℂ) ^ 2 * he
    | linear_combination (-(Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) * he
    | linear_combination ((Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) * he
    | linear_combination hcs + (Real.cos (θ / 2) : ℂ) ^ 2 * he

theorem ketbra_ketTP (θ φ : ℝ) (b : Fin 2) :
    ketbra (ketTP θ φ b) =
      (1 / 2 : ℂ) • (1 + ((-1 : ℂ) ^ (b : ℕ)) •
        (((Real.sin θ * Real.cos φ : ℝ) : ℂ) • op1 pauliXMat +
          ((Real.sin θ * Real.sin φ : ℝ) : ℂ) • op1 pauliYMat +
          ((Real.cos θ : ℝ) : ℂ) • op1 pauliZMat)) := by
  have hcs := cos_sin_half_sq θ
  have he := eφ_mul_conj φ
  have h1 := eφ_eq φ
  have h2 := conj_eφ_eq φ
  have hc := cos_eq_half θ
  have hs := sin_eq_half θ
  fin_cases b <;>
  apply op1_ext <;>
    simp only [ketbra, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, op1_apply,
      one_op1_apply, ketTP0_at0, ketTP0_at1, ketTP1_at0, ketTP1_at1, Complex.star_def, map_mul,
      map_neg, Complex.conj_ofReal, pauliXMat, pauliYMat, pauliZMat, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ofReal_mul, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, ite_true, ite_false, pow_zero, pow_one,
      zero_ne_one, one_ne_zero] <;>
    rw [hc, hs] <;>
    first
    | ring1
    | linear_combination (-1 : ℂ) * hcs
    | linear_combination hcs
    | linear_combination (Real.sin (θ / 2) : ℂ) ^ 2 * he - hcs
    | linear_combination -(Real.sin (θ / 2) : ℂ) ^ 2 * he + hcs
    | linear_combination (Real.sin (θ / 2) : ℂ) ^ 2 * he + hcs
    | linear_combination (Real.cos (θ / 2) : ℂ) ^ 2 * he
    | linear_combination (Real.cos (θ / 2) : ℂ) ^ 2 * he - hcs
    | linear_combination ((Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) * h2
    | linear_combination (-(Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) * h2
    | linear_combination ((Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) * h1
    | linear_combination (-(Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) * h1

/-! ## Projective measurements -/

lemma ketbra_ketTP_sum (θ φ : ℝ) : ketbra (ketTP θ φ 0) + ketbra (ketTP θ φ 1) = 1 := by
  rw [ketbra_ketTP, ketbra_ketTP]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul]
  module

lemma norm_ketTP (θ φ : ℝ) (b : Fin 2) : ‖ketTP θ φ b‖ = 1 :=
  (orthonormal_ketTP θ φ).1 b

lemma isStarProjection_act_ketbra {ψ : State 1} (hψ : ‖ψ‖ = 1) :
    IsStarProjection (act (ketbra ψ)) := by
  have h1 : ketbra ψ * ketbra ψ = ketbra ψ := by
    rw [ketbra_mul_ketbra, hψ]
    simp
  exact isStarProjection_vact (V := Fin 1) h1 (ketbra_conjTranspose ψ)

theorem isProjMeas_ketTP (θ φ : ℝ) : IsProjMeas (fun b => act (ketbra (ketTP θ φ b))) := by
  refine ⟨fun b => isStarProjection_act_ketbra (norm_ketTP θ φ b), ?_⟩
  rw [Fin.sum_univ_two, ← act_add1, ketbra_ketTP_sum, act_one1]

lemma ketPlane_eq (p : Plane) (α : ℝ) : ∃ θ φ : ℝ, ketPlane p α = ketTP θ φ := by
  cases p
  · exact ⟨Real.pi / 2, α, rfl⟩
  · exact ⟨α, 0, rfl⟩
  · exact ⟨α, Real.pi / 2, rfl⟩

theorem planeBases : PlaneBases := by
  refine ⟨orthonormal_ketTP, ketbra_ketTP, fun p α => ?_⟩
  obtain ⟨θ, φ, h⟩ := ketPlane_eq p α
  refine ⟨h ▸ orthonormal_ketTP θ φ, ?_, fun b ψ => act_ketbra _ _⟩
  have : measPlane p α = fun b => act (ketbra (ketTP θ φ b)) := by
    funext b
    simp only [measPlane, h]
  rw [this]
  exact isProjMeas_ketTP θ φ

/-! ## `PlaneObservables` -/

theorem planeObservables : PlaneObservables := by
  intro α b
  refine ⟨?_, ?_, ?_⟩
  · show ketbra (ketTP (Real.pi / 2) α b) = _
    rw [ketbra_ketTP]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, Complex.ofReal_zero, zero_smul,
      add_zero]
  · show ketbra (ketTP α 0 b) = _
    rw [ketbra_ketTP]
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, Complex.ofReal_zero, zero_smul,
      add_zero]
    module
  · show ketbra (ketTP α (Real.pi / 2) b) = _
    rw [ketbra_ketTP]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_one, mul_zero, Complex.ofReal_zero,
      zero_smul, zero_add]
    module

/-! ## `XYPlane` -/

lemma cos_pi_div_two_half : ((Real.cos (Real.pi / 2 / 2) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have h : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h0 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linarith
  rw [h4, Real.cos_pi_div_four, h, Complex.ofReal_inv]

lemma sin_pi_div_two_half : ((Real.sin (Real.pi / 2 / 2) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  rw [h4, Real.sin_pi_div_four, ← Real.cos_pi_div_four, ← h4, cos_pi_div_two_half]

lemma ketPM_at0 (α : ℝ) (b : Fin 2) : ketPM α b ![0] = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [ketPM]

lemma ketPM_at1 (α : ℝ) (b : Fin 2) :
    ketPM α b ![1] = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((-1 : ℂ) ^ (b : ℕ) * eφ α) := by
  simp [ketPM]

theorem ketPlane_XY (α : ℝ) (b : Fin 2) : ketPlane Plane.XY α b = ketPM α b := by
  show ketTP (Real.pi / 2) α b = ketPM α b
  apply state1_ext <;> fin_cases b <;>
    simp only [ketPM_at0, ketPM_at1, ketTP0_at0, ketTP0_at1, ketTP1_at0, ketTP1_at1,
      cos_pi_div_two_half, sin_pi_div_two_half, Fin.zero_eta, Fin.mk_one, Fin.val_zero,
      Fin.val_one, pow_zero, pow_one] <;>
    ring

lemma plus_at (x : Qubits 1) : plus x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ :=
  rfl

theorem xyPlane : XYPlane := by
  have h1 : ketTP (Real.pi / 2) 0 0 = plus := by
    apply state1_ext <;>
      simp only [ketTP0_at0, ketTP0_at1, plus_at, cos_pi_div_two_half, sin_pi_div_two_half, eφ,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  refine ⟨ketPlane_XY, fun α => ?_, h1, ?_⟩
  · funext b
    simp only [measPlane, measPM, ketPlane_XY]
  · rw [← h1]
    exact ketPlane_XY 0 0

/-! ## `PlaneAngles` -/

lemma ketTP_add_int_mul_two_pi (θ φ : ℝ) (k : ℤ) (b : Fin 2) :
    ketTP (θ + 2 * Real.pi * k) φ b = (((-1 : ℝ) ^ k : ℝ) : ℂ) • ketTP θ φ b := by
  have h : (θ + 2 * Real.pi * k) / 2 = θ / 2 + k * Real.pi := by ring
  have hc : ((Real.cos ((θ + 2 * Real.pi * k) / 2) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ k : ℝ) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
    rw [h, Real.cos_add_int_mul_pi, Complex.ofReal_mul]
  have hs : ((Real.sin ((θ + 2 * Real.pi * k) / 2) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ k : ℝ) : ℂ) * (Real.sin (θ / 2) : ℂ) := by
    rw [h, Real.sin_add_int_mul_pi, Complex.ofReal_mul]
  apply state1_ext <;> fin_cases b <;>
    simp only [ketTP0_at0, ketTP0_at1, ketTP1_at0, ketTP1_at1, hc, hs, PiLp.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one] <;>
    ring

lemma ketTP_xy_add_int (φ : ℝ) (k : ℤ) (b : Fin 2) :
    ketTP (Real.pi / 2) (φ + 2 * Real.pi * k) b = ketTP (Real.pi / 2) φ b := by
  have he : eφ (φ + 2 * Real.pi * k) = eφ φ := by
    rw [eφ, eφ, show ((φ + 2 * Real.pi * k : ℝ) : ℂ) * Complex.I =
        (φ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  apply state1_ext <;> fin_cases b <;>
    simp only [ketTP0_at0, ketTP0_at1, ketTP1_at0, ketTP1_at1, he, Fin.zero_eta, Fin.mk_one]

lemma ketbra_real_smul {σ : ℝ} (hσ : σ * σ = 1) (ψ : State 1) :
    ketbra ((σ : ℂ) • ψ) = ketbra ψ := by
  ext x y
  simp only [ketbra, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  have h : (σ : ℂ) * (σ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hσ, Complex.ofReal_one]
  linear_combination (ψ x * (starRingEnd ℂ) (ψ y)) * h

lemma neg_one_zpow_mul_self (k : ℤ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← mul_zpow]
  norm_num

theorem planeAngles : PlaneAngles := by
  refine ⟨fun p α β h => ?_, fun α β h => ?_, fun p hp α b => ?_⟩
  · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
    have hα : α = β + 2 * Real.pi * k := by linarith
    funext b
    cases p
    · show act (ketbra (ketTP (Real.pi / 2) α b)) = act (ketbra (ketTP (Real.pi / 2) β b))
      rw [hα, ketTP_xy_add_int]
    · show act (ketbra (ketTP α 0 b)) = act (ketbra (ketTP β 0 b))
      rw [hα, ketTP_add_int_mul_two_pi, ketbra_real_smul (neg_one_zpow_mul_self k)]
    · show act (ketbra (ketTP α (Real.pi / 2) b)) = act (ketbra (ketTP β (Real.pi / 2) b))
      rw [hα, ketTP_add_int_mul_two_pi, ketbra_real_smul (neg_one_zpow_mul_self k)]
  · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
    have hα : α = β + 2 * Real.pi * k := by linarith
    funext b
    show ketTP (Real.pi / 2) α b = ketTP (Real.pi / 2) β b
    rw [hα, ketTP_xy_add_int]
  · have h1 := ketTP_add_int_mul_two_pi α 0 1 b
    have h2 := ketTP_add_int_mul_two_pi α (Real.pi / 2) 1 b
    simp only [Int.cast_one, mul_one, zpow_one, Complex.ofReal_neg, Complex.ofReal_one, neg_smul,
      one_smul] at h1 h2
    cases p
    · exact absurd rfl hp
    · exact h1
    · exact h2

end

end QCertBench.OPENGRAPH
