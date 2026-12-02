import QCertBench.JORDANWIGNER.Statement
import QCertBench.DME.Swap

/-!
# JORDANWIGNER: Pauli-string rotations (proof, block `paulirot`)

* The closed form `R_s(θ) = cos(θ/2) I - i sin(θ/2) P_s` (`pauliRot_closedForm`): `P_s² = I`
  (PAULI's `pauliString_mul_self`) and item DME's `expI_of_sq_eq_one`.
* The group law, the adjoint, unitarity, the exponential of a real multiple of a string, and the
  identity string (`pauliRotBasics`).
* Byproduct propagation `P_t R_s(θ) = R_s(±θ) P_t` from PAULI's commutation rule
  (`byproductPropagation`).

It proves the claims `PauliRotClosedForm`, `PauliRotBasics` and `ByproductPropagation`.
-/

namespace QCertBench.JORDANWIGNER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

noncomputable section

variable {n : ℕ}

/-! ## The closed form -/

/-- `R_s(θ)` is item DME's `expI P_s (-θ/2) = e^{i(-θ/2) P_s}`. -/
lemma pauliRot_eq_expI (s : PauliIndex n) (θ : ℝ) :
    pauliRot s θ = QCertBench.QDRIFT.expI (pauliString s) (-(θ / 2)) := by
  rw [pauliRot, QCertBench.QDRIFT.expI]
  congr 2
  push_cast
  ring

/-- **`R_s(θ) = cos(θ/2) I - i sin(θ/2) P_s`.** -/
theorem pauliRot_closedForm (s : PauliIndex n) (θ : ℝ) :
    pauliRot s θ =
      (Real.cos (θ / 2) : ℂ) • (1 : Op n) - (Complex.I * Real.sin (θ / 2)) • pauliString s := by
  rw [pauliRot_eq_expI, QCertBench.DME.expI_of_sq_eq_one (pauliString_mul_self s), Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul, ← sub_eq_add_neg]

theorem pauliRotClosedForm : PauliRotClosedForm :=
  fun _ s θ => pauliRot_closedForm s θ

/-- `e^{-iθ/2} = cos(θ/2) - i sin(θ/2)`. -/
lemma cexp_neg_half (θ : ℝ) :
    Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * Real.sin (θ / 2) := by
  have h : -(Complex.I * ((θ : ℂ) / 2)) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-! ## The group law, adjoints, unitarity -/

lemma pauliRot_zero (s : PauliIndex n) : pauliRot s 0 = 1 := by
  rw [pauliRot_closedForm]
  simp

lemma pauliRot_mul (s : PauliIndex n) (θ θ' : ℝ) :
    pauliRot s θ * pauliRot s θ' = pauliRot s (θ + θ') := by
  rw [pauliRot, pauliRot, pauliRot, ← Matrix.exp_add_of_commute]
  · congr 1
    rw [← add_smul]
    push_cast
    ring_nf
  · exact ((Commute.refl _).smul_left _).smul_right _

lemma pauliRot_conjTranspose (s : PauliIndex n) (θ : ℝ) :
    (pauliRot s θ)ᴴ = pauliRot s (-θ) := by
  rw [pauliRot_closedForm, pauliRot_closedForm, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_one, pauliString_conjTranspose, neg_div, Real.cos_neg,
    Real.sin_neg]
  congr 2
  · rw [Complex.star_def, Complex.conj_ofReal]
  · rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring

lemma pauliRot_mul_conjTranspose (s : PauliIndex n) (θ : ℝ) :
    pauliRot s θ * (pauliRot s θ)ᴴ = 1 := by
  rw [pauliRot_conjTranspose, pauliRot_mul, add_neg_cancel, pauliRot_zero]

lemma pauliRot_conjTranspose_mul (s : PauliIndex n) (θ : ℝ) :
    (pauliRot s θ)ᴴ * pauliRot s θ = 1 := by
  rw [pauliRot_conjTranspose, pauliRot_mul, neg_add_cancel, pauliRot_zero]

lemma pauliRot_mem (s : PauliIndex n) (θ : ℝ) : pauliRot s θ ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliRot_mul_conjTranspose]

/-- `exp(-iτ c P_s) = R_s(2cτ)` for real `c`, `τ`. -/
lemma exp_smul_pauliString (s : PauliIndex n) (c τ : ℝ) :
    NormedSpace.exp ((-(Complex.I * τ)) • ((c : ℂ) • pauliString s)) = pauliRot s (2 * c * τ) := by
  rw [pauliRot, smul_smul]
  congr 2
  push_cast
  ring

/-- The same with the coefficient and the angle given by equations, for rewriting. -/
lemma exp_term (s : PauliIndex n) (c : ℂ) (r τ θ : ℝ) (hc : c = r) (hθ : θ = 2 * r * τ) :
    NormedSpace.exp ((-(Complex.I * τ)) • (c • pauliString s)) = pauliRot s θ := by
  subst hc
  subst hθ
  exact exp_smul_pauliString s r τ

/-- For the identity string, `R_I(θ) = e^{-iθ/2} I`. -/
lemma pauliRot_id (θ : ℝ) :
    pauliRot (fun _ : Fin n => (0 : Fin 4)) θ =
      Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) • (1 : Op n) := by
  rw [pauliRot_closedForm, pauliString_zero', cexp_neg_half, sub_smul]

theorem pauliRotBasics : PauliRotBasics :=
  ⟨fun _ s => ⟨pauliRot_zero s, pauliRot_mul s, pauliRot_conjTranspose s, pauliRot_mem s,
    exp_smul_pauliString s⟩, fun _ θ => pauliRot_id θ⟩

/-! ## Byproduct propagation -/

lemma anticommCount_comm (s t : PauliIndex n) : anticommCount t s = anticommCount s t := by
  unfold anticommCount
  rw [Finset.filter_congr (q := fun j => Anticommuting (s j) (t j))]
  intro j _
  unfold Anticommuting
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, Ne.symm h3⟩

/-- **`P_t R_s(θ) = R_s((-1)^m θ) P_t`**, `m` the number of anticommuting wires. -/
theorem byproduct (s t : PauliIndex n) (θ : ℝ) :
    pauliString t * pauliRot s θ =
      pauliRot s ((-1 : ℝ) ^ anticommCount s t * θ) * pauliString t := by
  have hc := pauliString_comm t s
  rw [anticommCount_comm] at hc
  rw [pauliRot_closedForm, pauliRot_closedForm]
  rcases Nat.even_or_odd (anticommCount s t) with he | ho
  · rw [he.neg_one_pow, one_smul] at hc
    rw [he.neg_one_pow, one_mul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, hc]
  · rw [ho.neg_one_pow, neg_one_smul] at hc
    rw [ho.neg_one_pow, neg_one_mul, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      mul_neg]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, hc, smul_neg, neg_smul, neg_mul]

theorem byproductPropagation : ByproductPropagation :=
  fun _ s t θ => byproduct s t θ

end

end QCertBench.JORDANWIGNER
