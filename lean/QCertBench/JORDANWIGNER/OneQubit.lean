import QCertBench.JORDANWIGNER.Rot
import QCertBench.LOCALCOMP.Rot
import QCertBench.EXACTUNIV.Euler

/-!
# JORDANWIGNER: one-qubit rotations (proof, block `paulirot`)

* EXACTUNIV's `rxMat`, `rzMat` and CIRCUIT's `ryMat` are item LOCALCOMP's `e^{-i(θ/2)σ_a}`
  (`rxMat_expPauli`, `ryMat_expPauli`, `rzMat_expPauli`), so they compose and conjugate by LOCALCOMP's
  lemmas.
* A one-qubit gate on a wire is a tensor product (`onWire_eq_prodOp`), and `onWire` is linear in the
  form `c I - d A`; the one-letter string is `onWire j σ_a` (PAULI's claim `PauliStrings`).
* The claim `OneQubitRotations`.
* Four conjugations: `R_y(π/2) Z R_y(π/2)† = X`, `R_x(-π/2) Z R_x(-π/2)† = Y`,
  `R_x(π/2) Z R_x(π/2)† = -Y`, `R_y(-π/2) Z R_y(-π/2)† = -X`, from LOCALCOMP's
  `conj_expPauli_of_anticomm` and `e^{±iπ/2 σ} = ±iσ`.
* The Euler decomposition `R_y(-π/2) = R_x(π/2) R_z(π/2) R_x(-π/2)` (`ry_euler`) and the claim
  `EulerMerges`.
-/

namespace QCertBench.JORDANWIGNER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV
open QCertBench.LOCALCOMP (expPauli expPauli_eq expPauli_mul expPauli_conjTranspose expPauli_zero
  conj_expPauli_of_anticomm expPauli_pi_div_two expPauli_neg_pi_div_two)

noncomputable section

variable {n : ℕ}

/-! ## The `2 × 2` rotations as `e^{-i(θ/2)σ_a}` -/

/-- `e^{-i(θ/2)σ_a} = cos(θ/2) I - i sin(θ/2) σ_a`. -/
lemma expPauli_half (θ : ℝ) {a : Fin 4} (ha : a ≠ 0) :
    expPauli (-(θ / 2)) a =
      (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * Real.sin (θ / 2)) • pauliMat a := by
  rw [expPauli_eq _ ha, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
    ← sub_eq_add_neg]

lemma rxMat_expPauli (θ : ℝ) : rxMat θ = expPauli (-(θ / 2)) 1 := by
  rw [expPauli_half θ (a := 1) (by decide), pauliMat_one]
  apply ext2 <;> simp [rxMat, pauliXMat]

lemma ryMat_expPauli (θ : ℝ) : ryMat θ = expPauli (-(θ / 2)) 2 := by
  rw [expPauli_half θ (a := 2) (by decide), pauliMat_two]
  apply ext2 <;> simp [ryMat, pauliYMat] <;> (try ring_nf) <;> (try simp [Complex.I_sq])

lemma rzMat_expPauli (θ : ℝ) : rzMat θ = expPauli (-(θ / 2)) 3 := by
  rw [expPauli_half θ (a := 3) (by decide), pauliMat_three, rzMat_eq_ph]
  apply ext2 <;> simp [ph_eq_cos_sin, pauliZMat]
  ring_nf

lemma rxMat_add (a b : ℝ) : rxMat a * rxMat b = rxMat (a + b) := by
  rw [rxMat_expPauli, rxMat_expPauli, rxMat_expPauli, expPauli_mul]
  congr 1
  ring

lemma rxMat_conjTranspose (θ : ℝ) : (rxMat θ)ᴴ = rxMat (-θ) := by
  rw [rxMat_expPauli, rxMat_expPauli, expPauli_conjTranspose]
  congr 1
  ring

lemma rxMat_zero : rxMat 0 = 1 := by
  rw [rxMat_expPauli, show -((0 : ℝ) / 2) = 0 by ring, expPauli_zero]

/-! ## One-qubit gates on a wire -/

lemma embed_sub_jw {k : ℕ} (w : Fin k ↪ Fin n) (A B : Op k) :
    embed w (A - B) = embed w A - embed w B := by
  rw [sub_eq_add_neg, embed_add, ← neg_one_smul ℂ B, embed_smul, neg_one_smul, ← sub_eq_add_neg]

lemma op1_lin (c d : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    op1 (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - d • A) = c • (1 : Op 1) - d • op1 A := by
  rw [← op1_one]
  ext x y
  simp [op1]

lemma onWire_lin (j : Fin n) (c d : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onWire j (c • (1 : Matrix (Fin 2) (Fin 2) ℂ) - d • A) = c • (1 : Op n) - d • onWire j A := by
  simp only [onWire]
  rw [op1_lin, embed_sub_jw, embed_smul, embed_smul, embed_one]

/-- A one-qubit gate on wire `j` is the tensor product with `A` on `j` and `I` elsewhere. -/
lemma onWire_eq_prodOp (j : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onWire j A = prodOp (Function.update (fun _ => 1) j A) := by
  have h1 : op1 A = prodOp (fun _ : Fin 1 => A) := by
    ext x y
    simp [op1, prodOp_apply]
  rw [onWire, h1, embed_prodOp]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self]
    exact (wire i).injective.extend_apply _ _ 0
  · rw [Function.update_of_ne hi, Function.extend_apply']
    rintro ⟨k, hk⟩
    exact hi hk.symm

/-- `σ_a^{(j)} = onWire j σ_a` (PAULI's claim `PauliStrings`). -/
lemma pauliString_str1 (j : Fin n) (a : Fin 4) : pauliString (str1 j a) = onWire j (pauliMat a) := by
  obtain ⟨-, -, h, -⟩ := pauliStrings
  exact (h n j a).symm

lemma pauliRot_str1 (j : Fin n) (a : Fin 4) (θ : ℝ) :
    pauliRot (str1 j a) θ =
      onWire j ((Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * Real.sin (θ / 2)) • pauliMat a) := by
  rw [pauliRot_closedForm, onWire_lin, pauliString_str1]

/-- **The claim `OneQubitRotations`.** -/
theorem oneQubitRotations : OneQubitRotations := by
  intro n j θ
  refine ⟨?_, ?_, ?_⟩
  · rw [pauliRot_str1, rxMat_expPauli, expPauli_half θ (a := 1) (by decide)]
  · rw [pauliRot_str1, ryMat_expPauli, expPauli_half θ (a := 2) (by decide)]
  · rw [pauliRot_str1, rzMat_expPauli, expPauli_half θ (a := 3) (by decide)]

/-! ## Conjugations -/

/-- `e^{-i(φ/2)σ_a} σ_b e^{i(φ/2)σ_a} = e^{-iφσ_a} σ_b` when `σ_a`, `σ_b` anticommute. -/
lemma conj_half {a b : Fin 4} (ha : a ≠ 0) (h : Anticommuting b a) (φ : ℝ) :
    expPauli (-(φ / 2)) a * pauliMat b * (expPauli (-(φ / 2)) a)ᴴ = expPauli (-φ) a * pauliMat b := by
  rw [conj_expPauli_of_anticomm ha h, show 2 * -(φ / 2) = -φ by ring]

/-- A unitary `U` conjugates a rotation to the rotation about `U σ_a U†`. -/
lemma conj_rot2 (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U * Uᴴ = 1) (θ : ℝ) {a : Fin 4} (ha : a ≠ 0) :
    U * expPauli (-(θ / 2)) a * Uᴴ =
      (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * Real.sin (θ / 2)) • (U * pauliMat a * Uᴴ) := by
  rw [expPauli_half θ ha, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, hU]

lemma ry_conj_Z : ryMat (Real.pi / 2) * pauliMat 3 * (ryMat (Real.pi / 2))ᴴ = pauliMat 1 := by
  obtain ⟨-, -, -, -, hYZ, -⟩ := pauliMatrices
  rw [ryMat_expPauli, conj_half (a := 2) (b := 3) (by decide) (by decide),
    expPauli_neg_pi_div_two (j := 2) (by decide), pauliMat_two, pauliMat_three, pauliMat_one,
    Matrix.smul_mul, hYZ, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

lemma rx_neg_conj_Z :
    rxMat (-(Real.pi / 2)) * pauliMat 3 * (rxMat (-(Real.pi / 2)))ᴴ = pauliMat 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, hXZ⟩ := pauliMatrices
  rw [rxMat_expPauli, conj_half (a := 1) (b := 3) (by decide) (by decide), neg_neg,
    expPauli_pi_div_two (j := 1) (by decide), pauliMat_one, pauliMat_three, pauliMat_two,
    Matrix.smul_mul, hXZ, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

lemma rx_conj_Z : rxMat (Real.pi / 2) * pauliMat 3 * (rxMat (Real.pi / 2))ᴴ = -pauliMat 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, hXZ⟩ := pauliMatrices
  rw [rxMat_expPauli, conj_half (a := 1) (b := 3) (by decide) (by decide),
    expPauli_neg_pi_div_two (j := 1) (by decide), pauliMat_one, pauliMat_three, pauliMat_two,
    Matrix.smul_mul, hXZ, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]

lemma ry_neg_conj_Z :
    ryMat (-(Real.pi / 2)) * pauliMat 3 * (ryMat (-(Real.pi / 2)))ᴴ = -pauliMat 1 := by
  obtain ⟨-, -, -, -, hYZ, -⟩ := pauliMatrices
  rw [ryMat_expPauli, conj_half (a := 2) (b := 3) (by decide) (by decide), neg_neg,
    expPauli_pi_div_two (j := 2) (by decide), pauliMat_two, pauliMat_three, pauliMat_one,
    Matrix.smul_mul, hYZ, smul_smul, Complex.I_mul_I, neg_one_smul]

/-! ## The Euler decomposition and the merges -/

lemma rxMat_mul_conjTranspose (θ : ℝ) : rxMat θ * (rxMat θ)ᴴ = 1 := by
  rw [rxMat_conjTranspose, rxMat_add, add_neg_cancel, rxMat_zero]

lemma rxMat_conjTranspose_mul (θ : ℝ) : (rxMat θ)ᴴ * rxMat θ = 1 := by
  rw [rxMat_conjTranspose, rxMat_add, neg_add_cancel, rxMat_zero]

lemma ryMat_mul_conjTranspose (θ : ℝ) : ryMat θ * (ryMat θ)ᴴ = 1 := by
  rw [ryMat_conjTranspose, ryMat_mul_neg]

lemma ryMat_conjTranspose_mul (θ : ℝ) : (ryMat θ)ᴴ * ryMat θ = 1 := by
  rw [ryMat_conjTranspose, ryMat_add, neg_add_cancel, ryMat_zero]

/-- **The Euler decomposition below Eq. (S31)**: `R_y(-π/2) = R_x(π/2) R_z(π/2) R_x(-π/2)`. -/
lemma ry_euler :
    ryMat (-(Real.pi / 2)) = eulerMat (-(Real.pi / 2)) (Real.pi / 2) (Real.pi / 2) := by
  rw [eulerMat, ← rxMat_conjTranspose, rzMat_expPauli,
    conj_rot2 _ (rxMat_mul_conjTranspose _) _ (a := 3) (by decide), rx_conj_Z, ryMat_expPauli,
    expPauli_half (-(Real.pi / 2)) (a := 2) (by decide), neg_div, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg, mul_neg, neg_smul, smul_neg]

/-- `R_y(-π/2) R_z(-φ) = R_x(φ) R_y(-π/2)`. -/
lemma ry_rz (φ : ℝ) :
    ryMat (-(Real.pi / 2)) * rzMat (-φ) = rxMat φ * ryMat (-(Real.pi / 2)) := by
  have hconj : ryMat (-(Real.pi / 2)) * rzMat (-φ) * (ryMat (-(Real.pi / 2)))ᴴ = rxMat φ := by
    rw [rzMat_expPauli, conj_rot2 _ (ryMat_mul_conjTranspose _) _ (a := 3) (by decide),
      ry_neg_conj_Z, rxMat_expPauli, expPauli_half φ (a := 1) (by decide), neg_div, Real.cos_neg,
      Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul, smul_neg, neg_neg]
  calc ryMat (-(Real.pi / 2)) * rzMat (-φ)
      = ryMat (-(Real.pi / 2)) * rzMat (-φ) *
          ((ryMat (-(Real.pi / 2)))ᴴ * ryMat (-(Real.pi / 2))) := by
        rw [ryMat_conjTranspose_mul, Matrix.mul_one]
    _ = rxMat φ * ryMat (-(Real.pi / 2)) := by
        rw [← Matrix.mul_assoc, hconj]

/-- `R_z(φ) R_y(-π/2)† = R_y(-π/2)† R_x(-φ)`. -/
lemma rz_ry_conj (φ : ℝ) :
    rzMat φ * (ryMat (-(Real.pi / 2)))ᴴ = (ryMat (-(Real.pi / 2)))ᴴ * rxMat (-φ) := by
  have h := congrArg Matrix.conjTranspose (ry_rz φ)
  rw [conjTranspose_mul, conjTranspose_mul, rzMat_conjTranspose, rxMat_conjTranspose,
    neg_neg] at h
  exact h

/-- **The claim `EulerMerges`.** -/
theorem eulerMerges : EulerMerges := by
  unfold EulerMerges
  dsimp only
  intro φ
  have hE : rxMat (Real.pi / 2) * rzMat (Real.pi / 2) * rxMat (-(Real.pi / 2)) =
      ryMat (-(Real.pi / 2)) := ry_euler.symm
  have hE' : rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2)) * rxMat (-(Real.pi / 2)) =
      (ryMat (-(Real.pi / 2)))ᴴ := by
    rw [← hE]
    simp only [conjTranspose_mul, rxMat_conjTranspose, rzMat_conjTranspose, neg_neg,
      Matrix.mul_assoc]
  simp only [neg_neg]
  constructor
  · rw [hE, ry_rz, ← hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rxMat_add]
  · calc rzMat φ * rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2)) * rxMat (-(Real.pi / 2))
        = rzMat φ * (rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2)) * rxMat (-(Real.pi / 2))) := by
          simp only [Matrix.mul_assoc]
      _ = (ryMat (-(Real.pi / 2)))ᴴ * rxMat (-φ) := by rw [hE', rz_ry_conj]
      _ = rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2)) * rxMat (-(Real.pi / 2)) * rxMat (-φ) := by
          rw [hE']
      _ = rxMat (Real.pi / 2) * rzMat (-(Real.pi / 2)) * rxMat (-φ - Real.pi / 2) := by
          rw [Matrix.mul_assoc _ (rxMat (-(Real.pi / 2))), rxMat_add,
            show -(Real.pi / 2) + -φ = -φ - Real.pi / 2 by ring]

end

end QCertBench.JORDANWIGNER
