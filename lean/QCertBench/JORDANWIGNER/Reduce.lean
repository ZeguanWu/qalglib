import QCertBench.JORDANWIGNER.OneQubit

/-!
# JORDANWIGNER: reduction to `Z`-string rotations (proof, block `paulirot`)

* `prodOp_conj_pauliRot`: a tensor product of one-qubit unitaries that maps, on every wire, the
  letter of `t` to the letter of `s` conjugates `R_t(θ)` to `R_s(θ)`.
* The claim `EulerReduction` (Eq. (S7)), with the Euler angles `(0, 0, 0)` for `I` and `z`,
  `(-π/2, π/2, π/2)` for `x` (that is `R_y(-π/2)`, as in (S31)) and `(π/2, 0, 0)` for `y` (that is
  `R_x(π/2)`, as in (S56)).
* Two one-qubit gates on distinct wires form one tensor product (`onWire_mul_onWire`), which gives
  the claims `RxxIdentity` (Eq. (S31)) and `HubbardBasisChange` (Eqs. (S55)–(S56)).
-/

namespace QCertBench.JORDANWIGNER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV

noncomputable section

variable {n : ℕ}

/-! ## The letters of `str1`, `str2`, `str3` -/

lemma str1_apply (j i : Fin n) (a : Fin 4) : str1 j a i = if i = j then a else 0 := by
  simp [str1, Function.update_apply]

lemma str2_apply (j k i : Fin n) (a b : Fin 4) :
    str2 j k a b i = if i = k then b else if i = j then a else 0 := by
  simp [str2, str1_apply, Function.update_apply]

lemma str3_apply (j k l i : Fin n) (a b c : Fin 4) :
    str3 j k l a b c i = if i = l then c else if i = k then b else if i = j then a else 0 := by
  simp [str3, str2_apply, Function.update_apply]

/-! ## Conjugation by a tensor product -/

/-- **Conjugation by a tensor product of one-qubit unitaries**: if `U_j† σ_{t_j} U_j = σ_{s_j}` on
every wire, then `(⊗U)† R_t(θ) (⊗U) = R_s(θ)`. -/
theorem prodOp_conj_pauliRot (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ j, (U j)ᴴ * U j = 1)
    (s t : PauliIndex n) (h : ∀ j, (U j)ᴴ * pauliMat (t j) * U j = pauliMat (s j)) (θ : ℝ) :
    (prodOp U)ᴴ * pauliRot t θ * prodOp U = pauliRot s θ := by
  have h1 : (prodOp U)ᴴ * prodOp U = 1 := by
    rw [prodOp_conjTranspose, prodOp_mul]
    simp only [hU]
    exact prodOp_one
  have h2 : (prodOp U)ᴴ * pauliString t * prodOp U = pauliString s := by
    rw [prodOp_conjTranspose, pauliString_eq, pauliString_eq, prodOp_mul, prodOp_mul]
    simp only [h]
  rw [pauliRot_closedForm, pauliRot_closedForm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, h1, h2]

/-! ## Eq. (S7) -/

/-- The Euler angle `α` of each letter (`0 = I, 1 = X, 2 = Y, 3 = Z`). -/
def eulerAlpha : Fin 4 → ℝ := ![0, -(Real.pi / 2), Real.pi / 2, 0]

/-- The Euler angle `β` of each letter. -/
def eulerBeta : Fin 4 → ℝ := ![0, Real.pi / 2, 0, 0]

/-- The Euler angle `γ` of each letter. -/
def eulerGamma : Fin 4 → ℝ := ![0, Real.pi / 2, 0, 0]

/-- The Euler rotation `U_rot = R_x(γ) R_z(β) R_x(α)` of a letter. -/
def eulerU (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  eulerMat (eulerAlpha a) (eulerBeta a) (eulerGamma a)

lemma eulerMat_zero : eulerMat 0 0 0 = 1 := by
  rw [eulerMat, rxMat_zero, rzMat_zero, Matrix.mul_one, Matrix.mul_one]

lemma eulerU_zero : eulerU 0 = 1 := eulerMat_zero

lemma eulerU_three : eulerU 3 = 1 := eulerMat_zero

lemma eulerU_one : eulerU 1 = ryMat (-(Real.pi / 2)) := ry_euler.symm

lemma eulerU_two : eulerU 2 = rxMat (Real.pi / 2) := by
  show rxMat 0 * rzMat 0 * rxMat (Real.pi / 2) = rxMat (Real.pi / 2)
  rw [rxMat_zero, rzMat_zero, Matrix.one_mul, Matrix.one_mul]

/-- `R_y(-π/2)† Z R_y(-π/2) = X`. -/
lemma keyX : (ryMat (-(Real.pi / 2)))ᴴ * pauliMat 3 * ryMat (-(Real.pi / 2)) = pauliMat 1 := by
  rw [show ryMat (-(Real.pi / 2)) = (ryMat (Real.pi / 2))ᴴ by rw [ryMat_conjTranspose],
    conjTranspose_conjTranspose]
  exact ry_conj_Z

/-- `R_x(π/2)† Z R_x(π/2) = Y`. -/
lemma keyY : (rxMat (Real.pi / 2))ᴴ * pauliMat 3 * rxMat (Real.pi / 2) = pauliMat 2 := by
  rw [show rxMat (Real.pi / 2) = (rxMat (-(Real.pi / 2)))ᴴ by rw [rxMat_conjTranspose, neg_neg],
    conjTranspose_conjTranspose]
  exact rx_neg_conj_Z

lemma fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a <;> simp

lemma eulerU_unitary (a : Fin 4) : (eulerU a)ᴴ * eulerU a = 1 := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl
  · simp [eulerU_zero]
  · rw [eulerU_one, ryMat_conjTranspose_mul]
  · rw [eulerU_two, rxMat_conjTranspose_mul]
  · simp [eulerU_three]

lemma eulerU_conj (a : Fin 4) :
    (eulerU a)ᴴ * pauliMat (if a = 0 then 0 else 3) * eulerU a = pauliMat a := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl
  · simp [eulerU_zero]
  · rw [eulerU_one]
    simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
    exact keyX
  · rw [eulerU_two]
    simp only [show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte]
    exact keyY
  · simp [eulerU_three]

/-- **The claim `EulerReduction`** (LQRSS22 Eq. (S7)). -/
theorem eulerReduction : EulerReduction :=
  ⟨eulerAlpha, eulerBeta, eulerGamma, fun _ s θ =>
    (prodOp_conj_pauliRot (fun j => eulerU (s j)) (fun j => eulerU_unitary (s j)) s
      (fun j => if s j = 0 then 0 else 3) (fun j => eulerU_conj (s j)) θ).symm⟩

/-! ## Two wires: Eqs. (S31), (S55), (S56) -/

/-- Two one-qubit gates on distinct wires form one tensor product. -/
lemma onWire_mul_onWire {j k : Fin n} (hjk : j ≠ k) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    onWire j A * onWire k B = prodOp (Function.update (Function.update (fun _ => 1) j A) k B) := by
  rw [onWire_eq_prodOp, onWire_eq_prodOp, prodOp_mul]
  congr 1
  funext i
  by_cases hik : i = k
  · subst hik
    simp [Ne.symm hjk]
  · by_cases hij : i = j
    · subst hij
      simp [hik]
    · simp [hij, hik]

/-- Conjugating a rotation by the same one-qubit unitary `A` on two distinct wires. -/
lemma conj_wires_two {j k : Fin n} (hjk : j ≠ k) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ * A = 1)
    (s t : PauliIndex n) (hj : Aᴴ * pauliMat (t j) * A = pauliMat (s j))
    (hk : Aᴴ * pauliMat (t k) * A = pauliMat (s k)) (hrest : ∀ i, i ≠ j → i ≠ k → t i = s i)
    (θ : ℝ) :
    onWire j Aᴴ * onWire k Aᴴ * pauliRot t θ * onWire j A * onWire k A = pauliRot s θ := by
  have hWc : Function.update (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j Aᴴ) k Aᴴ =
      fun i => (Function.update (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j A) k A i)ᴴ := by
    funext i
    by_cases hik : i = k
    · subst hik
      simp
    · by_cases hij : i = j
      · subst hij
        simp [hik]
      · simp [hij, hik]
  rw [Matrix.mul_assoc _ (onWire j A), onWire_mul_onWire hjk, onWire_mul_onWire hjk, hWc,
    ← prodOp_conjTranspose]
  refine prodOp_conj_pauliRot (Function.update (Function.update (fun _ => 1) j A) k A)
    (fun i => ?_) s t (fun i => ?_) θ
  · by_cases hik : i = k
    · subst hik
      simpa using hA
    · by_cases hij : i = j
      · subst hij
        simpa [hik] using hA
      · simp [hij, hik]
  · by_cases hik : i = k
    · subst hik
      simpa using hk
    · by_cases hij : i = j
      · subst hij
        simpa [hik] using hj
      · simp [hij, hik, hrest i hij hik]

/-- **The claim `RxxIdentity`** (LQRSS22 Eq. (S31) and the Euler decomposition below it). -/
theorem rxxIdentity : RxxIdentity := by
  unfold RxxIdentity
  dsimp only
  refine ⟨ry_euler, fun n j k hjk θ => ?_⟩
  simp only [neg_neg]
  rw [show ryMat (Real.pi / 2) = (ryMat (-(Real.pi / 2)))ᴴ by rw [ryMat_conjTranspose, neg_neg]]
  refine (conj_wires_two hjk _ (ryMat_conjTranspose_mul _) (str2 j k 1 1) (str2 j k 3 3) ?_ ?_ ?_
    θ).symm
  · simp only [str2_apply, hjk, ↓reduceIte]
    exact keyX
  · simp only [str2_apply, ↓reduceIte]
    exact keyX
  · intro i hij hik
    simp only [str2_apply, hik, hij, ↓reduceIte]

/-- **The claim `HubbardBasisChange`** (LQRSS22 Eqs. (S55)–(S56)). -/
theorem hubbardBasisChange : HubbardBasisChange := by
  unfold HubbardBasisChange
  dsimp only
  intro n j k l hjk hjl _hkl θ
  simp only [neg_neg]
  constructor
  · rw [show ryMat (Real.pi / 2) = (ryMat (-(Real.pi / 2)))ᴴ by rw [ryMat_conjTranspose, neg_neg]]
    refine (conj_wires_two hjl _ (ryMat_conjTranspose_mul _) (str3 j k l 1 3 1) (str3 j k l 3 3 3)
      ?_ ?_ ?_ θ).symm
    · simp only [str3_apply, hjl, hjk, ↓reduceIte]
      exact keyX
    · simp only [str3_apply, ↓reduceIte]
      exact keyX
    · intro i hij hil
      simp only [str3_apply, hil, hij, ↓reduceIte]
  · rw [show rxMat (-(Real.pi / 2)) = (rxMat (Real.pi / 2))ᴴ by rw [rxMat_conjTranspose]]
    refine (conj_wires_two hjl _ (rxMat_conjTranspose_mul _) (str3 j k l 2 3 2) (str3 j k l 3 3 3)
      ?_ ?_ ?_ θ).symm
    · simp only [str3_apply, hjl, hjk, ↓reduceIte]
      exact keyY
    · simp only [str3_apply, ↓reduceIte]
      exact keyY
    · intro i hij hil
      simp only [str3_apply, hil, hij, ↓reduceIte]

end

end QCertBench.JORDANWIGNER
