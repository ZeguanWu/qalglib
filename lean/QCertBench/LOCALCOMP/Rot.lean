import QCertBench.LOCALCOMP.Model
import QCertBench.PAULI.Strings
import QCertBench.PAULI.Conj
import QCertBench.VREG.Sites

/-!
# LOCALCOMP: the rotations `e^{iθσ_j}` and local Clifford operators (proof)

* Closed form `e^{iθσ_j} = cos θ · 1 + i sin θ · σ_j` for `j = 1, 2, 3` (`expPauli_eq`): `σ_z` is
  diagonal (`Matrix.exp_diagonal`), and `σ_x = M σ_z M⁻¹`, `σ_y = P σ_x P⁻¹` (`Matrix.exp_conj`).
* `e^{iθσ_j} e^{iθ'σ_j} = e^{i(θ+θ')σ_j}`, `(e^{iθσ_j})† = e^{−iθσ_j}`, unitarity, the squares at
  `±π/4` (HDERVB06 Eq. (40)).
* Conjugation: `e^{iθσ_j} σ_k e^{−iθσ_j}` is `σ_k` when `σ_j, σ_k` commute and `e^{2iθσ_j} σ_k`
  when they anticommute (`conj_expPauli`).
* `IsLocalCliff B`: a unitary `2 × 2` matrix that conjugates every Pauli matrix to `i^m` times a
  Pauli matrix. A tensor product of such matrices is in PAULI's `cliffordGroup n` on the wires along
  any bijection (`exists_clifford_siteProd`), and one such matrix is in `cliffordGroup 1`.
-/

namespace QCertBench.LOCALCOMP

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG

noncomputable section

/-! ## Closed form -/

/-- `M = [[1, 1], [1, −1]]`, which conjugates `σ_z` to `σ_x`. -/
def mH : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

/-- `P = diag(1, i)`, which conjugates `σ_x` to `σ_y`. -/
def mP : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

lemma mH_mul_self : mH * mH = (2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mH, Matrix.mul_apply, Fin.sum_univ_two]

lemma mH_inv : mH⁻¹ = (2 : ℂ)⁻¹ • mH :=
  Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, mH_mul_self, smul_smul]
    norm_num)

lemma mH_isUnit : IsUnit mH := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  norm_num [mH, Matrix.det_fin_two_of]

lemma mH_mul_inv : mH * mH⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 mH_isUnit)

lemma mP_inv : mP⁻¹ = !![1, 0; 0, -Complex.I] :=
  Matrix.inv_eq_left_inv (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mP, Matrix.mul_apply, Fin.sum_univ_two])

lemma mP_isUnit : IsUnit mP := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp [mP, Matrix.det_fin_two_of]

lemma mP_mul_inv : mP * mP⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 mP_isUnit)

lemma pauliZ_diagonal : pauliZMat = diagonal ![1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMat]

lemma pauliX_conj : pauliXMat = mH * pauliZMat * mH⁻¹ := by
  rw [mH_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mH, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_conj : pauliYMat = mP * pauliXMat * mP⁻¹ := by
  rw [mP_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mP, pauliXMat, pauliYMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma exp_I_mul (θ : ℝ) :
    Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + Complex.I * Real.sin θ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

lemma exp_neg_I_mul (θ : ℝ) :
    Complex.exp (-(Complex.I * θ)) = (Real.cos θ : ℂ) - Complex.I * Real.sin θ := by
  rw [← mul_neg, ← Complex.ofReal_neg, exp_I_mul, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

lemma expPauli_three (θ : ℝ) :
    expPauli θ 3 = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • pauliMat 3 := by
  have hd : expPauli θ 3 =
      diagonal ![Complex.exp (Complex.I * θ), Complex.exp (-(Complex.I * θ))] := by
    rw [expPauli, pauliMat_three, pauliZ_diagonal, ← diagonal_smul, Matrix.exp_diagonal,
      Pi.exp_def]
    congr 1
    funext i
    fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ]
  rw [hd, exp_I_mul, exp_neg_I_mul, pauliMat_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMat] <;> ring

lemma expPauli_one (θ : ℝ) :
    expPauli θ 1 = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • pauliMat 1 := by
  have hc : expPauli θ 1 = mH * expPauli θ 3 * mH⁻¹ := by
    rw [expPauli, expPauli, pauliMat_one, pauliMat_three, ← Matrix.exp_conj _ _ mH_isUnit,
      pauliX_conj, Matrix.mul_smul, Matrix.smul_mul]
  rw [hc, expPauli_three, pauliMat_three, pauliMat_one, pauliX_conj]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    mH_mul_inv]

lemma expPauli_two (θ : ℝ) :
    expPauli θ 2 = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • pauliMat 2 := by
  have hc : expPauli θ 2 = mP * expPauli θ 1 * mP⁻¹ := by
    rw [expPauli, expPauli, pauliMat_two, pauliMat_one, ← Matrix.exp_conj _ _ mP_isUnit,
      pauliY_conj, Matrix.mul_smul, Matrix.smul_mul]
  rw [hc, expPauli_one, pauliMat_one, pauliMat_two, pauliY_conj]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    mP_mul_inv]

/-- **`e^{iθσ_j} = cos θ · 1 + i sin θ · σ_j`** for `j = 1, 2, 3`. -/
theorem expPauli_eq (θ : ℝ) {j : Fin 4} (hj : j ≠ 0) :
    expPauli θ j = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • pauliMat j := by
  fin_cases j
  · exact absurd rfl hj
  · exact expPauli_one θ
  · exact expPauli_two θ
  · exact expPauli_three θ

/-! ## Products, adjoints, unitarity -/

/-- `e^{iθσ_j} e^{iθ'σ_j} = e^{i(θ+θ')σ_j}`. -/
theorem expPauli_mul (θ θ' : ℝ) (j : Fin 4) :
    expPauli θ j * expPauli θ' j = expPauli (θ + θ') j := by
  rw [expPauli, expPauli, expPauli, ← Matrix.exp_add_of_commute]
  · congr 1
    rw [← add_smul]
    push_cast
    ring_nf
  · exact ((Commute.refl _).smul_left _).smul_right _

lemma expPauli_zero (j : Fin 4) : expPauli 0 j = 1 := by
  rw [expPauli]
  simp

/-- `(e^{iθσ_j})† = e^{−iθσ_j}`. -/
theorem expPauli_conjTranspose (θ : ℝ) (j : Fin 4) : (expPauli θ j)ᴴ = expPauli (-θ) j := by
  rw [expPauli, ← Matrix.exp_conjTranspose, conjTranspose_smul, pauliMat_conjTranspose, expPauli]
  congr 2
  simp [Complex.conj_ofReal]

theorem expPauli_mul_conjTranspose (θ : ℝ) (j : Fin 4) : expPauli θ j * (expPauli θ j)ᴴ = 1 := by
  rw [expPauli_conjTranspose, expPauli_mul, add_neg_cancel, expPauli_zero]

theorem expPauli_conjTranspose_mul (θ : ℝ) (j : Fin 4) : (expPauli θ j)ᴴ * expPauli θ j = 1 := by
  rw [expPauli_conjTranspose, expPauli_mul, neg_add_cancel, expPauli_zero]

/-- `e^{±iπ/2 σ_j} = ±iσ_j`. -/
lemma expPauli_pi_div_two {j : Fin 4} (hj : j ≠ 0) :
    expPauli (Real.pi / 2) j = Complex.I • pauliMat j := by
  rw [expPauli_eq _ hj, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma expPauli_neg_pi_div_two {j : Fin 4} (hj : j ≠ 0) :
    expPauli (-(Real.pi / 2)) j = (-Complex.I) • pauliMat j := by
  rw [expPauli_eq _ hj, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- **HDERVB06 Eq. (40)**: `e^{iπ/4 σ_j}` squares to `iσ_j`. -/
theorem expPauli_quarter_sq {j : Fin 4} (hj : j ≠ 0) :
    expPauli (Real.pi / 4) j * expPauli (Real.pi / 4) j = Complex.I • pauliMat j := by
  rw [expPauli_mul, show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring,
    expPauli_pi_div_two hj]

/-- `e^{−iπ/4 σ_j}` squares to `−iσ_j`. -/
theorem expPauli_neg_quarter_sq {j : Fin 4} (hj : j ≠ 0) :
    expPauli (-(Real.pi / 4)) j * expPauli (-(Real.pi / 4)) j = (-Complex.I) • pauliMat j := by
  rw [expPauli_mul, show -(Real.pi / 4) + -(Real.pi / 4) = -(Real.pi / 2) by ring,
    expPauli_neg_pi_div_two hj]

/-! ## Conjugating Pauli matrices -/

/-- A Pauli matrix that anticommutes with `σ_j` moves through `e^{iθσ_j}` as `e^{−iθσ_j}`. -/
lemma pauliMat_mul_expPauli_of_anticomm {j k : Fin 4} (hj : j ≠ 0) (h : Anticommuting k j) (θ : ℝ) :
    pauliMat k * expPauli θ j = expPauli (-θ) j * pauliMat k := by
  have hkj := pauliMat_comm k j
  simp only [h, ↓reduceIte] at hkj
  rw [expPauli_eq _ hj, expPauli_eq _ hj, Real.cos_neg, Real.sin_neg]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul, hkj, smul_smul]
  push_cast
  ring_nf

/-- A Pauli matrix that commutes with `σ_j` commutes with `e^{iθσ_j}`. -/
lemma pauliMat_mul_expPauli_of_comm {j k : Fin 4} (h : ¬ Anticommuting k j) (θ : ℝ) :
    pauliMat k * expPauli θ j = expPauli θ j * pauliMat k := by
  have hkj := pauliMat_comm k j
  simp only [h, ↓reduceIte, one_smul] at hkj
  have hc : Commute (pauliMat k) (pauliMat j) := hkj
  exact (hc.smul_right (Complex.I * (θ : ℂ))).exp_right.eq

/-- `e^{iθσ_j} σ_k e^{−iθσ_j} = σ_k` when `σ_j, σ_k` commute. -/
theorem conj_expPauli_of_comm {j k : Fin 4} (h : ¬ Anticommuting k j) (θ : ℝ) :
    expPauli θ j * pauliMat k * (expPauli θ j)ᴴ = pauliMat k := by
  rw [← pauliMat_mul_expPauli_of_comm h, Matrix.mul_assoc, expPauli_mul_conjTranspose,
    Matrix.mul_one]

/-- `e^{iθσ_j} σ_k e^{−iθσ_j} = e^{2iθσ_j} σ_k` when `σ_j, σ_k` anticommute. -/
theorem conj_expPauli_of_anticomm {j k : Fin 4} (hj : j ≠ 0) (h : Anticommuting k j) (θ : ℝ) :
    expPauli θ j * pauliMat k * (expPauli θ j)ᴴ = expPauli (2 * θ) j * pauliMat k := by
  rw [Matrix.mul_assoc, expPauli_conjTranspose, pauliMat_mul_expPauli_of_anticomm hj h, neg_neg,
    ← Matrix.mul_assoc, expPauli_mul, two_mul]

/-! ## One-qubit Clifford matrices and their tensor products -/

/-- A `2 × 2` unitary that conjugates every Pauli matrix to `i^m` times a Pauli matrix. -/
def IsLocalCliff (B : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  B * Bᴴ = 1 ∧ ∀ k : Fin 4, ∃ (m : ℕ) (l : Fin 4), B * pauliMat k * Bᴴ = (Complex.I ^ m) • pauliMat l

lemma isLocalCliff_one : IsLocalCliff 1 :=
  ⟨by simp, fun k => ⟨0, k, by simp⟩⟩

lemma IsLocalCliff.mul {B B' : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsLocalCliff B)
    (hB' : IsLocalCliff B') : IsLocalCliff (B * B') := by
  refine ⟨?_, fun k => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B', hB'.1, Matrix.one_mul, hB.1]
  · obtain ⟨m, l, h⟩ := hB'.2 k
    obtain ⟨m', l', h'⟩ := hB.2 l
    refine ⟨m + m', l', ?_⟩
    have e : B * B' * pauliMat k * (B * B')ᴴ = B * (B' * pauliMat k * B'ᴴ) * Bᴴ := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e, h, Matrix.mul_smul, Matrix.smul_mul, h', smul_smul, pow_add]

lemma IsLocalCliff.smul {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsLocalCliff B) {c : ℂ}
    (hc : ‖c‖ = 1) : IsLocalCliff (c • B) := by
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  refine ⟨?_, fun k => ?_⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hB.1, hcc, one_smul]
  · obtain ⟨m, l, h⟩ := hB.2 k
    refine ⟨m, l, ?_⟩
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc,
      one_smul, h]

lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]
  ring

/-- `e^{±iπ/4 σ_j}` is a one-qubit Clifford matrix (`j = 1, 2, 3`). -/
theorem isLocalCliff_expPauli {j : Fin 4} (hj : j ≠ 0) {θ : ℝ}
    (hθ : θ = Real.pi / 4 ∨ θ = -(Real.pi / 4)) : IsLocalCliff (expPauli θ j) := by
  refine ⟨expPauli_mul_conjTranspose θ j, fun k => ?_⟩
  by_cases h : Anticommuting k j
  · rw [conj_expPauli_of_anticomm hj h]
    rcases hθ with rfl | rfl
    · rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, expPauli_pi_div_two hj, Matrix.smul_mul,
        pauliMat_mul, smul_smul]
      exact ⟨1 + (pauliPhase j k : ℕ), pauliXor j k, by rw [pow_add, pow_one]⟩
    · rw [show 2 * -(Real.pi / 4) = -(Real.pi / 2) by ring, expPauli_neg_pi_div_two hj,
        Matrix.smul_mul, pauliMat_mul, smul_smul]
      exact ⟨3 + (pauliPhase j k : ℕ), pauliXor j k, by rw [pow_add, I_pow_three]⟩
  · rw [conj_expPauli_of_comm h]
    exact ⟨0, k, by simp⟩

section Sites

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma siteProd_smul_factor' (c : V → ℂ) (B : V → Matrix (Fin 2) (Fin 2) ℂ) :
    siteProd (fun a => c a • B a) = (∏ a, c a) • siteProd B := by
  ext x y
  simp only [siteProd_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma siteProd_mem_unitaryGroup {B : V → Matrix (Fin 2) (Fin 2) ℂ} (h : ∀ v, B v * (B v)ᴴ = 1) :
    siteProd B ∈ unitaryGroup (VQubits V) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, siteProd_conjTranspose, siteProd_mul,
    siteProd_congr (B' := fun _ => 1) h]
  exact siteProd_one

/-- **A tensor product of one-qubit Clifford matrices is a Clifford unitary** on CIRCUIT's wires,
along any bijection `e : V ≃ Fin n`: it maps every Pauli string to a Pauli operator. -/
theorem exists_clifford_siteProd {B : V → Matrix (Fin 2) (Fin 2) ℂ} (hB : ∀ v, IsLocalCliff (B v))
    {n : ℕ} (e : V ≃ Fin n) :
    ∃ U : UOp n, (U : Op n) = relabelOp e (siteProd B) ∧ U ∈ cliffordGroup n := by
  have hu := relabelOp_mem_unitaryGroup e (siteProd_mem_unitaryGroup fun v => (hB v).1)
  refine ⟨⟨_, hu⟩, rfl, mem_cliffordGroup_of_strings fun s => ?_⟩
  choose m l hml using fun v => (hB v).2 (s (e v))
  show IsPauliOp (relabelOp e (siteProd B) * pauliString s * (relabelOp e (siteProd B))ᴴ)
  have hs : pauliString s = relabelOp e (vPauli fun v => s (e v)) := by
    rw [relabelOp_vPauli_fin]
    congr 1
    funext j
    simp
  rw [hs, ← relabelOp_conjTranspose, ← relabelOp_mul, ← relabelOp_mul, vPauli,
    siteProd_conjTranspose, siteProd_mul, siteProd_mul, siteProd_congr (B' := fun v =>
      Complex.I ^ m v • pauliMat (l v)) hml, siteProd_smul_factor', relabelOp_smul,
    Finset.prod_pow_eq_pow_sum, ← vPauli, relabelOp_vPauli_fin]
  exact isPauliOp_of_nat _ _

lemma siteProd_fin_one (B : Matrix (Fin 2) (Fin 2) ℂ) : siteProd (fun _ : Fin 1 => B) = op1 B := by
  ext x y
  simp [siteProd_apply, op1]

/-- A one-qubit Clifford matrix is an element of PAULI's `cliffordGroup 1`. -/
theorem exists_clifford_one {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsLocalCliff B) :
    ∃ U : UOp 1, (U : Op 1) = op1 B ∧ U ∈ cliffordGroup 1 := by
  obtain ⟨U, hU, hmem⟩ := exists_clifford_siteProd (B := fun _ : Fin 1 => B) (fun _ => hB)
    (Equiv.refl (Fin 1))
  refine ⟨U, ?_, hmem⟩
  rw [hU, relabelOp_refl, siteProd_fin_one]

end Sites

end

end QCertBench.LOCALCOMP
