import QCertBench.SSOHAM.Family
import QCertBench.ONEBITTELE.Basic

/-!
# SSOHAM: `A(s) = (1 − s)Z ⊗ 1 + sX ⊗ A` and the general family (`AFacts`, `GeneralFamily`)

Supp. p. 6 of SSO19.
* `Amat_sq`: `A(s)² = (1 − s)²1 + s²(1 ⊗ A²)` from `Z² = X² = 1` and `ZX + XZ = 0`;
* `norm_sq_Amat`: `‖A(s)ψ‖² = (1 − s)²‖ψ‖² + s²(‖Au‖² + ‖Av‖²)` for `ψ = |0⟩u + |1⟩v`, hence `‖A(s)ψ‖ ≥ √Δ*(s)‖ψ‖`
  from `‖Aw‖ ≥ ‖w‖/κ` and `‖A(s)‖ ≤ 1` from `‖A‖ ≤ 1`;
* the eigenvalues `±√((1 − s)² + (sλ)²)`: an eigenvector `|0⟩u + |1⟩v` gives `s²A²u = (μ² − (1 − s)²)u` (and the same
  for `v`), so `μ² = (1 − s)² + (sλ)²` for an eigenvalue `λ` of `A`; conversely, for `Ae = λe` the vectors
  `|0⟩(μ + 1 − s)e + |1⟩sλe` and `|0⟩sλe + |1⟩(μ − 1 + s)e` are eigenvectors for `μ = ±√((1 − s)² + (sλ)²)`;
* the endpoints `|x(0)⟩ = |−⟩|b⟩` (`A(0) = Z ⊗ 1`) and `|x(1)⟩ = |+⟩|x⟩` (`A(1) = X ⊗ A`).
-/

namespace QCertBench.SSOHAM

open Matrix Set QCertBench.CIRCUIT
open QCertBench.DENSITY (kron kron_mul_kron kron_conjTranspose kron_one_one)
open QCertBench.LTQLSP (Qb top bot decomp parts_eq act_kron b_ne_zero norm_act_ge_of_qlsp isUnit_of_ge
  eigenvalues_mem_spectrum kron_add_left tensor_zero_right)
open QCertBench.QLSP (IsQLSPMatrix solState)
open QCertBench.ADIABATIC (realSpectrum)
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

noncomputable section

variable {n N : ℕ}

/-! ### Eigenvectors and the real spectrum of a Hermitian matrix -/

theorem spectrum_real_eq_realSpectrum (M : Op N) : spectrum ℝ M = realSpectrum M := by
  ext μ
  rw [← spectrum.preimage_algebraMap ℂ]
  simp [realSpectrum]

theorem act_eigenvectorBasis {M : Op N} (hM : M.IsHermitian) (j : Qubits N) :
    act M (hM.eigenvectorBasis j) = ((hM.eigenvalues j : ℝ) : ℂ) • hM.eigenvectorBasis j := by
  rw [act_eq, hM.mulVec_eigenvectorBasis j]
  rfl

theorem inner_eig_act {M : Op N} (hM : M.IsHermitian) (j : Qubits N) (w : State N) :
    ⟪(hM.eigenvectorBasis j : State N), act M w⟫_ℂ =
      (hM.eigenvalues j : ℂ) * ⟪(hM.eigenvectorBasis j : State N), w⟫_ℂ := by
  rw [inner_act_herm hM, act_eigenvectorBasis, inner_smul_left, Complex.conj_ofReal]

/-- If `(f j − c)⟨e_j, w⟩ = 0` for every vector `e_j` of an eigenbasis and `w ≠ 0`, then `f j = c` for some `j`. -/
theorem exists_index_of_inner {M : Op N} (hM : M.IsHermitian) {w : State N} (hw : w ≠ 0) {f : Qubits N → ℂ}
    {c : ℂ} (h : ∀ j, (f j - c) * ⟪(hM.eigenvectorBasis j : State N), w⟫_ℂ = 0) : ∃ j, f j = c := by
  by_contra hne
  push Not at hne
  apply hw
  rw [← hM.eigenvectorBasis.sum_repr' w]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(mul_eq_zero.1 (h j)).resolve_left (sub_ne_zero.2 (hne j)), zero_smul]

/-- An eigenvector of a Hermitian matrix gives a point of its real spectrum. -/
theorem mem_spectrum_of_eigvec {M : Op N} (hM : M.IsHermitian) {w : State N} (hw : w ≠ 0) {μ : ℝ}
    (h : act M w = (μ : ℂ) • w) : μ ∈ spectrum ℝ M := by
  obtain ⟨j, hj⟩ := exists_index_of_inner hM hw (f := fun j => (hM.eigenvalues j : ℂ)) (c := μ) fun j => by
    rw [sub_mul, ← inner_eig_act hM, h, inner_smul_right, sub_self]
  have hj' : hM.eigenvalues j = μ := Complex.ofReal_injective hj
  rw [← hj']
  exact eigenvalues_mem_spectrum hM j

/-- A point of the real spectrum of a Hermitian matrix has a unit eigenvector. -/
theorem exists_eigvec_of_mem {M : Op N} (hM : M.IsHermitian) {μ : ℝ} (hμ : μ ∈ spectrum ℝ M) :
    ∃ w : State N, ‖w‖ = 1 ∧ act M w = (μ : ℂ) • w := by
  rw [spectrum_real_eq_realSpectrum] at hμ
  obtain ⟨j, hj⟩ := (ADIABATIC.mem_realSpectrum_iff hM).1 hμ
  exact ⟨hM.eigenvectorBasis j, hM.eigenvectorBasis.orthonormal.1 j, by rw [act_eigenvectorBasis, hj]⟩

/-- `‖M⁻¹‖ ≤ 1/g` when `‖Mv‖ ≥ g‖v‖`. -/
theorem norm_inv_le_of_ge {M : Op N} {g : ℝ} (hg : 0 < g) (hlow : ∀ v, g * ‖v‖ ≤ ‖act M v‖) :
    ‖M⁻¹‖ ≤ g⁻¹ := by
  have hU := isUnit_of_ge hg hlow
  refine ADIABATIC.norm_le_of_forall_apply (inv_nonneg.2 hg.le) fun v => ?_
  change ‖act M⁻¹ v‖ ≤ g⁻¹ * ‖v‖
  have h := hlow (act M⁻¹ v)
  rw [QLSP.act_act_inv hU] at h
  calc ‖act M⁻¹ v‖ = g⁻¹ * (g * ‖act M⁻¹ v‖) := by rw [← mul_assoc, inv_mul_cancel₀ hg.ne', one_mul]
    _ ≤ g⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hg.le)

theorem re_inner_self (ψ : State N) : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

theorem norm_sq_act_herm {M : Op N} (hM : M.IsHermitian) (ψ : State N) :
    ‖act M ψ‖ ^ 2 = (⟪ψ, act (M * M) ψ⟫_ℂ).re := by
  rw [act_mul_apply, inner_act_herm hM, re_inner_self]

/-- A vector `|0⟩a + |1⟩b` with `a ≠ 0` is nonzero. -/
theorem parts_ne_zero_left {a b : State N} (ha : a ≠ 0) : tensor (ket (0 : Qubits 1)) a + tensor (ket 1) b ≠ 0 := by
  intro h
  have h2 := norm_sq_parts a b
  rw [h, norm_zero] at h2
  have := norm_pos_iff.2 ha
  nlinarith [sq_nonneg ‖b‖]

/-- A vector `|0⟩a + |1⟩b` with `b ≠ 0` is nonzero. -/
theorem parts_ne_zero_right {a b : State N} (hb : b ≠ 0) : tensor (ket (0 : Qubits 1)) a + tensor (ket 1) b ≠ 0 := by
  intro h
  have h2 := norm_sq_parts a b
  rw [h, norm_zero] at h2
  have := norm_pos_iff.2 hb
  nlinarith [sq_nonneg ‖a‖]

theorem norm_sq_top_bot (ψ : State (1 + n)) : ‖ψ‖ ^ 2 = ‖top ψ‖ ^ 2 + ‖bot ψ‖ ^ 2 := by
  conv_lhs => rw [decomp ψ]
  exact norm_sq_parts _ _

/-! ### One qubit -/

theorem Z_mul_Z : PAULI.pauliZMat * PAULI.pauliZMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PAULI.pauliZMat]

theorem X_mul_X : pauliXMat * pauliXMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat]

theorem ZX_add_XZ : PAULI.pauliZMat * pauliXMat + pauliXMat * PAULI.pauliZMat = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PAULI.pauliZMat, pauliXMat]

theorem Z_conj : PAULI.pauliZMatᴴ = PAULI.pauliZMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PAULI.pauliZMat]

theorem X_conj : pauliXMatᴴ = pauliXMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat]

theorem op1_add' (P Q : Matrix (Fin 2) (Fin 2) ℂ) : op1 (P + Q) = op1 P + op1 Q := by
  ext x y
  rfl

theorem op1_zero' : op1 (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext x y
  rfl

theorem kron_zero_left' (B : Op n) : kron (0 : Op 1) B = 0 := by
  ext i j
  simp [kron]

theorem tensor_neg_left' {m : ℕ} (u : State m) (v : State n) : tensor (-u) v = -tensor u v := by
  ext z
  simp only [tensor_apply, PiLp.neg_apply]
  ring

theorem act_Z_ket0 : act (op1 PAULI.pauliZMat) (ket (0 : Qubits 1)) = ket 0 := by
  rw [EIGFILTER.zero_qubits_one, act_op1_ket]
  simp [PAULI.pauliZMat]

theorem act_Z_ket1 : act (op1 PAULI.pauliZMat) (ket (1 : Qubits 1)) = -ket 1 := by
  rw [LTQLSP.one_qubits_one, act_op1_ket]
  simp [PAULI.pauliZMat]

theorem act_X_ket0 : act (op1 pauliXMat) (ket (0 : Qubits 1)) = ket 1 := by
  rw [EIGFILTER.zero_qubits_one, LTQLSP.one_qubits_one, act_op1_ket]
  simp [pauliXMat]

theorem act_X_ket1 : act (op1 pauliXMat) (ket (1 : Qubits 1)) = ket 0 := by
  rw [EIGFILTER.zero_qubits_one, LTQLSP.one_qubits_one, act_op1_ket]
  simp [pauliXMat]

theorem act_Z_plus : act (op1 PAULI.pauliZMat) ONEBITTELE.plus = ONEBITTELE.minus := by
  rw [ONEBITTELE.plus, ONEBITTELE.minus, map_smul, map_add, ← EIGFILTER.zero_qubits_one,
    ← LTQLSP.one_qubits_one, act_Z_ket0, act_Z_ket1, sub_eq_add_neg]

theorem act_X_plus : act (op1 pauliXMat) ONEBITTELE.plus = ONEBITTELE.plus := by
  rw [ONEBITTELE.plus, map_smul, map_add, ← EIGFILTER.zero_qubits_one, ← LTQLSP.one_qubits_one, act_X_ket0,
    act_X_ket1, add_comm]

theorem norm_plus : ‖ONEBITTELE.plus‖ = 1 := by
  rw [← ONEBITTELE.hadamard_ket0, ONEBITTELE.norm_act_of_mem ONEBITTELE.hm_unitary, norm_ket]

theorem norm_minus : ‖ONEBITTELE.minus‖ = 1 := by
  rw [← ONEBITTELE.hadamard_ket1, ONEBITTELE.norm_act_of_mem ONEBITTELE.hm_unitary, norm_ket]

theorem norm_bbar {b : State n} (hb : ‖b‖ = 1) : ‖bbar b‖ = 1 := by
  rw [bbar, norm_tensor, norm_plus, hb, one_mul]

/-! ### `A(s)` -/

theorem Amat_isHermitian {A : Op n} (hA : A.IsHermitian) (s : ℝ) : (Amat A s).IsHermitian := by
  rw [IsHermitian, Amat, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, kron_conjTranspose,
    kron_conjTranspose, ← op1_conjTranspose, ← op1_conjTranspose, Z_conj, X_conj, conjTranspose_one, hA.eq]
  simp

/-- **`A(s)² = (1 − s)²1 + s²(1 ⊗ A²)`**. -/
theorem Amat_sq (A : Op n) (s : ℝ) :
    Amat A s * Amat A s =
      (((1 - s) ^ 2 : ℝ) : ℂ) • (1 : Op (1 + n)) + ((s ^ 2 : ℝ) : ℂ) • kron (1 : Op 1) (A * A) := by
  have hPP : kron (op1 PAULI.pauliZMat) (1 : Op n) * kron (op1 PAULI.pauliZMat) 1 = 1 := by
    rw [kron_mul_kron, ← op1_mul, Z_mul_Z, op1_one, one_mul, kron_one_one]
  have hQQ : kron (op1 pauliXMat) A * kron (op1 pauliXMat) A = kron 1 (A * A) := by
    rw [kron_mul_kron, ← op1_mul, X_mul_X, op1_one]
  have hPQ : kron (op1 PAULI.pauliZMat) (1 : Op n) * kron (op1 pauliXMat) A +
      kron (op1 pauliXMat) A * kron (op1 PAULI.pauliZMat) 1 = 0 := by
    rw [kron_mul_kron, kron_mul_kron, one_mul, mul_one, ← op1_mul, ← op1_mul, ← kron_add_left, ← op1_add',
      ZX_add_XZ, op1_zero', kron_zero_left']
  have e : Amat A s * Amat A s =
      (((1 - s : ℝ) : ℂ) * ((1 - s : ℝ) : ℂ)) •
          (kron (op1 PAULI.pauliZMat) (1 : Op n) * kron (op1 PAULI.pauliZMat) 1) +
        (((1 - s : ℝ) : ℂ) * (s : ℂ)) •
          (kron (op1 PAULI.pauliZMat) (1 : Op n) * kron (op1 pauliXMat) A +
            kron (op1 pauliXMat) A * kron (op1 PAULI.pauliZMat) 1) +
        ((s : ℂ) * (s : ℂ)) • (kron (op1 pauliXMat) A * kron (op1 pauliXMat) A) := by
    rw [Amat]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    module
  rw [e, hPP, hQQ, hPQ, smul_zero, add_zero,
    show ((1 - s : ℝ) : ℂ) * ((1 - s : ℝ) : ℂ) = (((1 - s) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (s : ℂ) * (s : ℂ) = ((s ^ 2 : ℝ) : ℂ) by push_cast; ring]

theorem act_kron1 (A : Op n) (ψ : State (1 + n)) :
    act (kron (1 : Op 1) A) ψ = tensor (ket (0 : Qubits 1)) (act A (top ψ)) + tensor (ket 1) (act A (bot ψ)) := by
  conv_lhs => rw [decomp ψ]
  rw [map_add, act_kron, act_kron, act_one]
  rfl

/-- `‖A(s)ψ‖² = (1 − s)²‖ψ‖² + s²(‖Au‖² + ‖Av‖²)` for `ψ = |0⟩u + |1⟩v`. -/
theorem norm_sq_Amat {A : Op n} (hA : A.IsHermitian) (s : ℝ) (ψ : State (1 + n)) :
    ‖act (Amat A s) ψ‖ ^ 2 = (1 - s) ^ 2 * ‖ψ‖ ^ 2 + s ^ 2 * (‖act A (top ψ)‖ ^ 2 + ‖act A (bot ψ)‖ ^ 2) := by
  have hK : kron (1 : Op 1) (A * A) = kron 1 A * kron 1 A := by rw [kron_mul_kron, one_mul]
  have hKh : (kron (1 : Op 1) A).IsHermitian := by
    rw [IsHermitian, kron_conjTranspose, conjTranspose_one, hA.eq]
  rw [norm_sq_act_herm (Amat_isHermitian hA s), Amat_sq, act_add, act_smul, act_smul, _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, act_one, one_apply_eq_self,
    inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, re_inner_self, hK, ← norm_sq_act_herm hKh, act_kron1, norm_sq_parts]

theorem gapStar_pos {κ : ℝ} (hκ : 0 < κ) (s : ℝ) : 0 < gapStar κ s := by
  unfold gapStar
  rcases eq_or_ne s 1 with rfl | h
  · have : 0 < (1 / κ) ^ 2 := by positivity
    simpa using this
  · have h1 : 0 < (1 - s) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm h))))
    have h2 : 0 ≤ (s / κ) ^ 2 := sq_nonneg _
    linarith

/-- **`‖A(s)ψ‖ ≥ √Δ*(s)‖ψ‖`** under the QLSP promise. -/
theorem Amat_lower {κ : ℝ} {A : Op n} (hA : IsQLSPMatrix κ A) (s : ℝ) (ψ : State (1 + n)) :
    Real.sqrt (gapStar κ s) * ‖ψ‖ ≤ ‖act (Amat A s) ψ‖ := by
  have hκ0 : 0 < κ := by linarith [hA.1]
  have h1 := norm_act_ge_of_qlsp hA (top ψ)
  have h2 := norm_act_ge_of_qlsp hA (bot ψ)
  have e1 : (κ⁻¹ * ‖top ψ‖) ^ 2 ≤ ‖act A (top ψ)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have e2 : (κ⁻¹ * ‖bot ψ‖) ^ 2 ≤ ‖act A (bot ψ)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hsq : gapStar κ s * ‖ψ‖ ^ 2 ≤ ‖act (Amat A s) ψ‖ ^ 2 := by
    rw [norm_sq_Amat hA.2.1, norm_sq_top_bot ψ, gapStar, add_mul]
    have e3 : (s / κ) ^ 2 * (‖top ψ‖ ^ 2 + ‖bot ψ‖ ^ 2) =
        s ^ 2 * ((κ⁻¹ * ‖top ψ‖) ^ 2 + (κ⁻¹ * ‖bot ψ‖) ^ 2) := by ring
    have e4 : s ^ 2 * ((κ⁻¹ * ‖top ψ‖) ^ 2 + (κ⁻¹ * ‖bot ψ‖) ^ 2) ≤
        s ^ 2 * (‖act A (top ψ)‖ ^ 2 + ‖act A (bot ψ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add e1 e2) (sq_nonneg s)
    linarith
  calc Real.sqrt (gapStar κ s) * ‖ψ‖ = Real.sqrt (gapStar κ s * ‖ψ‖ ^ 2) := by
        rw [Real.sqrt_mul (gapStar_pos hκ0 s).le, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt (‖act (Amat A s) ψ‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖act (Amat A s) ψ‖ := Real.sqrt_sq (norm_nonneg _)

/-- **`‖A(s)‖ ≤ 1`** under the QLSP promise, for `s ∈ [0, 1]`. -/
theorem norm_Amat_le {κ s : ℝ} {A : Op n} (hA : IsQLSPMatrix κ A) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖Amat A s‖ ≤ 1 := by
  have hA1 : ‖A‖ ≤ 1 := ((QLSP.conditionNorm n κ A hA.1 hA.2.1).1 hA).2.1
  refine ADIABATIC.norm_le_of_forall_apply zero_le_one fun ψ => ?_
  change ‖act (Amat A s) ψ‖ ≤ 1 * ‖ψ‖
  rw [one_mul]
  have e1 := pow_le_pow_left₀ (norm_nonneg _) (norm_act_le_of_le hA1 (top ψ)) 2
  have e2 := pow_le_pow_left₀ (norm_nonneg _) (norm_act_le_of_le hA1 (bot ψ)) 2
  have hc : (1 - s) ^ 2 + s ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hs.2)]
  have hsq : ‖act (Amat A s) ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [norm_sq_Amat hA.2.1, norm_sq_top_bot ψ]
    have e4 : s ^ 2 * (‖act A (top ψ)‖ ^ 2 + ‖act A (bot ψ)‖ ^ 2) ≤ s ^ 2 * (‖top ψ‖ ^ 2 + ‖bot ψ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add e1 e2) (sq_nonneg s)
    have e5 : ((1 - s) ^ 2 + s ^ 2) * (‖top ψ‖ ^ 2 + ‖bot ψ‖ ^ 2) ≤ 1 * (‖top ψ‖ ^ 2 + ‖bot ψ‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    rw [add_mul, one_mul] at e5
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-! ### The eigenvalues of `A(s)` -/

/-- `A(s)` on the two parts of a vector. -/
theorem act_Amat (A : Op n) (s : ℝ) (u v : State n) :
    act (Amat A s) (tensor (ket (0 : Qubits 1)) u + tensor (ket 1) v) =
      tensor (ket 0) (((1 - s : ℝ) : ℂ) • u + (s : ℂ) • act A v) +
        tensor (ket 1) ((s : ℂ) • act A u - ((1 - s : ℝ) : ℂ) • v) := by
  rw [Amat, act_add, act_smul, act_smul, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, map_add, map_add, act_kron, act_kron, act_kron, act_kron, act_one,
    act_Z_ket0, act_Z_ket1, act_X_ket0, act_X_ket1]
  simp only [one_apply_eq_self, tensor_neg_left', ONEBITTELE.tensor_add_right,
    ONEBITTELE.tensor_sub_right, tensor_smul_right]
  module

/-- `A(s)(|0⟩c₀e + |1⟩c₁e) = μ(|0⟩c₀e + |1⟩c₁e)` for `Ae = λe` when the two scalar equations hold. -/
theorem Amat_eigvec {A : Op n} {l μ : ℝ} {e : State n} (he : act A e = (l : ℂ) • e) (s : ℝ) {c0 c1 : ℂ}
    (h0 : ((1 - s : ℝ) : ℂ) * c0 + (s : ℂ) * (l : ℂ) * c1 = μ * c0)
    (h1 : (s : ℂ) * (l : ℂ) * c0 - ((1 - s : ℝ) : ℂ) * c1 = μ * c1) :
    act (Amat A s) (tensor (ket (0 : Qubits 1)) (c0 • e) + tensor (ket 1) (c1 • e)) =
      (μ : ℂ) • (tensor (ket (0 : Qubits 1)) (c0 • e) + tensor (ket 1) (c1 • e)) := by
  have ht : ((1 - s : ℝ) : ℂ) • (c0 • e) + (s : ℂ) • act A (c1 • e) = ((μ : ℂ) * c0) • e := by
    rw [map_smul, he]
    simp only [smul_smul]
    rw [← add_smul, ← h0]
    congr 1
    ring
  have hb : (s : ℂ) • act A (c0 • e) - ((1 - s : ℝ) : ℂ) • (c1 • e) = ((μ : ℂ) * c1) • e := by
    rw [map_smul, he]
    simp only [smul_smul]
    rw [← sub_smul, ← h1]
    congr 1
    ring
  rw [act_Amat, ht, hb, smul_add, ← tensor_smul_right, ← tensor_smul_right, smul_smul, smul_smul]

/-- Every eigenvalue of `A(s)` is `±√((1 − s)² + (sλ)²)` for an eigenvalue `λ` of `A`. -/
theorem spectrum_Amat_sub {κ s : ℝ} {A : Op n} (hA : IsQLSPMatrix κ A) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (Amat A s)) :
    ∃ l ∈ spectrum ℝ A, μ ^ 2 = (1 - s) ^ 2 + (s * l) ^ 2 := by
  obtain ⟨ψ, hψ1, hψ⟩ := exists_eigvec_of_mem (Amat_isHermitian hA.2.1 s) hμ
  have hdec := decomp ψ
  rw [hdec, act_Amat, smul_add, ← tensor_smul_right, ← tensor_smul_right] at hψ
  obtain ⟨h1, h2⟩ := parts_eq hψ
  have hAv : (s : ℂ) • act A (bot ψ) = ((μ : ℂ) - ((1 - s : ℝ) : ℂ)) • top ψ := by
    rw [sub_smul, ← h1]
    abel
  have hAu : (s : ℂ) • act A (top ψ) = ((μ : ℂ) + ((1 - s : ℝ) : ℂ)) • bot ψ := by
    rw [add_smul, ← h2]
    abel
  have hAAu : ((s : ℂ) * s) • act A (act A (top ψ)) =
      (((μ : ℂ) + ((1 - s : ℝ) : ℂ)) * ((μ : ℂ) - ((1 - s : ℝ) : ℂ))) • top ψ := by
    rw [mul_smul, ← map_smul (act A) (s : ℂ) (act A (top ψ)), hAu, map_smul, smul_comm (s : ℂ), hAv, smul_smul]
  have hAAv : ((s : ℂ) * s) • act A (act A (bot ψ)) =
      (((μ : ℂ) + ((1 - s : ℝ) : ℂ)) * ((μ : ℂ) - ((1 - s : ℝ) : ℂ))) • bot ψ := by
    rw [mul_smul, ← map_smul (act A) (s : ℂ) (act A (bot ψ)), hAv, map_smul, smul_comm (s : ℂ), hAu,
      smul_smul, mul_comm ((μ : ℂ) - _)]
  have key : ∀ w : State n, w ≠ 0 →
      ((s : ℂ) * s) • act A (act A w) = (((μ : ℂ) + ((1 - s : ℝ) : ℂ)) * ((μ : ℂ) - ((1 - s : ℝ) : ℂ))) • w →
      ∃ l ∈ spectrum ℝ A, μ ^ 2 = (1 - s) ^ 2 + (s * l) ^ 2 := by
    intro w hw hAA
    obtain ⟨j, hj⟩ := exists_index_of_inner hA.2.1 hw
      (f := fun j => (s : ℂ) * s * ((hA.2.1.eigenvalues j : ℝ) : ℂ) ^ 2)
      (c := ((μ : ℂ) + ((1 - s : ℝ) : ℂ)) * ((μ : ℂ) - ((1 - s : ℝ) : ℂ))) fun j => by
        have e1 : ⟪(hA.2.1.eigenvectorBasis j : State n), ((s : ℂ) * s) • act A (act A w)⟫_ℂ =
            (s : ℂ) * s * ((hA.2.1.eigenvalues j : ℝ) : ℂ) ^ 2 * ⟪(hA.2.1.eigenvectorBasis j : State n), w⟫_ℂ := by
          rw [inner_smul_right, inner_eig_act, inner_eig_act]
          ring
        rw [sub_mul, ← e1, hAA, inner_smul_right, sub_self]
    refine ⟨hA.2.1.eigenvalues j, eigenvalues_mem_spectrum hA.2.1 j, ?_⟩
    have h : ((μ ^ 2 : ℝ) : ℂ) = (((1 - s) ^ 2 + (s * hA.2.1.eigenvalues j) ^ 2 : ℝ) : ℂ) := by
      push_cast at hj ⊢
      linear_combination (-1 : ℂ) * hj
    exact_mod_cast h
  by_cases hu : top ψ = 0
  · have hv : bot ψ ≠ 0 := by
      intro hv
      rw [hdec, hu, hv, tensor_zero_right, tensor_zero_right, add_zero, norm_zero] at hψ1
      exact zero_ne_one hψ1
    exact key _ hv hAAv
  · exact key _ hu hAAu

/-- Both `±√((1 − s)² + (sλ)²)` are eigenvalues of `A(s)` for an eigenvalue `λ` of `A`. -/
theorem mem_spectrum_Amat {κ s l μ : ℝ} {A : Op n} (hA : IsQLSPMatrix κ A) (hs : s ∈ Icc (0 : ℝ) 1)
    (hl : l ∈ spectrum ℝ A)
    (hμ : μ = Real.sqrt ((1 - s) ^ 2 + (s * l) ^ 2) ∨ μ = -Real.sqrt ((1 - s) ^ 2 + (s * l) ^ 2)) :
    μ ∈ spectrum ℝ (Amat A s) := by
  obtain ⟨e, he1, he⟩ := exists_eigvec_of_mem hA.2.1 hl
  have he0 : e ≠ 0 := b_ne_zero he1
  have hk : 0 < κ⁻¹ := inv_pos.2 (by linarith [hA.1])
  have hl0 : l ≠ 0 := by
    intro h0
    rcases hA.2.2 hl with h | h
    · rw [h0] at h
      linarith [h.2]
    · rw [h0] at h
      linarith [h.1]
  have hpos : 0 < (1 - s) ^ 2 + (s * l) ^ 2 := by
    rcases eq_or_ne s 0 with h | h
    · rw [h]
      norm_num
    · have : 0 < (s * l) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (mul_ne_zero h hl0)))
      linarith [sq_nonneg (1 - s)]
  have hr : 0 < Real.sqrt ((1 - s) ^ 2 + (s * l) ^ 2) := Real.sqrt_pos.2 hpos
  have hrr : Real.sqrt ((1 - s) ^ 2 + (s * l) ^ 2) ^ 2 = (1 - s) ^ 2 + (s * l) ^ 2 := Real.sq_sqrt hpos.le
  have hμ2 : μ ^ 2 = (1 - s) ^ 2 + (s * l) ^ 2 := by
    rcases hμ with h | h <;> rw [h]
    · exact hrr
    · rw [neg_sq, hrr]
  have hμc : (μ : ℂ) ^ 2 = (1 - (s : ℂ)) ^ 2 + ((s : ℂ) * (l : ℂ)) ^ 2 := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) hμ2
    push_cast at h
    exact h
  have ha : 0 ≤ 1 - s := by linarith [hs.2]
  have hM := Amat_isHermitian hA.2.1 s
  rcases hμ with hμr | hμr
  · have hc0 : ((μ + (1 - s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by rw [hμr]; linarith)
    exact mem_spectrum_of_eigvec hM (parts_ne_zero_left (smul_ne_zero hc0 he0))
      (Amat_eigvec he s (c0 := ((μ + (1 - s) : ℝ) : ℂ)) (c1 := ((s * l : ℝ) : ℂ))
        (by push_cast; linear_combination (-1 : ℂ) * hμc) (by push_cast; ring))
  · have hc1 : ((μ - (1 - s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by rw [hμr]; linarith)
    exact mem_spectrum_of_eigvec hM (parts_ne_zero_right (smul_ne_zero hc1 he0))
      (Amat_eigvec he s (c0 := ((s * l : ℝ) : ℂ)) (c1 := ((μ - (1 - s) : ℝ) : ℂ))
        (by push_cast; ring) (by push_cast; linear_combination (-1 : ℂ) * hμc))

/-- **`AFacts`**. -/
theorem aFacts : AFacts := by
  intro n κ s A hA hs
  have hκ0 : 0 < κ := by linarith [hA.1]
  have hsg : 0 < Real.sqrt (gapStar κ s) := Real.sqrt_pos.2 (gapStar_pos hκ0 s)
  refine ⟨Amat_isHermitian hA.2.1 s, Amat_sq A s, Amat_lower hA s, isUnit_of_ge hsg (Amat_lower hA s),
    norm_inv_le_of_ge hsg (Amat_lower hA s), ?_, norm_Amat_le hA hs⟩
  ext μ
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop]
  constructor
  · intro hμ
    obtain ⟨l, hl, h2⟩ := spectrum_Amat_sub hA hμ
    refine ⟨l, hl, sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩
    rw [Real.sq_sqrt (by positivity), h2]
  · rintro ⟨l, hl, hμ⟩
    exact mem_spectrum_Amat hA hs hl hμ

/-! ### The endpoints and the general family -/

theorem xs_zero (A : Op n) {b : State n} (hb : ‖b‖ = 1) : xs A b 0 = tensor ONEBITTELE.minus b := by
  have hA0 : Amat A 0 = kron (op1 PAULI.pauliZMat) (1 : Op n) := by simp [Amat]
  have hinv : (Amat A 0)⁻¹ = Amat A 0 := by
    rw [hA0]
    apply Matrix.inv_eq_left_inv
    rw [kron_mul_kron, ← op1_mul, Z_mul_Z, op1_one, one_mul, kron_one_one]
  have hact : act (Amat A 0)⁻¹ (bbar b) = tensor ONEBITTELE.minus b := by
    rw [hinv, hA0, bbar, act_kron, act_Z_plus, act_one]
    rfl
  rw [xs, QLSP.solState, hact, norm_tensor, norm_minus, hb, one_mul]
  simp

theorem xs_one {κ : ℝ} {A : Op n} (b : State n) (hA : IsQLSPMatrix κ A) :
    xs A b 1 = tensor ONEBITTELE.plus (solState A b) := by
  have hU : IsUnit A := QLSP.invertible n κ A hA
  have hA1 : Amat A 1 = kron (op1 pauliXMat) A := by simp [Amat]
  have hinv : (Amat A 1)⁻¹ = kron (op1 pauliXMat) A⁻¹ := by
    rw [hA1]
    apply Matrix.inv_eq_left_inv
    rw [kron_mul_kron, ← op1_mul, X_mul_X, op1_one,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).1 hU), kron_one_one]
  have hact : act (Amat A 1)⁻¹ (bbar b) = tensor ONEBITTELE.plus (act A⁻¹ b) := by
    rw [hinv, bbar, act_kron, act_X_plus]
  rw [xs, QLSP.solState, hact, norm_tensor, norm_plus, one_mul, QLSP.solState, ← tensor_smul_right]

/-- **`GeneralFamily`**. -/
theorem generalFamily : GeneralFamily := by
  intro n κ A b hA hb
  have hκ0 : 0 < κ := by linarith [hA.1]
  exact ⟨fun s hs => spectral_of (Amat_isHermitian hA.2.1 s) (gapStar_pos hκ0 s) (Amat_lower hA s)
      (norm_Amat_le hA hs) (norm_bbar hb),
    fun s _ ψ _ => Vsub_invariant (norm_bbar hb) (Amat_isHermitian hA.2.1 s) ψ, xs_zero A hb, xs_one b hA⟩

end

end QCertBench.SSOHAM
