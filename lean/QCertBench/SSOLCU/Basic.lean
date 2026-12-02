import QCertBench.SSOLCU.Statement
import QCertBench.SSOHAM.Main
import QCertBench.KICKBACK.Basic
import QCertBench.HAMSIM.Decomp

/-!
# SSOLCU: basic lemmas

Inner products of tensors and kets, the vectors of (37)–(38), the projector `P`, `e^{iπQ}` and the
exponential of `X ⊗ P`, linearity of `kron`, and `unassoc`.
-/

namespace QCertBench.SSOLCU

open Matrix QCertBench.CIRCUIT
open QCertBench.DENSITY (kron kron_apply kron_mul_kron kron_conjTranspose kron_one_one)
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {m k n : ℕ}

/-! ## Kets and tensors -/

lemma inner_tensor (u u' : State m) (v v' : State k) :
    ⟪tensor u v, tensor u' v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m k).symm _ _ fun z => ?_
  rw [tensor_apply, tensor_apply, Fin.appendEquiv_symm_apply]
  simp only [RCLike.inner_apply, map_mul]
  ring

lemma inner_ket_ket (x y : Qubits m) : ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  rw [AA.inner_ket_left, ket_apply]

lemma inner_ket0_qb (u v : ℂ) : ⟪(ket 0 : State 1), qb u v⟫_ℂ = u := by
  rw [qb, inner_add_right, inner_smul_right, inner_smul_right, inner_ket_ket, inner_ket_ket]
  simp [show (0 : Qubits 1) ≠ 1 from fun h => by simpa using congrFun h 0]

lemma inner_qb_ket0 (u v : ℂ) : ⟪qb u v, (ket 0 : State 1)⟫_ℂ = conj u := by
  rw [← inner_conj_symm, inner_ket0_qb]

lemma inner_qb_qb (u v u' v' : ℂ) : ⟪qb u v, qb u' v'⟫_ℂ = conj u * u' + conj v * v' := by
  have h01 : (0 : Qubits 1) ≠ 1 := fun h => by simpa using congrFun h 0
  simp only [qb, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_ket_ket,
    h01, h01.symm, ite_true, ite_false]
  ring

lemma tensor_sum_right' {ι : Type*} (s : Finset ι) (u : State m) (f : ι → State k) :
    tensor u (∑ i ∈ s, f i) = ∑ i ∈ s, tensor u (f i) :=
  map_sum (KICKBACK.tensorRight u) f s

lemma tensor_sum_left' {ι : Type*} (s : Finset ι) (f : ι → State m) (v : State k) :
    tensor (∑ i ∈ s, f i) v = ∑ i ∈ s, tensor (f i) v :=
  KICKBACK.tensor_sum_left s f v

/-- `⟨∑_{i∈F} |i⟩a_i, ∑_{i∈F'} |i⟩b_i⟩ = ∑_{i∈F∩F'} ⟨a_i, b_i⟩`. -/
lemma inner_sum_tensor_ket (F F' : Finset (Qubits m)) (a b : Qubits m → State k) :
    ⟪∑ i ∈ F, tensor (ket i) (a i), ∑ i ∈ F', tensor (ket i) (b i)⟫_ℂ = ∑ i ∈ F ∩ F', ⟪a i, b i⟫_ℂ := by
  rw [sum_inner, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  simp_rw [inner_tensor, inner_ket_ket, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]

/-- `(z^{1/2})² = z`. -/
lemma csqrt_sq (z : ℂ) : csqrt z ^ 2 = z := by
  rw [csqrt, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow z two_ne_zero

lemma norm_csqrt_sq (z : ℂ) : ‖csqrt z‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, csqrt_sq]

lemma norm_gX_sq (z : ℂ) : ‖gX z‖ ^ 2 = ‖z‖ := by
  rw [gX, norm_star, norm_csqrt_sq]

lemma norm_gPrinted_sq (z : ℂ) : ‖gPrinted z‖ ^ 2 = ‖z‖ := by
  rw [gPrinted, norm_csqrt_sq, norm_star]

/-- `((d + 1)^{−1/2})² (d + 1) = 1`. -/
lemma nrm_sq_mul (d : ℕ) : (starRingEnd ℂ) (nrm d) * nrm d * ((d + 1 : ℕ) : ℂ) = 1 := by
  have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hne : (Real.sqrt ((d : ℝ) + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
  have hc : ((d + 1 : ℕ) : ℂ) = (Real.sqrt ((d : ℝ) + 1) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    push_cast
    ring
  rw [nrm, Complex.conj_ofReal, hc]
  push_cast
  field_simp

lemma append_zero : Fin.append (0 : Qubits m) (0 : Qubits k) = 0 := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp

lemma ket_zero_split : (ket 0 : State (m + k)) = tensor (ket 0 : State m) (ket 0 : State k) := by
  rw [tensor_ket, append_zero]

/-- A matrix entry as an inner product. -/
lemma entry_eq_inner (M : Op m) (x y : Qubits m) : M x y = ⟪ket x, act M (ket y)⟫_ℂ :=
  (QEVT.inner_ket_act M x y).symm

lemma inner_act_adj (M : Op m) (u v : State m) : ⟪u, act Mᴴ v⟫_ℂ = ⟪act M u, v⟫_ℂ := by
  rw [← star_act, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-! ## `kron` -/

lemma kron_add_left (A A' : Op m) (B : Op k) : kron (A + A') B = kron A B + kron A' B := by
  refine DENSITY.op_ext_append fun x x' y y' => ?_
  simp only [kron_apply, Matrix.add_apply]
  ring

lemma kron_add_right (A : Op m) (B B' : Op k) : kron A (B + B') = kron A B + kron A B' := by
  refine DENSITY.op_ext_append fun x x' y y' => ?_
  simp only [kron_apply, Matrix.add_apply]
  ring

lemma kron_sub_left (A A' : Op m) (B : Op k) : kron (A - A') B = kron A B - kron A' B := by
  refine DENSITY.op_ext_append fun x x' y y' => ?_
  simp only [kron_apply, Matrix.sub_apply]
  ring

lemma kron_sub_right (A : Op m) (B B' : Op k) : kron A (B - B') = kron A B - kron A B' := by
  refine DENSITY.op_ext_append fun x x' y y' => ?_
  simp only [kron_apply, Matrix.sub_apply]
  ring

lemma kron_smul_left (c : ℂ) (A : Op m) (B : Op k) : kron (c • A) B = c • kron A B := by
  refine DENSITY.op_ext_append fun x x' y y' => ?_
  simp only [kron_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma kron_smul_right (c : ℂ) (A : Op m) (B : Op k) : kron A (c • B) = c • kron A B := by
  refine DENSITY.op_ext_append fun x x' y y' => ?_
  simp only [kron_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma kron_zero_right (A : Op m) : kron A (0 : Op k) = 0 := by
  simp [kron]

lemma kron_isHermitian {A : Op m} {B : Op k} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (kron A B).IsHermitian := by
  rw [IsHermitian, kron_conjTranspose, hA.eq, hB.eq]

lemma kron_mem_unitaryGroup {A : Op m} {B : Op k} (hA : IsU A) (hB : IsU B) : IsU (kron A B) := by
  rw [IsU, mem_unitaryGroup_iff, star_eq_conjTranspose, kron_conjTranspose, kron_mul_kron]
  rw [IsU, mem_unitaryGroup_iff, star_eq_conjTranspose] at hA hB
  rw [hA, hB, kron_one_one]

lemma act_kron_tensor (A : Op m) (B : Op k) (u : State m) (v : State k) :
    act (kron A B) (tensor u v) = tensor (act A u) (act B v) :=
  LTQLSP.act_kron A B u v

/-! ## `P`, `Pl` and `e^{iπQ}` -/

lemma proj_mul_self (a : Qubits m) : proj a * proj a = proj a := by
  simp [proj, Matrix.single_mul_single_same]

lemma proj_isHermitian (a : Qubits m) : (proj a).IsHermitian := by
  ext x y
  simp only [proj, conjTranspose_apply, Matrix.single_apply]
  by_cases h1 : a = x <;> by_cases h2 : a = y <;> simp [h1, h2, eq_comm]

lemma P_mul_self : P n * P n = P n := proj_mul_self 0

lemma Pl_mul_self : Pl n * Pl n = Pl n := by
  rw [Pl, kron_mul_kron, one_mul, P_mul_self]

lemma Pl_isHermitian : (Pl n).IsHermitian :=
  kron_isHermitian isHermitian_one (proj_isHermitian 0)

/-- `e^{X} = 1 − Q + e^{Y} Q` for `X = YQ`, `Y` commuting with a projector `Q`. -/
theorem exp_mul_proj {ι : Type*} [Fintype ι] [DecidableEq ι] (Y Q : Matrix ι ι ℂ) (hQ : Q * Q = Q)
    (hYQ : Y * Q = Q * Y) : NormedSpace.exp (Y * Q) = 1 - Q + NormedSpace.exp Y * Q := by
  have hpow : ∀ j : ℕ, (Y * Q) ^ (j + 1) = Y ^ (j + 1) * Q := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, pow_succ Y (j + 1), mul_assoc, mul_assoc, ← mul_assoc Q Y Q, ← hYQ,
        mul_assoc, hQ, ← mul_assoc]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Y).mul_right Q
  have h2 : HasSum (fun j : ℕ => if j = 0 then (1 - Q : Matrix ι ι ℂ) else 0) (1 - Q) :=
    hasSum_ite_eq 0 _
  have h3 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Y * Q)
  refine h3.unique ?_
  convert h2.add h1 using 1
  · funext j
    rcases j with _ | j
    · simp
    · simp [hpow j]

theorem expPiProj : ExpPiProj := by
  intro k Q hQ
  have hY : ((Complex.I * (Real.pi : ℂ)) • (1 : Op k)) * Q = (Complex.I * (Real.pi : ℂ)) • Q := by
    rw [smul_mul_assoc, one_mul]
  have h := exp_mul_proj ((Complex.I * (Real.pi : ℂ)) • (1 : Op k)) Q hQ
    (by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  rw [hY] at h
  have he : NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • (1 : Op k)) = (-1 : ℂ) • (1 : Op k) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm, mul_comm,
      ← Complex.exp_eq_exp_ℂ, Complex.exp_pi_mul_I, Algebra.algebraMap_eq_smul_one]
  rw [ePi, h, he, smul_mul_assoc, one_mul, two_smul, neg_one_smul]
  abel

end

end QCertBench.SSOLCU
