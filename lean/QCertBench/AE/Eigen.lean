import QCertBench.AE.Joint
import QCertBench.AA.Main

/-!
# AE: the eigenvectors of `Q` (BHMT Eqs. (3)–(6)) and the degenerate cases

`Q` acts as ROT2's `iter` (AA's `act_iterProg`). For `0 < a < 1`, `g = |Ψ₁⟩/√a` and `b = |Ψ₀⟩/√(1−a)`
are unit vectors with `𝒜|0⟩ = sin θ_a g + cos θ_a b`, and ROT2's `Rotation` gives
`Qg = cos 2θ g − sin 2θ b`, `Qb = sin 2θ g + cos 2θ b`. So `g ± ıb` are eigenvectors with
eigenvalues `e^{±ı2θ}`. For `a = 0` and `a = 1`, ROT2's `Lemma1` gives `Q𝒜|0⟩ = ±𝒜|0⟩`.
-/

namespace QCertBench.AE

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {n : ℕ}

/-- `Q` is ROT2's `−R_ψ R_K`. -/
lemma act_iterOp {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2) :
    act (iterOp U χ) = ROT2.iter (AA.goodSub χ) (act U (ket 0)) := by
  rw [iterOp, ← AA.eval_iterProg]
  exact AA.act_iterProg hU χ

lemma iterOp_mem_unitaryGroup {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (χ : Qubits n → Fin 2) : iterOp U χ ∈ unitaryGroup (Qubits n) ℂ := by
  have hS : phaseOracle χ ∈ unitaryGroup (Qubits n) ℂ :=
    (AA.phaseFromBit_proof n χ).2.1
  have hR : AA.refl0 n ∈ unitaryGroup (Qubits n) ℂ := by
    rw [mem_unitaryGroup_iff, AA.refl0]
    have hP : (proj 0 : Op n) * proj 0 = proj 0 := by
      simp [proj, Matrix.single_mul_single_same]
    have hH : star (proj 0 : Op n) = proj 0 := by
      simp [proj, star_eq_conjTranspose, conjTranspose_single]
    rw [star_sub, star_one, star_smul, hH]
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h2, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hP,
      smul_smul]
    module
  have hUs : Uᴴ ∈ unitaryGroup (Qubits n) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have hprod : U * AA.refl0 n * Uᴴ * phaseOracle χ ∈ unitaryGroup (Qubits n) ℂ :=
    mul_mem (mul_mem (mul_mem hU hR) hUs) hS
  rw [iterOp, mem_unitaryGroup_iff, star_neg, neg_mul_neg]
  exact mem_unitaryGroup_iff.1 hprod

/-! ## The good and bad parts -/

section Parts

variable (χ : Qubits n → Fin 2) (ψ : State n)

/-- `‖Ψ₁‖² = a`. -/
lemma norm_good_sq : ‖ROT2.good (AA.goodSub χ) ψ‖ ^ 2 = AA.goodProb χ ψ := by
  rw [AA.goodProb_eq_succProb]
  rfl

/-- `‖Ψ₀‖² = 1 − a` for a unit vector. -/
lemma norm_bad_sq (hψ : ‖ψ‖ = 1) : ‖ROT2.bad (AA.goodSub χ) ψ‖ ^ 2 = 1 - AA.goodProb χ ψ := by
  have h := ROT2.norm_sq_eq (AA.goodSub χ) ψ
  rw [hψ, one_pow, ← AA.goodProb_eq_succProb] at h
  linarith

lemma goodProb_le_one (hψ : ‖ψ‖ = 1) : AA.goodProb χ ψ ≤ 1 := by
  have h := norm_bad_sq χ ψ hψ
  nlinarith [sq_nonneg ‖ROT2.bad (AA.goodSub χ) ψ‖]

end Parts

/-- The rotation on `g ± ıb`, for any operator acting on `g` and `b` as a rotation. -/
lemma rot_eigen {E : Type*} [AddCommGroup E] [Module ℂ E] (T : E →ₗ[ℂ] E) {g b : E} {c s : ℂ}
    (hg : T g = c • g - s • b) (hb : T b = s • g + c • b) :
    T (g + Complex.I • b) = (c + Complex.I * s) • (g + Complex.I • b) ∧
    T (g - Complex.I • b) = (c - Complex.I * s) • (g - Complex.I • b) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · rw [map_add, map_smul, hg, hb]
    have : (c + Complex.I * s) • (g + Complex.I • b) =
        (c + Complex.I * s) • g + (Complex.I * c + (Complex.I * Complex.I) * s) • b := by
      module
    rw [this, hI]
    module
  · rw [map_sub, map_smul, hg, hb]
    have : (c - Complex.I * s) • (g - Complex.I • b) =
        (c - Complex.I * s) • g - (Complex.I * c - (Complex.I * Complex.I) * s) • b := by
      module
    rw [this, hI]
    module

/-! ## `0 < a < 1` -/

section Plane

variable {U : Op n} {χ : Qubits n → Fin 2} {θ : ℝ}

/-- The data of Eqs. (3)–(6): the unit vectors `g`, `b` and `𝒜|0⟩ = sin θ g + cos θ b`. -/
structure PlaneData (U : Op n) (χ : Qubits n → Fin 2) (θ : ℝ) (g b : State n) : Prop where
  hg : g ∈ AA.goodSub χ
  hb : b ∈ (AA.goodSub χ)ᗮ
  hg1 : ‖g‖ = 1
  hb1 : ‖b‖ = 1
  hψ : act U (ket 0) = (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b
  hplus : eigenPlus χ (act U (ket 0)) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (g + Complex.I • b)
  hminus : eigenMinus χ (act U (ket 0)) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (g - Complex.I • b)

lemma exists_planeData (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (ha0 : 0 < AA.goodProb χ (act U (ket 0))) (ha1 : AA.goodProb χ (act U (ket 0)) < 1)
    (hθ : Real.sin θ ^ 2 = AA.goodProb χ (act U (ket 0))) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    ∃ g b, PlaneData U χ θ g b := by
  set ψ := act U (ket 0) with hψdef
  set a := AA.goodProb χ ψ with ha
  have hψ1 : ‖ψ‖ = 1 := AA.norm_act_ket_zero hU
  have hsin : Real.sin θ = Real.sqrt a := by
    rw [← hθ, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]))]
  have hcos : Real.cos θ = Real.sqrt (1 - a) := by
    have h1 : Real.cos θ ^ 2 = 1 - a := by
      have := Real.sin_sq_add_cos_sq θ
      linarith
    rw [← h1, Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩)]
  have hsa : (0 : ℝ) < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hca : (0 : ℝ) < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hsaC : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsa.ne'
  have hcaC : ((Real.sqrt (1 - a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hca.ne'
  have hng : ‖ROT2.good (AA.goodSub χ) ψ‖ = Real.sqrt a := by
    have h1 : ‖ROT2.good (AA.goodSub χ) ψ‖ ^ 2 = a := norm_good_sq χ ψ
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hnb : ‖ROT2.bad (AA.goodSub χ) ψ‖ = Real.sqrt (1 - a) := by
    have h1 : ‖ROT2.bad (AA.goodSub χ) ψ‖ ^ 2 = 1 - a := norm_bad_sq χ ψ hψ1
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨((Real.sqrt a : ℝ) : ℂ)⁻¹ • ROT2.good (AA.goodSub χ) ψ,
    ((Real.sqrt (1 - a) : ℝ) : ℂ)⁻¹ • ROT2.bad (AA.goodSub χ) ψ, ?_⟩
  refine ⟨Submodule.smul_mem _ _ (ROT2.good_mem _ _), Submodule.smul_mem _ _ (ROT2.bad_mem _ _),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, hng, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsa,
      inv_mul_cancel₀ hsa.ne']
  · rw [norm_smul, hnb, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hca,
      inv_mul_cancel₀ hca.ne']
  · rw [hsin, hcos, smul_smul, smul_smul, mul_inv_cancel₀ hsaC, mul_inv_cancel₀ hcaC, one_smul,
      one_smul]
    exact (ROT2.good_add_bad _ _).symm
  · rw [eigenPlus, ← ha, smul_smul Complex.I, div_eq_mul_inv]
  · rw [eigenMinus, ← ha, smul_smul Complex.I, div_eq_mul_inv]

variable {g b : State n}

lemma PlaneData.iter_g (h : PlaneData U χ θ g b) :
    ROT2.iter (AA.goodSub χ) (act U (ket 0)) g =
      (Real.cos (2 * θ) : ℂ) • g - (Real.sin (2 * θ) : ℂ) • b := by
  have hrot : ROT2.iter (AA.goodSub χ) (act U (ket 0))
      (((Real.sin (Real.pi / 2) : ℝ) : ℂ) • g + ((Real.cos (Real.pi / 2) : ℝ) : ℂ) • b) =
      ((Real.sin (Real.pi / 2 + 2 * θ) : ℝ) : ℂ) • g +
        ((Real.cos (Real.pi / 2 + 2 * θ) : ℝ) : ℂ) • b :=
    (ROT2.rotation_proof ℂ (State n) (AA.goodSub χ) g b (act U (ket 0)) θ h.hg h.hb
      h.hg1 h.hb1 h.hψ).1 (Real.pi / 2)
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Complex.ofReal_one, Complex.ofReal_zero,
    one_smul, zero_smul, add_zero] at hrot
  rw [hrot, add_comm (Real.pi / 2), Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
    Complex.ofReal_neg, neg_smul, sub_eq_add_neg]

lemma PlaneData.iter_b (h : PlaneData U χ θ g b) :
    ROT2.iter (AA.goodSub χ) (act U (ket 0)) b =
      (Real.sin (2 * θ) : ℂ) • g + (Real.cos (2 * θ) : ℂ) • b := by
  have hrot : ROT2.iter (AA.goodSub χ) (act U (ket 0))
      (((Real.sin 0 : ℝ) : ℂ) • g + ((Real.cos 0 : ℝ) : ℂ) • b) =
      ((Real.sin (0 + 2 * θ) : ℝ) : ℂ) • g + ((Real.cos (0 + 2 * θ) : ℝ) : ℂ) • b :=
    (ROT2.rotation_proof ℂ (State n) (AA.goodSub χ) g b (act U (ket 0)) θ h.hg h.hb
      h.hg1 h.hb1 h.hψ).1 0
  simp only [Real.sin_zero, Real.cos_zero, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
    zero_smul, zero_add] at hrot
  exact hrot

lemma exp_two_mul_I (θ : ℝ) :
    Complex.exp (Complex.I * (2 * θ : ℝ)) =
      (Real.cos (2 * θ) : ℂ) + Complex.I * (Real.sin (2 * θ) : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm Complex.I]

lemma exp_neg_two_mul_I (θ : ℝ) :
    Complex.exp (-Complex.I * (2 * θ : ℝ)) =
      (Real.cos (2 * θ) : ℂ) - Complex.I * (Real.sin (2 * θ) : ℂ) := by
  have h : -Complex.I * ((2 * θ : ℝ) : ℂ) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

lemma PlaneData.eigen_plus (hU : U ∈ unitaryGroup (Qubits n) ℂ) (h : PlaneData U χ θ g b) :
    act (iterOp U χ) (eigenPlus χ (act U (ket 0))) =
      Complex.exp (Complex.I * (2 * θ : ℝ)) • eigenPlus χ (act U (ket 0)) := by
  rw [h.hplus, act_iterOp hU, map_smul, smul_comm, exp_two_mul_I]
  congr 1
  exact (rot_eigen (ROT2.iter (AA.goodSub χ) (act U (ket 0))).toLinearMap h.iter_g h.iter_b).1

lemma PlaneData.eigen_minus (hU : U ∈ unitaryGroup (Qubits n) ℂ) (h : PlaneData U χ θ g b) :
    act (iterOp U χ) (eigenMinus χ (act U (ket 0))) =
      Complex.exp (-Complex.I * (2 * θ : ℝ)) • eigenMinus χ (act U (ket 0)) := by
  rw [h.hminus, act_iterOp hU, map_smul, smul_comm, exp_neg_two_mul_I]
  congr 1
  exact (rot_eigen (ROT2.iter (AA.goodSub χ) (act U (ket 0))).toLinearMap h.iter_g h.iter_b).2

lemma PlaneData.inner_gb (h : PlaneData U χ θ g b) : ⟪g, b⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal _ _).1 h.hb _ h.hg

lemma sqrt_two_sq_C : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma PlaneData.norm_plus (h : PlaneData U χ θ g b) : ‖eigenPlus χ (act U (ket 0))‖ = 1 := by
  have hs : ‖g + Complex.I • b‖ ^ 2 = 2 := by
    have := norm_comb_sq h.hg1 h.hb1 h.inner_gb 1 Complex.I
    rw [one_smul] at this
    rw [this]
    norm_num
  have h2 : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ = (Real.sqrt 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hn : ‖g + Complex.I • b‖ = Real.sqrt 2 := by
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  rw [h.hplus, norm_smul, h2, hn, inv_mul_cancel₀ (by positivity)]

lemma PlaneData.norm_minus (h : PlaneData U χ θ g b) : ‖eigenMinus χ (act U (ket 0))‖ = 1 := by
  have hs : ‖g - Complex.I • b‖ ^ 2 = 2 := by
    have := norm_comb_sq h.hg1 h.hb1 h.inner_gb 1 (-Complex.I)
    rw [one_smul, neg_smul, ← sub_eq_add_neg] at this
    rw [this]
    norm_num
  have h2 : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ = (Real.sqrt 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hn : ‖g - Complex.I • b‖ = Real.sqrt 2 := by
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  rw [h.hminus, norm_smul, h2, hn, inv_mul_cancel₀ (by positivity)]

lemma PlaneData.inner_plus_minus (h : PlaneData U χ θ g b) :
    ⟪eigenPlus χ (act U (ket 0)), eigenMinus χ (act U (ket 0))⟫_ℂ = 0 := by
  have hgb := h.inner_gb
  have hbg : ⟪b, g⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hgb, map_zero]
  have hgg : ⟪g, g⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, h.hg1]
    simp
  have hbb : ⟪b, b⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, h.hb1]
    simp
  have hin : ⟪g + Complex.I • b, g - Complex.I • b⟫_ℂ = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
      inner_smul_left, inner_smul_right, hgb, hbg, hgg, hbb, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h.hplus, h.hminus, inner_smul_left, inner_smul_right, hin, mul_zero, mul_zero]

/-- BHMT Eq. (6). -/
lemma PlaneData.eq6 (h : PlaneData U χ θ g b) :
    act U (ket 0) = (-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) •
      (Complex.exp (Complex.I * (θ : ℝ)) • eigenPlus χ (act U (ket 0)) -
        Complex.exp (-Complex.I * (θ : ℝ)) • eigenMinus χ (act U (ket 0))) := by
  have hE : Complex.exp (Complex.I * (θ : ℝ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm Complex.I]
  have hE' : Complex.exp (-Complex.I * (θ : ℝ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    have h1 : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  rw [h.hplus, h.hminus, hE, hE']
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hr
  have hrr : r * r = 1 / 2 := sqrt_two_sq_C
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  set c : ℂ := (Real.cos θ : ℂ)
  set s : ℂ := (Real.sin θ : ℂ)
  have key : (-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) •
      ((c + Complex.I * s) • r • (g + Complex.I • b) -
        (c - Complex.I * s) • r • (g - Complex.I • b)) =
      (-(Complex.I * Complex.I) * (2 * (r * r)) * s) • g +
        (-(Complex.I * Complex.I) * (2 * (r * r)) * c) • b := by
    rw [div_eq_mul_inv, ← hr]
    module
  rw [key, hI, hrr, h.hψ]
  congr 1 <;> congr 1 <;> ring

end Plane

theorem eigenphases : Eigenphases := by
  intro n U χ hU ha0 ha1 θ hθ hθ0 hθ1
  obtain ⟨g, b, h⟩ := exists_planeData hU ha0 ha1 hθ hθ0 hθ1
  exact ⟨h.norm_plus, h.norm_minus, h.inner_plus_minus, h.eigen_plus hU, h.eigen_minus hU, h.eq6⟩

/-! ## `a = 0` and `a = 1` -/

section Degenerate

variable {U : Op n} {χ : Qubits n → Fin 2}

lemma iter_eq_of_goodProb_zero (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (ha : AA.goodProb χ (act U (ket 0)) = 0) :
    act (iterOp U χ) (act U (ket 0)) = act U (ket 0) := by
  have hψ1 := AA.norm_act_ket_zero hU
  have hgood : ROT2.good (AA.goodSub χ) (act U (ket 0)) = 0 := by
    have := norm_good_sq χ (act U (ket 0))
    rw [ha] at this
    exact norm_eq_zero.1 (by simpa using this)
  have hbad : ROT2.bad (AA.goodSub χ) (act U (ket 0)) = act U (ket 0) := by
    have := ROT2.good_add_bad (AA.goodSub χ) (act U (ket 0))
    rwa [hgood, zero_add] at this
  have hs : ROT2.succProb (AA.goodSub χ) (act U (ket 0)) = 0 := by
    rw [← AA.goodProb_eq_succProb, ha]
  have h1 := (ROT2.lemma1_proof ℂ (State n) (AA.goodSub χ) (act U (ket 0)) hψ1).2
  rw [hbad, hgood, hs] at h1
  rw [act_iterOp hU, h1]
  simp

lemma iter_eq_of_goodProb_one (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (ha : AA.goodProb χ (act U (ket 0)) = 1) :
    act (iterOp U χ) (act U (ket 0)) = -act U (ket 0) := by
  have hψ1 := AA.norm_act_ket_zero hU
  have hbad : ROT2.bad (AA.goodSub χ) (act U (ket 0)) = 0 := by
    have := norm_bad_sq χ (act U (ket 0)) hψ1
    rw [ha, sub_self] at this
    exact norm_eq_zero.1 (by simpa using this)
  have hgood : ROT2.good (AA.goodSub χ) (act U (ket 0)) = act U (ket 0) := by
    have := ROT2.good_add_bad (AA.goodSub χ) (act U (ket 0))
    rwa [hbad, add_zero] at this
  have hs : ROT2.succProb (AA.goodSub χ) (act U (ket 0)) = 1 := by
    rw [← AA.goodProb_eq_succProb, ha]
  have h1 := (ROT2.lemma1_proof ℂ (State n) (AA.goodSub χ) (act U (ket 0)) hψ1).1
  rw [hbad, hgood, hs] at h1
  rw [act_iterOp hU, h1]
  norm_num

end Degenerate

end

end QCertBench.AE
