import QCertBench.CASQLSP.Split
import QCertBench.QLSP.Basic
import QCertBench.AA.Reflect0

/-!
# CASQLSP: the spectral gap of `H(s)` (CAS22 (112), (118), (125)–(126), cited there from [14], [15])

`norm_Atil_sq`: `‖Ãw‖² ≥ ((cos²φ + sin²φ/κ²)/2)‖w‖²` when `‖A⁻¹‖ ≤ κ`: the cross terms of
`(cos φ σ_z + sin φ 𝐀)²` cancel because `σ_z` anticommutes with `𝐀`, and `‖Av‖, ‖A†v‖ ≥ ‖v‖/κ`.

`gap_Htil`: every eigenvalue `μ ≠ 0` of `Htil` has `μ² ≥ (cos²φ + sin²φ/κ²)/2`: on the eigenvector,
`QÃ v₀ = μ v₁` and `ÃQ v₁ = μ v₀` give `Qv₁ = v₁` and `μ²‖v₁‖² = ‖Ãv₁‖²` (the argument of CAS22
(125), "the gap … is lower bounded by the minimum eigenvalue of `A²(f(s))`").
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT
open QCertBench.QSP (anc act_anc_tensor anc_mul anc_one)
open QCertBench.AA (act_mul_apply)
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

variable {n : ℕ}

lemma k0 : (ket ![0] : State 1) = ket ![0] := rfl

/-- `Ã` on `|0⟩w₀ + |1⟩w₁`. -/
lemma act_Atil (φ : ℝ) (A : Op n) (w0 w1 : State n) :
    act (Atil φ A) (tensor (ket ![0]) w0 + tensor (ket ![1]) w1) =
      cs • (tensor (ket ![0]) ((Real.cos φ : ℂ) • w0 + (Real.sin φ : ℂ) • act Aᴴ w1) +
        tensor (ket ![1]) ((Real.sin φ : ℂ) • act A w0 - (Real.cos φ : ℂ) • w1)) := by
  simp only [Atil, map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    act_smul, act_add, act_anc_ket, act_one, ContinuousLinearMap.one_apply]
  simp only [Zm, E01, E10, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_fin_const, zero_smul, one_smul, add_zero, zero_add, neg_smul, tensor_add_r,
    tensor_sub_r, tensor_smul_right, smul_add, smul_sub, map_smul]
  module

lemma cs_norm_sq : ‖cs‖ ^ 2 = 1 / 2 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

lemma inner_act (M : Op n) (v w : State n) : ⟪act M v, w⟫_ℂ = ⟪v, act Mᴴ w⟫_ℂ :=
  inner_av M v w

lemma norm_act_le (M : Op n) (v : State n) : ‖act M v‖ ≤ ‖M‖ * ‖v‖ :=
  norm_av_le M v

/-- `‖v‖ ≤ κ‖Av‖` from `‖A⁻¹‖ ≤ κ`. -/
lemma norm_le_of_inv {A : Op n} (hA : IsUnit A) {κ : ℝ} (hκ : ‖A⁻¹‖ ≤ κ) (v : State n) :
    ‖v‖ ≤ κ * ‖act A v‖ := by
  calc ‖v‖ = ‖act A⁻¹ (act A v)‖ := by rw [QLSP.act_inv_act hA]
    _ ≤ ‖A⁻¹‖ * ‖act A v‖ := norm_act_le _ _
    _ ≤ κ * ‖act A v‖ := mul_le_mul_of_nonneg_right hκ (norm_nonneg _)

/-- The same for `A†`. -/
lemma norm_le_of_inv_ct {A : Op n} (hA : IsUnit A) {κ : ℝ} (hκ : ‖A⁻¹‖ ≤ κ) (v : State n) :
    ‖v‖ ≤ κ * ‖act Aᴴ v‖ := by
  have hu : IsUnit Aᴴ := by
    rw [← star_eq_conjTranspose]; exact hA.star
  have hκ' : ‖(Aᴴ)⁻¹‖ ≤ κ := by
    rw [← Matrix.conjTranspose_nonsing_inv, l2_opNorm_conjTranspose]; exact hκ
  exact norm_le_of_inv hu hκ' v

lemma re_inner_smul (a b : ℝ) (x y : State n) :
    RCLike.re ⟪(a : ℂ) • x, (b : ℂ) • y⟫_ℂ = a * b * RCLike.re ⟪x, y⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring

lemma norm_smul_real_sq (a : ℝ) (x : State n) : ‖(a : ℂ) • x‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

/-- **`‖Ãw‖² ≥ ((cos²φ + sin²φ/κ²)/2)‖w‖²`.** -/
theorem norm_Atil_sq (φ : ℝ) {A : Op n} (hA : IsUnit A) {κ : ℝ} (hκ0 : 0 < κ) (hκ : ‖A⁻¹‖ ≤ κ)
    (w : State (1 + n)) :
    (Real.cos φ ^ 2 + Real.sin φ ^ 2 / κ ^ 2) / 2 * ‖w‖ ^ 2 ≤ ‖act (Atil φ A) w‖ ^ 2 := by
  rw [split_eq w, act_Atil, norm_smul, mul_pow, cs_norm_sq, norm_split_sq, norm_split_sq]
  set c := Real.cos φ
  set s := Real.sin φ
  set w0 := cmp 0 w
  set w1 := cmp 1 w
  have e1 := norm_add_sq (𝕜 := ℂ) ((c : ℂ) • w0) ((s : ℂ) • act Aᴴ w1)
  have e2 := norm_sub_sq (𝕜 := ℂ) ((s : ℂ) • act A w0) ((c : ℂ) • w1)
  rw [re_inner_smul, norm_smul_real_sq, norm_smul_real_sq] at e1
  rw [re_inner_smul, norm_smul_real_sq, norm_smul_real_sq, inner_act] at e2
  rw [e1, e2]
  have h0 := norm_le_of_inv hA hκ w0
  have h1 := norm_le_of_inv_ct hA hκ w1
  have hκ2 : 0 < κ ^ 2 := by positivity
  have k0 : ‖w0‖ ^ 2 ≤ κ ^ 2 * ‖act A w0‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h0 2; rwa [mul_pow] at this
  have k1 : ‖w1‖ ^ 2 ≤ κ ^ 2 * ‖act Aᴴ w1‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2; rwa [mul_pow] at this
  have s2 : 0 ≤ s ^ 2 := sq_nonneg s
  have q0 : s ^ 2 / κ ^ 2 * ‖w0‖ ^ 2 ≤ s ^ 2 * ‖act A w0‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ2]; nlinarith
  have q1 : s ^ 2 / κ ^ 2 * ‖w1‖ ^ 2 ≤ s ^ 2 * ‖act Aᴴ w1‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ2]; nlinarith
  nlinarith [q0, q1]

/-! ## `H̃` on `|0⟩v₀ + |1⟩v₁` -/

lemma act_Htil (φ : ℝ) (A P : Op n) (v0 v1 : State (1 + n)) :
    act (Htil φ A P) (tensor (ket ![0]) v0 + tensor (ket ![1]) v1) =
      tensor (ket ![0]) (act (Atil φ A * Qb P) v1) + tensor (ket ![1]) (act (Qb P * Atil φ A) v0) := by
  simp only [Htil, act_add, _root_.add_apply, map_add, act_anc_ket]
  simp only [E01, E10, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const, zero_smul,
    one_smul, add_zero, zero_add]
  abel

lemma Qb_ct {P : Op n} (hP : Pᴴ = P) : (Qb P)ᴴ = Qb P := by
  rw [Qb, conjTranspose_sub, conjTranspose_one, anc_conjTranspose, P1_ct, hP]

lemma Qb_sq {P : Op n} (hP : P * P = P) : Qb P * Qb P = Qb P := by
  rw [Qb, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, anc_mul, P1_mul_P1, hP]; abel

lemma Atil_ct (φ : ℝ) (A : Op n) : (Atil φ A)ᴴ = Atil φ A := by
  simp only [Atil, conjTranspose_smul, conjTranspose_add, anc_conjTranspose, Zm_ct, E01_ct, E10_ct,
    conjTranspose_one, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, map_inv₀]
  rw [add_comm (anc E10 A)]

/-- **The gap of `H̃`**: every eigenvalue `μ ≠ 0` has `μ² ≥ (cos²φ + sin²φ/κ²)/2`. -/
theorem gap_Htil (φ : ℝ) {A P : Op n} (hA : IsUnit A) {κ : ℝ} (hκ0 : 0 < κ) (hκ : ‖A⁻¹‖ ≤ κ)
    (hP : P * P = P) (hPh : Pᴴ = P) {μ : ℝ} (hμ : μ ≠ 0) {v : State (1 + (1 + n))} (hv : v ≠ 0)
    (h : act (Htil φ A P) v = (μ : ℂ) • v) :
    (Real.cos φ ^ 2 + Real.sin φ ^ 2 / κ ^ 2) / 2 ≤ μ ^ 2 := by
  have hsplit := split_eq v
  obtain ⟨v0, hv0e⟩ : ∃ x, x = cmp 0 v := ⟨_, rfl⟩
  obtain ⟨v1, hv1e⟩ : ∃ x, x = cmp 1 v := ⟨_, rfl⟩
  rw [← hv0e, ← hv1e] at hsplit
  rw [hsplit, act_Htil, smul_add, ← tensor_smul_right, ← tensor_smul_right] at h
  have c0 := congrArg (cmp 0) h
  have c1 := congrArg (cmp 1) h
  simp only [cmp_add, cmp_tensor, if_pos, if_neg, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, add_zero, zero_add, if_true, if_false] at c0 c1
  -- c0 : act (Ã Q) v1 = μ v0, c1 : act (Q Ã) v0 = μ v1
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have hQv1 : act (Qb P) v1 = v1 := by
    have : v1 = (μ : ℂ)⁻¹ • act (Qb P * Atil φ A) v0 := by
      rw [c1, smul_smul, inv_mul_cancel₀ hμc, one_smul]
    rw [this, map_smul, ← act_mul_apply, ← mul_assoc, Qb_sq hP]
  have hmain : (μ : ℂ) ^ 2 • v1 = act (Qb P) (act (Atil φ A) (act (Atil φ A) v1)) := by
    calc (μ : ℂ) ^ 2 • v1 = (μ : ℂ) • ((μ : ℂ) • v1) := by rw [smul_smul, sq]
      _ = (μ : ℂ) • act (Qb P * Atil φ A) v0 := by rw [c1]
      _ = act (Qb P * Atil φ A) ((μ : ℂ) • v0) := by rw [map_smul]
      _ = act (Qb P * Atil φ A) (act (Atil φ A * Qb P) v1) := by rw [c0]
      _ = act (Qb P) (act (Atil φ A) (act (Atil φ A) v1)) := by
          rw [act_mul_apply, act_mul_apply, hQv1]
  have hinner : (μ : ℂ) ^ 2 * ⟪v1, v1⟫_ℂ = ⟪act (Atil φ A) v1, act (Atil φ A) v1⟫_ℂ := by
    have hQsym : ∀ x, ⟪v1, act (Qb P) x⟫_ℂ = ⟪act (Qb P) v1, x⟫_ℂ := fun x => by
      rw [inner_act, Qb_ct hPh]
    have hAsym : ∀ x, ⟪v1, act (Atil φ A) x⟫_ℂ = ⟪act (Atil φ A) v1, x⟫_ℂ := fun x => by
      rw [inner_act, Atil_ct]
    rw [← inner_smul_right, hmain, hQsym, hQv1, hAsym]
  have hnorm : μ ^ 2 * ‖v1‖ ^ 2 = ‖act (Atil φ A) v1‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    apply Complex.ofReal_injective
    push_cast
    exact hinner
  have hlow := norm_Atil_sq φ hA hκ0 hκ v1
  by_cases hv1 : v1 = 0
  · exfalso
    have : (μ : ℂ) • v0 = 0 := by rw [← c0, hv1, map_zero]
    have hv0 : v0 = 0 := (smul_eq_zero.1 this).resolve_left hμc
    apply hv
    rw [hsplit, hv0, hv1, tensor_zero_r, tensor_zero_r, add_zero]
  · have hpos : 0 < ‖v1‖ ^ 2 := by positivity
    nlinarith [hlow, hnorm]

end

end QCertBench.CASQLSP
