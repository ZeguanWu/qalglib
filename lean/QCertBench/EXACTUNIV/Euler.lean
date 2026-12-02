import QCertBench.EXACTUNIV.Statement
import QCertBench.CIRCUIT.Gates

/-!
# EXACTUNIV: the Z–Y decomposition and Corollary 4.2 (proof)

NC Theorem 4.1 and Corollary 4.2 (book pp. 175–176), the Z–X–Z and X–Z–X forms, and the forms with
CIRCUIT's phase gate `R_φ = diag(1, e^{iφ})` that the circuits use.

* Theorem 4.1: for a unitary `U`, `|U₀₀|² + |U₁₀|² = 1`, `U₁₁ = det U · conj U₀₀` and
  `U₀₁ = −det U · conj U₁₀` (from `U⁻¹ = Uᴴ` and the adjugate), `|det U| = 1`; the polar forms of
  `U₀₀`, `U₁₀`, `det U` then give NC's (4.12) (`zyz_eq`), the local derivation behind "it follows
  that there exist real numbers" (NC Exercise 4.9; MBU-6).
* `R_y(γ) = R_z(π/2) R_x(γ) R_z(−π/2)` and `H R_z(θ) H = R_x(θ)` give the Z–X–Z and X–Z–X forms.
* Corollary 4.2 with NC's `A, B, C`, from `XR_y(θ)X = R_y(−θ)` and `XR_z(θ)X = R_z(−θ)`.
* With `R_z(θ) = e^{−iθ/2} R_θ`: `U = e^{iφ} R_β R_y(γ) R_δ`, and NC's `A, B, C` with `R_θ` in place
  of `R_z(θ)` still satisfy `ABC = I` and `AXBXC = e^{−i(β+δ)/2} R_β R_y(γ) R_δ`
  (`phase_abc`), which is what Fig. 4.6's circuit uses.

SK's `Sanity.euler` (an Euler decomposition of `SU(2)` in a sanity module of item SK) is not reused;
this proof is written for `U(2)` and NC's Z–Y form.
-/

namespace QCertBench.EXACTUNIV

open Matrix QCertBench.CIRCUIT

noncomputable section

/-! ## `2 × 2` matrices by entries -/

@[simp] lemma m00 {α : Type*} (a b c d : α) : !![a, b; c, d] 0 0 = a := rfl
@[simp] lemma m01 {α : Type*} (a b c d : α) : !![a, b; c, d] 0 1 = b := rfl
@[simp] lemma m10 {α : Type*} (a b c d : α) : !![a, b; c, d] 1 0 = c := rfl
@[simp] lemma m11 {α : Type*} (a b c d : α) : !![a, b; c, d] 1 1 = d := rfl

lemma ext2 {A B : Matrix (Fin 2) (Fin 2) ℂ} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma mul2 (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [mul_apply, Fin.sum_univ_two]

/-! ## Phases -/

/-- `e^{iθ}`. -/
def ph (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

lemma ph_add (a b : ℝ) : ph (a + b) = ph a * ph b := by
  simp only [ph]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ph_zero : ph 0 = 1 := by simp [ph]

lemma ph_congr {a b : ℝ} (h : a = b) : ph a = ph b := by rw [h]

lemma norm_ph (a : ℝ) : ‖ph a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

lemma ph_ne_zero (a : ℝ) : ph a ≠ 0 := Complex.exp_ne_zero _

lemma ph_neg_mul (a : ℝ) : ph (-a) * ph a = 1 := by
  rw [← ph_add, neg_add_cancel, ph_zero]

lemma star_ph (a : ℝ) : star (ph a) = ph (-a) := by
  simp only [ph]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

lemma ph_eq_cos_sin (a : ℝ) : ph a = (Real.cos a : ℂ) + Complex.I * (Real.sin a : ℂ) := by
  simp only [ph]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

lemma ph_pi_div_two : ph (Real.pi / 2) = Complex.I := by
  rw [ph_eq_cos_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma ph_neg_pi_div_two : ph (-(Real.pi / 2)) = -Complex.I := by
  rw [ph_eq_cos_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `|z| e^{i arg z} = z`. -/
lemma polar (z : ℂ) : ((‖z‖ : ℝ) : ℂ) * ph z.arg = z := Complex.norm_mul_exp_arg_mul_I z

/-! ## The rotation matrices -/

lemma rzMat_eq_ph (θ : ℝ) : rzMat θ = !![ph (-(θ / 2)), 0; 0, ph (θ / 2)] := by
  simp only [rzMat, ph, Complex.ofReal_neg]

lemma phaseMat_eq_ph (θ : ℝ) : phaseMat θ = !![1, 0; 0, ph θ] := rfl

lemma rzMat_add (a b : ℝ) : rzMat a * rzMat b = rzMat (a + b) := by
  apply ext2 <;> simp only [mul2, rzMat_eq_ph, m00, m01, m10, m11, mul_zero, zero_mul, add_zero,
    zero_add] <;> rw [← ph_add] <;> exact ph_congr (by ring)

lemma rzMat_zero : rzMat 0 = 1 := by
  apply ext2 <;> simp [rzMat_eq_ph, ph_zero]

lemma phaseMat_add (a b : ℝ) : phaseMat a * phaseMat b = phaseMat (a + b) := by
  apply ext2 <;> simp [mul2, phaseMat_eq_ph, ph_add]

lemma phaseMat_zero : phaseMat 0 = 1 := by
  apply ext2 <;> simp [phaseMat_eq_ph, ph_zero]

lemma ryMat_add (a b : ℝ) : ryMat a * ryMat b = ryMat (a + b) := by
  have hc : Real.cos ((a + b) / 2) = Real.cos (a / 2) * Real.cos (b / 2) -
      Real.sin (a / 2) * Real.sin (b / 2) := by
    rw [show (a + b) / 2 = a / 2 + b / 2 by ring, Real.cos_add]
  have hs : Real.sin ((a + b) / 2) = Real.sin (a / 2) * Real.cos (b / 2) +
      Real.cos (a / 2) * Real.sin (b / 2) := by
    rw [show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  apply ext2 <;> simp only [mul2, ryMat, m00, m01, m10, m11, hc, hs] <;> push_cast <;> ring

lemma ryMat_zero : ryMat 0 = 1 := by
  apply ext2 <;> simp [ryMat]

/-- `R_z(θ) = e^{−iθ/2} R_θ`. -/
lemma rzMat_eq_phaseMat (θ : ℝ) : rzMat θ = ph (-(θ / 2)) • phaseMat θ := by
  apply ext2 <;> simp only [rzMat_eq_ph, phaseMat_eq_ph, Matrix.smul_apply, smul_eq_mul, m00, m01,
    m10, m11, mul_one, mul_zero]
  rw [← ph_add]
  exact ph_congr (by ring)

lemma rzMat_conjTranspose (θ : ℝ) : (rzMat θ)ᴴ = rzMat (-θ) := by
  apply ext2 <;> simp [rzMat_eq_ph, conjTranspose_apply, star_ph, neg_div]

lemma rzMat_mem (θ : ℝ) : rzMat θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, rzMat_conjTranspose, rzMat_add, add_neg_cancel,
    rzMat_zero]

lemma ryMat_mem (θ : ℝ) : ryMat θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ryMat_conjTranspose, ryMat_add, add_neg_cancel,
    ryMat_zero]

lemma phaseMat_mem (θ : ℝ) : phaseMat θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, phaseMat_conjTranspose, phaseMat_mul_neg]

lemma pauliX_mem : pauliXMat ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliXMat_conjTranspose, pauliXMat_mul_self]

/-- `X R_y(θ) X = R_y(−θ)` (NC Exercise 4.7, used in Corollary 4.2's proof). -/
lemma x_ry_x (θ : ℝ) : pauliXMat * ryMat θ * pauliXMat = ryMat (-θ) := by
  apply ext2 <;> simp [mul2, pauliXMat, ryMat, neg_div, Real.cos_neg, Real.sin_neg]

/-- `X R_z(θ) X = R_z(−θ)`. -/
lemma x_rz_x (θ : ℝ) : pauliXMat * rzMat θ * pauliXMat = rzMat (-θ) := by
  apply ext2 <;> simp [mul2, pauliXMat, rzMat_eq_ph, neg_div]

/-- `X R_θ X = e^{iθ} R_{−θ}`. -/
lemma x_phase_x (θ : ℝ) : pauliXMat * phaseMat θ * pauliXMat = ph θ • phaseMat (-θ) := by
  apply ext2 <;> simp [mul2, pauliXMat, phaseMat_eq_ph]
  rw [← ph_add, add_neg_cancel, ph_zero]

/-! ## NC's matrix (4.12) and Theorem 4.1 -/

/-- **NC Eq. (4.12)**: `e^{iα} R_z(β) R_y(γ) R_z(δ)` entry by entry. -/
lemma zyz_eq (α β γ δ : ℝ) :
    ph α • (rzMat β * ryMat γ * rzMat δ) =
      !![ph (α - β / 2 - δ / 2) * (Real.cos (γ / 2) : ℂ),
          -(ph (α - β / 2 + δ / 2) * (Real.sin (γ / 2) : ℂ));
        ph (α + β / 2 - δ / 2) * (Real.sin (γ / 2) : ℂ),
          ph (α + β / 2 + δ / 2) * (Real.cos (γ / 2) : ℂ)] := by
  apply ext2 <;> simp only [Matrix.smul_apply, smul_eq_mul, mul2, rzMat_eq_ph, ryMat, m00, m01, m10,
    m11, mul_zero, zero_mul, add_zero, zero_add]
  · rw [show α - β / 2 - δ / 2 = α + -(β / 2) + -(δ / 2) by ring, ph_add, ph_add]; ring
  · rw [show α - β / 2 + δ / 2 = α + -(β / 2) + δ / 2 by ring, ph_add, ph_add]; ring
  · rw [show α + β / 2 - δ / 2 = α + β / 2 + -(δ / 2) by ring, ph_add, ph_add]; ring
  · rw [ph_add, ph_add]; ring

/-- The entries of a one-qubit unitary: `|U₀₀|² + |U₁₀|² = 1`, `U₁₁ = det U · conj U₀₀`,
`U₀₁ = −det U · conj U₁₀`, `|det U| = 1`. -/
lemma unitary_entries {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 ∧ U 1 1 = U.det * star (U 0 0) ∧
      U 0 1 = -(U.det * star (U 1 0)) ∧ ‖U.det‖ = 1 := by
  have h1 : star U * U = 1 := mem_unitaryGroup_iff'.1 hU
  have h2 : U * star U = 1 := mem_unitaryGroup_iff.1 hU
  have hdet : ‖U.det‖ = 1 := by
    have := congrArg Matrix.det h2
    rw [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
    have h' : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast this
    nlinarith [norm_nonneg U.det, sq_nonneg (‖U.det‖ - 1)]
  have hD : U.det ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdet
    exact zero_ne_one hdet
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv h1
  rw [Matrix.inv_def, adjugate_fin_two, Ring.inverse_eq_inv'] at hinv
  have e00 := congrFun (congrFun hinv 0) 0
  have e01 := congrFun (congrFun hinv 0) 1
  simp only [Matrix.smul_apply, smul_eq_mul, m00, m01, star_apply] at e00 e01
  refine ⟨?_, ?_, ?_, hdet⟩
  · have := congrFun (congrFun h1 0) 0
    simp only [mul2, star_apply, one_apply_eq] at this
    have h3 : (starRingEnd ℂ) (U 0 0) * U 0 0 + (starRingEnd ℂ) (U 1 0) * U 1 0 = 1 := this
    rw [Complex.conj_mul', Complex.conj_mul'] at h3
    exact_mod_cast h3
  · rw [← e00, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  · rw [← e01]
    field_simp

/-- **NC Theorem 4.1.** -/
theorem zyDecomposition : ZYDecomposition := by
  intro U hU
  obtain ⟨hn, h11, h01, hdet⟩ := unitary_entries hU
  set a := U 0 0
  set c := U 1 0
  set D := U.det
  have ha1 : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg c]
  have hc : ‖c‖ = Real.sqrt (1 - ‖a‖ ^ 2) := by
    rw [← hn, add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _)]
  have hA := polar a
  have hC := polar c
  have hDp : ph D.arg = D := by
    have := polar D
    rw [hdet, Complex.ofReal_one, one_mul] at this
    exact this
  set θa := a.arg
  set θc := c.arg
  set α := D.arg / 2
  have hD2 : D = ph (2 * α) := by rw [← hDp]; exact ph_congr (by ring)
  refine ⟨α, θc - θa, 2 * Real.arccos ‖a‖, 2 * α - θa - θc, ?_⟩
  change U = ph α • _
  have hcos : Real.cos (2 * Real.arccos ‖a‖ / 2) = ‖a‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact Real.cos_arccos (by linarith [norm_nonneg a]) ha1
  have hsin : Real.sin (2 * Real.arccos ‖a‖ / 2) = ‖c‖ := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos, hc]
  have hsa : star a = ((‖a‖ : ℝ) : ℂ) * ph (-θa) := by
    conv_lhs => rw [← hA]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_ph, mul_comm]
  have hsc : star c = ((‖c‖ : ℝ) : ℂ) * ph (-θc) := by
    conv_lhs => rw [← hC]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_ph, mul_comm]
  rw [zyz_eq, hcos, hsin]
  apply ext2 <;> simp only [m00, m01, m10, m11]
  · rw [ph_congr (show α - (θc - θa) / 2 - (2 * α - θa - θc) / 2 = θa by ring), mul_comm]
    exact hA.symm
  · rw [h01, hD2, hsc,
      ph_congr (show α - (θc - θa) / 2 + (2 * α - θa - θc) / 2 = 2 * α + -θc by ring), ph_add]
    ring
  · rw [ph_congr (show α + (θc - θa) / 2 - (2 * α - θa - θc) / 2 = θc by ring), mul_comm]
    exact hC.symm
  · rw [h11, hD2, hsa,
      ph_congr (show α + (θc - θa) / 2 + (2 * α - θa - θc) / 2 = 2 * α + -θa by ring), ph_add]
    ring

/-! ## The Z–X–Z and X–Z–X forms -/

/-- `R_y(γ) = R_z(π/2) R_x(γ) R_z(−π/2)`. -/
lemma ryMat_eq_rz_rx_rz (γ : ℝ) :
    ryMat γ = rzMat (Real.pi / 2) * rxMat γ * rzMat (-(Real.pi / 2)) := by
  have h1 : ph (-(Real.pi / 2 / 2)) * ph (-(-(Real.pi / 2) / 2)) = 1 := by
    rw [← ph_add, ph_congr (show -(Real.pi / 2 / 2) + -(-(Real.pi / 2) / 2) = 0 by ring), ph_zero]
  have h2 : ph (Real.pi / 2 / 2) * ph (-(Real.pi / 2) / 2) = 1 := by
    rw [← ph_add, ph_congr (show Real.pi / 2 / 2 + -(Real.pi / 2) / 2 = 0 by ring), ph_zero]
  have hq : ph (-(Real.pi / 2 / 2)) * ph (-(Real.pi / 2) / 2) = -Complex.I := by
    rw [← ph_add, ph_congr (show -(Real.pi / 2 / 2) + -(Real.pi / 2) / 2 = -(Real.pi / 2) by ring),
      ph_neg_pi_div_two]
  have hq' : ph (Real.pi / 2 / 2) * ph (-(-(Real.pi / 2) / 2)) = Complex.I := by
    rw [← ph_add, ph_congr (show Real.pi / 2 / 2 + -(-(Real.pi / 2) / 2) = Real.pi / 2 by ring),
      ph_pi_div_two]
  apply ext2 <;> simp only [mul2, rzMat_eq_ph, rxMat, ryMat, m00, m01, m10, m11, mul_zero, zero_mul,
    add_zero, zero_add]
  · linear_combination (-(Real.cos (γ / 2) : ℂ)) * h1
  · linear_combination (Complex.I * (Real.sin (γ / 2) : ℂ)) * hq +
      (-(Real.sin (γ / 2) : ℂ)) * Complex.I_sq
  · linear_combination (Complex.I * (Real.sin (γ / 2) : ℂ)) * hq' +
      (Real.sin (γ / 2) : ℂ) * Complex.I_sq
  · linear_combination (-(Real.cos (γ / 2) : ℂ)) * h2

/-- `H R_z(θ) H = R_x(θ)`. -/
lemma had_rz_had (θ : ℝ) : hadamardMat * rzMat θ * hadamardMat = rxMat θ := by
  have hcc := inv_sqrt_two_mul_self
  generalize hc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = c at hcc
  have hH : hadamardMat = !![c, c; c, -c] := by rw [hadamardMat, hc]
  have e1 : ph (-(θ / 2)) = (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [ph_eq_cos_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have e2 : ph (θ / 2) = (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) :=
    ph_eq_cos_sin _
  rw [hH]
  apply ext2 <;> simp only [mul2, rzMat_eq_ph, rxMat, m00, m01, m10, m11, mul_zero,
    add_zero, zero_add, e1, e2] <;>
    first
    | linear_combination (2 * (Real.cos (θ / 2) : ℂ)) * hcc
    | linear_combination (-(2 * Complex.I * (Real.sin (θ / 2) : ℂ))) * hcc

lemma had_rx_had (θ : ℝ) : hadamardMat * rxMat θ * hadamardMat = rzMat θ := by
  rw [← had_rz_had]
  simp only [← Matrix.mul_assoc, hadamardMat_mul_self, Matrix.one_mul]
  rw [Matrix.mul_assoc, hadamardMat_mul_self, Matrix.mul_one]

lemma hadamard_mem : hadamardMat ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hadamardMat_conjTranspose, hadamardMat_mul_self]

/-- **The Z–X–Z and X–Z–X forms.** -/
theorem otherAxes : OtherAxes := by
  have zxz : ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitaryGroup (Fin 2) ℂ →
      ∃ α β γ δ : ℝ, U = Complex.exp ((α : ℂ) * Complex.I) • (rzMat β * rxMat γ * rzMat δ) := by
    intro U hU
    obtain ⟨α, β, γ, δ, h⟩ := zyDecomposition U hU
    refine ⟨α, β + Real.pi / 2, γ, δ - Real.pi / 2, ?_⟩
    rw [h, ryMat_eq_rz_rx_rz, show δ - Real.pi / 2 = -(Real.pi / 2) + δ by ring, ← rzMat_add,
      ← rzMat_add]
    simp only [Matrix.mul_assoc]
  intro U hU
  refine ⟨zxz U hU, ?_⟩
  have hHUH : hadamardMat * U * hadamardMat ∈ unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hadamard_mem hU) hadamard_mem
  obtain ⟨α, β, γ, δ, h⟩ := zxz _ hHUH
  refine ⟨α, β, γ, δ, ?_⟩
  have hU' : U = hadamardMat * (hadamardMat * U * hadamardMat) * hadamardMat := by
    simp only [← Matrix.mul_assoc, hadamardMat_mul_self, Matrix.one_mul]
    rw [Matrix.mul_assoc, hadamardMat_mul_self, Matrix.mul_one]
  rw [hU', h, Matrix.mul_smul, Matrix.smul_mul, ← had_rz_had β, ← had_rx_had γ, ← had_rz_had δ]
  congr 1
  simp only [Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc hadamardMat hadamardMat, hadamardMat_mul_self, Matrix.one_mul]

/-! ## Corollary 4.2 -/

/-- **NC Corollary 4.2**, with NC's `A = R_z(β)R_y(γ/2)`, `B = R_y(−γ/2)R_z(−(δ+β)/2)`,
`C = R_z((δ−β)/2)`. -/
theorem abcDecomposition : ABCDecomposition := by
  intro U hU
  obtain ⟨α, β, γ, δ, h⟩ := zyDecomposition U hU
  refine ⟨rzMat β * ryMat (γ / 2), ryMat (-(γ / 2)) * rzMat (-((δ + β) / 2)),
    rzMat ((δ - β) / 2), α, Submonoid.mul_mem _ (rzMat_mem _) (ryMat_mem _),
    Submonoid.mul_mem _ (ryMat_mem _) (rzMat_mem _), rzMat_mem _, ?_, ?_⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ryMat (γ / 2)), ryMat_add, add_neg_cancel, ryMat_zero, Matrix.one_mul,
      rzMat_add, rzMat_add, show β + (-((δ + β) / 2) + (δ - β) / 2) = 0 by ring, rzMat_zero]
  · rw [h]
    congr 1
    have hXB : pauliXMat * (ryMat (-(γ / 2)) * rzMat (-((δ + β) / 2))) * pauliXMat =
        ryMat (γ / 2) * rzMat ((δ + β) / 2) := by
      calc _ = (pauliXMat * ryMat (-(γ / 2)) * pauliXMat) *
            (pauliXMat * rzMat (-((δ + β) / 2)) * pauliXMat) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc pauliXMat pauliXMat, pauliXMat_mul_self, Matrix.one_mul]
        _ = _ := by rw [x_ry_x, x_rz_x, neg_neg, neg_neg]
    calc rzMat β * ryMat γ * rzMat δ
        = rzMat β * ryMat (γ / 2) * (ryMat (γ / 2) * rzMat ((δ + β) / 2)) *
            rzMat ((δ - β) / 2) := by
          simp only [Matrix.mul_assoc]
          rw [rzMat_add, ← Matrix.mul_assoc (ryMat (γ / 2)), ryMat_add, add_halves,
            show (δ + β) / 2 + (δ - β) / 2 = δ by ring]
      _ = _ := by rw [← hXB]; simp only [Matrix.mul_assoc]

/-! ## The forms with CIRCUIT's phase gate -/

/-- **Theorem 4.1 with phase gates**: `U = e^{iφ} R_β R_y(γ) R_δ`. -/
theorem zy_phase {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ φ β γ δ : ℝ, U = ph φ • (phaseMat β * ryMat γ * phaseMat δ) := by
  obtain ⟨α, β, γ, δ, h⟩ := zyDecomposition U hU
  refine ⟨α + -(β / 2) + -(δ / 2), β, γ, δ, ?_⟩
  rw [h, rzMat_eq_phaseMat, rzMat_eq_phaseMat, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_smul, ph_add, ph_add]
  congr 1
  rw [show Complex.exp ((α : ℂ) * Complex.I) = ph α from rfl]
  ring

/-- **Corollary 4.2 with phase gates**: for `A = R_β R_y(γ/2)`, `B = R_y(−γ/2) R_{−(δ+β)/2}`,
`C = R_{(δ−β)/2}`: `ABC = I` and `AXBXC = e^{−i(β+δ)/2} R_β R_y(γ) R_δ`. -/
theorem phase_abc (β γ δ : ℝ) :
    phaseMat β * ryMat (γ / 2) * (ryMat (-(γ / 2)) * phaseMat (-((δ + β) / 2))) *
        phaseMat ((δ - β) / 2) = 1 ∧
      phaseMat β * ryMat (γ / 2) * pauliXMat * (ryMat (-(γ / 2)) * phaseMat (-((δ + β) / 2))) *
          pauliXMat * phaseMat ((δ - β) / 2) =
        ph (-((β + δ) / 2)) • (phaseMat β * ryMat γ * phaseMat δ) := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ryMat (γ / 2)), ryMat_add, add_neg_cancel, ryMat_zero, Matrix.one_mul,
      phaseMat_add, phaseMat_add, show β + (-((δ + β) / 2) + (δ - β) / 2) = 0 by ring,
      phaseMat_zero]
  · have hXB : pauliXMat * (ryMat (-(γ / 2)) * phaseMat (-((δ + β) / 2))) * pauliXMat =
        ph (-((δ + β) / 2)) • (ryMat (γ / 2) * phaseMat ((δ + β) / 2)) := by
      calc _ = (pauliXMat * ryMat (-(γ / 2)) * pauliXMat) *
            (pauliXMat * phaseMat (-((δ + β) / 2)) * pauliXMat) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc pauliXMat pauliXMat, pauliXMat_mul_self, Matrix.one_mul]
        _ = _ := by rw [x_ry_x, x_phase_x, neg_neg, neg_neg, Matrix.mul_smul]
    have e : phaseMat β * ryMat (γ / 2) * pauliXMat *
          (ryMat (-(γ / 2)) * phaseMat (-((δ + β) / 2))) * pauliXMat * phaseMat ((δ - β) / 2) =
        phaseMat β * ryMat (γ / 2) *
          (pauliXMat * (ryMat (-(γ / 2)) * phaseMat (-((δ + β) / 2))) * pauliXMat) *
            phaseMat ((δ - β) / 2) := by
      simp only [Matrix.mul_assoc]
    rw [e, hXB, Matrix.mul_smul, Matrix.smul_mul, show -((δ + β) / 2) = -((β + δ) / 2) by ring]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [phaseMat_add, ← Matrix.mul_assoc (ryMat (γ / 2)), ryMat_add, add_halves,
      show (δ + β) / 2 + (δ - β) / 2 = δ by ring]

end

end QCertBench.EXACTUNIV
