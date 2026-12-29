import QAlgLib.LIUSELECT.Realize
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# LIUSELECT, part 1: rounding the angles of one gate (proof)

Liu26 p. 18 (proof of Lemma 11): each uniformly controlled gate is `e^{iω₀} R_z(ω₁) R_y(ω₂) R_z(ω₃)`
on every branch (item `EXACTUNIV`'s Z–Y decomposition); the angles are rounded to multiples of
`2π 2^{−B}`, which costs at most `π 2^{−B}` per angle and `4π 2^{−B}` per gate
(`norm_sub_rgate_le`). The steps of `Realize` apply the rounded gate exactly (`gateMat_eq`).
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Rounding an angle -/

/-- The integer `q` whose angle `2πq/2^B` is nearest to `θ`. -/
def rdq (B : ℕ) (θ : ℝ) : ℤ := round (θ * 2 ^ B / (2 * Real.pi))

/-- The angle `2πq/2^B`. -/
def ang (B : ℕ) (q : ℤ) : ℝ := 2 * Real.pi * q / 2 ^ B

lemma abs_sub_ang_rdq_le (B : ℕ) (θ : ℝ) : |θ - ang B (rdq B θ)| ≤ Real.pi / 2 ^ B := by
  have hπ := Real.pi_pos
  have h2 : (0 : ℝ) < 2 ^ B := by positivity
  have h := abs_sub_round (θ * 2 ^ B / (2 * Real.pi))
  have e : θ - ang B (rdq B θ) = (2 * Real.pi / 2 ^ B) *
      (θ * 2 ^ B / (2 * Real.pi) - round (θ * 2 ^ B / (2 * Real.pi))) := by
    unfold ang rdq
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc 2 * Real.pi / 2 ^ B * |θ * 2 ^ B / (2 * Real.pi) - round (θ * 2 ^ B / (2 * Real.pi))|
      ≤ 2 * Real.pi / 2 ^ B * (1 / 2) := by gcongr
    _ = Real.pi / 2 ^ B := by ring

lemma phz_eq_exp (B : ℕ) (a : ℤ) :
    phz B a = Complex.exp (((Real.pi * a / 2 ^ B : ℝ) : ℂ) * Complex.I) := by
  unfold phz
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

/-! ## The rounded gate in Euler form -/

lemma zq_eq_rzMat (B : ℕ) (q : ℤ) : zq B q = EXACTUNIV.rzMat (ang B q) := by
  have h0 : phz B (zInt q 0) = Complex.exp (-((ang B q / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [phz_eq_exp]
    congr 1
    simp only [zInt, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
    push_cast [ang]
    ring
  have h1 : phz B (zInt q 1) = Complex.exp (((ang B q / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [phz_eq_exp]
    congr 1
    simp only [zInt, Fin.val_one, Nat.cast_one, mul_one]
    push_cast [ang]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zq, EXACTUNIV.rzMat, h0, h1]

/-- `S H R_z(γ) H S† = R_y(γ)` (Liu26 p. 18). -/
lemma sh_rz_hs (γ : ℝ) :
    phaseMat (Real.pi / 2) * hadamardMat *
        (EXACTUNIV.rzMat γ * (hadamardMat * phaseMat (-(Real.pi / 2)))) = ryMat γ := by
  rw [EXACTUNIV.ryMat_eq_rz_rx_rz, ← EXACTUNIV.had_rz_had,
    EXACTUNIV.rzMat_eq_phaseMat (Real.pi / 2), EXACTUNIV.rzMat_eq_phaseMat (-(Real.pi / 2))]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [← EXACTUNIV.ph_add,
    EXACTUNIV.ph_congr (show -(-(Real.pi / 2) / 2) + -(Real.pi / 2 / 2) = 0 by ring),
    EXACTUNIV.ph_zero, one_smul]

lemma gateMat_eq (B : ℕ) (qa qb qg qd : ℤ) :
    gateMat B qa qb qg qd = Complex.exp ((ang B qa : ℂ) * Complex.I) •
      (EXACTUNIV.rzMat (ang B qb) * ryMat (ang B qg) * EXACTUNIV.rzMat (ang B qd)) := by
  have hph : phz B (2 * qa) = Complex.exp ((ang B qa : ℂ) * Complex.I) := by
    rw [phz_eq_exp]
    congr 1
    push_cast [ang]
    ring
  rw [gateMat, zq_eq_rzMat, zq_eq_rzMat, zq_eq_rzMat, sh_rz_hs, hph, Matrix.smul_mul,
    Matrix.mul_assoc]

/-! ## Norms -/

lemma norm_unitary2 {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ‖U‖ = 1 :=
  CStarRing.norm_of_mem_unitary hU

lemma norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have e : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  rwa [Real.norm_eq_abs] at h

lemma rzMat_sub_eq (a b : ℝ) : EXACTUNIV.rzMat a - EXACTUNIV.rzMat b = Matrix.diagonal ![
    Complex.exp (((-(a / 2) : ℝ) : ℂ) * Complex.I) - Complex.exp (((-(b / 2) : ℝ) : ℂ) * Complex.I),
    Complex.exp (((a / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (((b / 2 : ℝ) : ℂ) * Complex.I)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [EXACTUNIV.rzMat]

lemma norm_rzMat_sub_le (a b : ℝ) : ‖EXACTUNIV.rzMat a - EXACTUNIV.rzMat b‖ ≤ |a - b| := by
  rw [rzMat_sub_eq, Matrix.l2_opNorm_diagonal]
  have e1 : |-(a / 2) - -(b / 2)| ≤ |a - b| := by
    rw [show -(a / 2) - -(b / 2) = -((a - b) / 2) by ring, abs_neg, abs_div, abs_two]
    linarith [abs_nonneg (a - b)]
  have e2 : |a / 2 - b / 2| ≤ |a - b| := by
    rw [show a / 2 - b / 2 = (a - b) / 2 by ring, abs_div, abs_two]
    linarith [abs_nonneg (a - b)]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
  fin_cases i
  · exact (norm_exp_sub_exp_le _ _).trans e1
  · exact (norm_exp_sub_exp_le _ _).trans e2

lemma sh_mem : phaseMat (Real.pi / 2) * hadamardMat ∈ unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ (EXACTUNIV.phaseMat_mem _) EXACTUNIV.hadamard_mem

lemma hs_mem : hadamardMat * phaseMat (-(Real.pi / 2)) ∈ unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ EXACTUNIV.hadamard_mem (EXACTUNIV.phaseMat_mem _)

lemma norm_ryMat_sub_le (a b : ℝ) : ‖ryMat a - ryMat b‖ ≤ |a - b| := by
  rw [← sh_rz_hs a, ← sh_rz_hs b, ← Matrix.mul_sub, ← Matrix.sub_mul]
  calc ‖phaseMat (Real.pi / 2) * hadamardMat *
        ((EXACTUNIV.rzMat a - EXACTUNIV.rzMat b) * (hadamardMat * phaseMat (-(Real.pi / 2))))‖
      ≤ ‖phaseMat (Real.pi / 2) * hadamardMat‖ *
        (‖EXACTUNIV.rzMat a - EXACTUNIV.rzMat b‖ * ‖hadamardMat * phaseMat (-(Real.pi / 2))‖) :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ = ‖EXACTUNIV.rzMat a - EXACTUNIV.rzMat b‖ := by
        rw [norm_unitary2 sh_mem, norm_unitary2 hs_mem, one_mul, mul_one]
    _ ≤ |a - b| := norm_rzMat_sub_le a b

/-- **Rounding the four Euler angles**: the error is at most the sum of the angle errors. -/
lemma norm_zyz_sub_le (α β γ δ α' β' γ' δ' : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) •
        (EXACTUNIV.rzMat β * ryMat γ * EXACTUNIV.rzMat δ) -
      Complex.exp ((α' : ℂ) * Complex.I) •
        (EXACTUNIV.rzMat β' * ryMat γ' * EXACTUNIV.rzMat δ')‖ ≤
      |α - α'| + |β - β'| + |γ - γ'| + |δ - δ'| := by
  have hz : ∀ θ, ‖EXACTUNIV.rzMat θ‖ = 1 := fun θ => norm_unitary2 (EXACTUNIV.rzMat_mem θ)
  have hy : ∀ θ, ‖ryMat θ‖ = 1 := fun θ => norm_unitary2 (EXACTUNIV.ryMat_mem θ)
  have h3 : ∀ A B C : Matrix (Fin 2) (Fin 2) ℂ, ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ := fun A B C =>
    (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  have hX : ‖EXACTUNIV.rzMat β * ryMat γ * EXACTUNIV.rzMat δ‖ ≤ 1 := by
    have := h3 (EXACTUNIV.rzMat β) (ryMat γ) (EXACTUNIV.rzMat δ)
    rw [hz, hy, hz] at this
    linarith
  have hXX : ‖EXACTUNIV.rzMat β * ryMat γ * EXACTUNIV.rzMat δ -
      EXACTUNIV.rzMat β' * ryMat γ' * EXACTUNIV.rzMat δ'‖ ≤ |β - β'| + |γ - γ'| + |δ - δ'| := by
    have e : EXACTUNIV.rzMat β * ryMat γ * EXACTUNIV.rzMat δ -
        EXACTUNIV.rzMat β' * ryMat γ' * EXACTUNIV.rzMat δ' =
        (EXACTUNIV.rzMat β - EXACTUNIV.rzMat β') * ryMat γ * EXACTUNIV.rzMat δ +
          EXACTUNIV.rzMat β' * (ryMat γ - ryMat γ') * EXACTUNIV.rzMat δ +
          EXACTUNIV.rzMat β' * ryMat γ' * (EXACTUNIV.rzMat δ - EXACTUNIV.rzMat δ') := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [e]
    refine (norm_add₃_le).trans ?_
    have t1 := h3 (EXACTUNIV.rzMat β - EXACTUNIV.rzMat β') (ryMat γ) (EXACTUNIV.rzMat δ)
    have t2 := h3 (EXACTUNIV.rzMat β') (ryMat γ - ryMat γ') (EXACTUNIV.rzMat δ)
    have t3 := h3 (EXACTUNIV.rzMat β') (ryMat γ') (EXACTUNIV.rzMat δ - EXACTUNIV.rzMat δ')
    rw [hy, hz] at t1
    rw [hz, hz] at t2
    rw [hz, hy] at t3
    have b1 := norm_rzMat_sub_le β β'
    have b2 := norm_ryMat_sub_le γ γ'
    have b3 := norm_rzMat_sub_le δ δ'
    linarith
  have e2 : Complex.exp ((α : ℂ) * Complex.I) •
        (EXACTUNIV.rzMat β * ryMat γ * EXACTUNIV.rzMat δ) -
      Complex.exp ((α' : ℂ) * Complex.I) •
        (EXACTUNIV.rzMat β' * ryMat γ' * EXACTUNIV.rzMat δ') =
      (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((α' : ℂ) * Complex.I)) •
        (EXACTUNIV.rzMat β * ryMat γ * EXACTUNIV.rzMat δ) +
      Complex.exp ((α' : ℂ) * Complex.I) •
        (EXACTUNIV.rzMat β * ryMat γ * EXACTUNIV.rzMat δ -
          EXACTUNIV.rzMat β' * ryMat γ' * EXACTUNIV.rzMat δ') := by
    rw [sub_smul, smul_sub]
    abel
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have ha := norm_exp_sub_exp_le α α'
  have hn := norm_nonneg (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((α' : ℂ) * Complex.I))
  nlinarith

/-! ## One gate -/

lemma exists_euler (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ p : ℝ × ℝ × ℝ × ℝ, U = Complex.exp ((p.1 : ℂ) * Complex.I) •
      (EXACTUNIV.rzMat p.2.1 * ryMat p.2.2.1 * EXACTUNIV.rzMat p.2.2.2) := by
  obtain ⟨α, β, γ, δ, h⟩ := EXACTUNIV.zyDecomposition U hU
  exact ⟨(α, β, γ, δ), h⟩

/-- **Euler angles** `(α, β, γ, δ)` of a one-qubit unitary: `U = e^{iα} R_z(β) R_y(γ) R_z(δ)`
(item `EXACTUNIV`'s Z–Y decomposition); zero for other matrices. -/
def eul (U : Matrix (Fin 2) (Fin 2) ℂ) : ℝ × ℝ × ℝ × ℝ :=
  haveI := Classical.propDecidable (U ∈ unitaryGroup (Fin 2) ℂ)
  if h : U ∈ unitaryGroup (Fin 2) ℂ then Classical.choose (exists_euler U h) else 0

lemma eul_spec {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    U = Complex.exp (((eul U).1 : ℂ) * Complex.I) •
      (EXACTUNIV.rzMat (eul U).2.1 * ryMat (eul U).2.2.1 * EXACTUNIV.rzMat (eul U).2.2.2) := by
  rw [eul, dite_eq_left hU]
  exact Classical.choose_spec (exists_euler U hU)

/-- **The rounded gate**: the four Euler angles rounded to multiples of `2π/2^B`. -/
def rgate (B : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  gateMat B (rdq B (eul U).1) (rdq B (eul U).2.1) (rdq B (eul U).2.2.1) (rdq B (eul U).2.2.2)

/-- **The rounding error of one gate is at most `4π/2^B`** (Liu26 p. 18). -/
lemma norm_sub_rgate_le (B : ℕ) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) : ‖U - rgate B U‖ ≤ 4 * Real.pi / 2 ^ B := by
  have hUe := eul_spec hU
  rw [rgate, gateMat_eq]
  generalize eul U = p at hUe ⊢
  rw [hUe]
  refine (norm_zyz_sub_le _ _ _ _ _ _ _ _).trans ?_
  have h1 := abs_sub_ang_rdq_le B p.1
  have h2 := abs_sub_ang_rdq_le B p.2.1
  have h3 := abs_sub_ang_rdq_le B p.2.2.1
  have h4 := abs_sub_ang_rdq_le B p.2.2.2
  have e : 4 * Real.pi / 2 ^ B =
      Real.pi / 2 ^ B + Real.pi / 2 ^ B + Real.pi / 2 ^ B + Real.pi / 2 ^ B := by ring
  rw [e]
  linarith

/-! ## Lists -/

lemma range'_map_eq_ofFn {M : Type*} (F : ℕ → M) : ∀ (a m : ℕ),
    (List.range' a m).map F = List.ofFn fun g : Fin m => F (a + g)
  | a, 0 => rfl
  | a, m + 1 => by
    rw [List.range'_succ, List.map_cons, List.ofFn_succ, range'_map_eq_ofFn F (a + 1) m]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1
    refine List.ofFn_inj.2 (funext fun g => ?_)
    congr 1
    ring

lemma prod_reverse_flatten {M : Type*} [Monoid M] (L : List (List M)) :
    L.flatten.reverse.prod = (L.map fun l => l.reverse.prod).reverse.prod := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [List.flatten_cons, List.reverse_append, List.prod_append, ih]

end

end QAlgLib.LIUSELECT
