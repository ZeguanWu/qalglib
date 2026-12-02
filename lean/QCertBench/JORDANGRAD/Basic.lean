import QCertBench.JORDANGRAD.Statement
import QCertBench.QPE.Main

/-!
# JORDANGRAD: the grid, the registers and Claim 19

* `grid`: claim `Grid`.
* `regEquiv`: a label of all the wires is a label of each register.
* `measureProb_eq`: the Born probability of an outcome is the squared amplitude.
* `claim19`: claim `Claim19`.
-/

namespace QCertBench.JORDANGRAD

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix

noncomputable section

variable {d n : ℕ}

/-! ## The grid -/

lemma gridPt_eq (b : Qubits n) : gridPt b = (toNat b : ℝ) / 2 ^ n - gridOffset n := by
  rw [gridPt, gridOffset]
  ring

lemma two_pow_mul_gridPt (b : Qubits n) :
    (2 : ℝ) ^ n * gridPt b = (toNat b : ℝ) - 2 ^ n * gridOffset n := by
  rw [gridPt_eq]
  field_simp

lemma gridOffset_nonneg (n : ℕ) : 0 ≤ gridOffset n := by
  have h : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [gridOffset]
  linarith

lemma gridOffset_lt (n : ℕ) : gridOffset n < 1 / 2 := by
  have : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
  rw [gridOffset]
  linarith

/-- `|x(b)| ≤ a`: the grid is symmetric around `0`. -/
lemma abs_gridPt_le (b : Qubits n) : |gridPt b| ≤ gridOffset n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hlt : (toNat b : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast toNat_lt b
  have hdiv : (toNat b : ℝ) / 2 ^ n ≤ 1 - 1 / 2 ^ n := by
    rw [div_le_iff₀ h2]
    field_simp
    linarith
  have h0 : 0 ≤ (toNat b : ℝ) / 2 ^ n := by positivity
  have hsplit : (1 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n / 2 := by
    rw [pow_succ]
    field_simp
  rw [gridPt_eq, abs_le, gridOffset]
  constructor <;> linarith

theorem grid : Grid := by
  intro n
  refine ⟨fun b b' h => QPE.toNat_injective ?_, fun b => ?_⟩
  · have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [gridPt_eq, gridPt_eq, sub_left_inj, div_left_inj' h2] at h
    exact_mod_cast h
  · have h := abs_le.1 (abs_gridPt_le b)
    have := gridOffset_lt n
    constructor <;> linarith

/-! ## Registers -/

/-- A label of all the wires is a label of each register. -/
def regEquiv (d n : ℕ) : Qubits (d * n) ≃ (Fin d → Qubits n) where
  toFun a := regOf a
  invFun p := fun w => p (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2
  left_inv a := by
    funext w
    show a (finProdFinEquiv ((finProdFinEquiv.symm w).1, (finProdFinEquiv.symm w).2)) = a w
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv p := by
    funext i ℓ
    show p (finProdFinEquiv.symm (finProdFinEquiv (i, ℓ))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, ℓ))).2 = p i ℓ
    rw [Equiv.symm_apply_apply]

lemma regEquiv_apply (a : Qubits (d * n)) : regEquiv d n a = regOf a := rfl

lemma regWire_ne {i j : Fin d} (h : i ≠ j) (ℓ ℓ' : Fin n) : regWire d n i ℓ ≠ regWire d n j ℓ' := by
  intro he
  have := finProdFinEquiv.injective he
  exact h (Prod.ext_iff.1 this).1

/-! ## Measurement -/

lemma measureProb_eq (χ : State (d * n)) (a : Qubits (d * n)) : measureProb χ a = ‖χ a‖ ^ 2 := by
  have hx : measProj (Function.Embedding.refl (Fin (d * n))) a χ = χ a • ket a := by
    ext x
    rw [measProj_apply, PiLp.smul_apply, ket_apply]
    by_cases h : x = a
    · subst h
      have h' : x ∘ (Function.Embedding.refl (Fin (d * n))) = x := rfl
      simp [h']
    · have h' : ¬ x ∘ (Function.Embedding.refl (Fin (d * n))) = a := h
      simp [h, h']
  rw [measureProb, prob, hx, norm_smul, norm_ket, mul_one]

lemma measureProb_nonneg (χ : State (d * n)) (a : Qubits (d * n)) : 0 ≤ measureProb χ a :=
  sq_nonneg _

lemma sum_measureProb {χ : State (d * n)} (h : ‖χ‖ = 1) : ∑ a, measureProb χ a = 1 := by
  simp_rw [measureProb_eq]
  rw [← EuclideanSpace.norm_sq_eq, h, one_pow]

/-- A global phase changes no probability. -/
lemma measureProb_smul {c : ℂ} (hc : ‖c‖ = 1) (χ : State (d * n)) (a : Qubits (d * n)) :
    measureProb (c • χ) a = measureProb χ a := by
  rw [measureProb_eq, measureProb_eq, PiLp.smul_apply, norm_smul, hc, one_mul]

lemma norm_exp_two_pi (v : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (v : ℂ))‖ = 1 :=
  QPE.norm_ex v

lemma norm_exp_mul_I (v : ℝ) : ‖Complex.exp ((v : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I v

/-! ## Claim 19 -/

lemma qftG_apply (k x : Qubits n) : qftG n k x = ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * gridPt x * gridPt k : ℝ) : ℂ)) :=
  rfl

/-- `star` of `e^{2πiv}` is `e^{-2πiv}`. -/
lemma star_exp_two_pi (v : ℝ) : star (Complex.exp (2 * Real.pi * Complex.I * (v : ℂ))) =
    Complex.exp (-(2 * Real.pi * Complex.I * (v : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

lemma conjTranspose_qftG_apply (k x : Qubits n) : (qftG n)ᴴ k x =
    ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(2 * Real.pi * Complex.I * (((2 : ℝ) ^ n * gridPt k * gridPt x : ℝ) : ℂ))) := by
  rw [conjTranspose_apply, qftG_apply, star_mul', star_exp_two_pi, star_inv₀, Complex.star_def,
    Complex.conj_ofReal]

lemma gridD_conjTranspose (n : ℕ) : (gridD n)ᴴ =
    Matrix.diagonal fun j : Qubits n =>
      Complex.exp (2 * Real.pi * Complex.I * ((gridOffset n * toNat j : ℝ) : ℂ)) := by
  rw [gridD, diagonal_conjTranspose]
  congr 1
  funext j
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

lemma gridD_mem_unitaryGroup (n : ℕ) : gridD n ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, gridD_conjTranspose, gridD,
    diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- The exponents of Claim 19, with the sign corrected (issue JG-1):
`2^n x k = j j'/2^n - a (j + j') + 2^n a²`. -/
lemma grid_exponent (x k : Qubits n) :
    (2 : ℝ) ^ n * gridPt x * gridPt k = (toNat k : ℝ) * toNat x / 2 ^ n -
      gridOffset n * ((toNat k : ℝ) + toNat x) + 2 ^ n * gridOffset n ^ 2 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [gridPt_eq, gridPt_eq]
  field_simp
  ring

lemma qftG_eq (n : ℕ) :
    qftG n = Complex.exp ((gridAngle n : ℂ) * Complex.I) • (gridD n * qftOp n * gridD n) := by
  ext k x
  rw [gridD, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, qftOp_apply, qftG_apply,
    smul_eq_mul, grid_exponent, DFT.root, ← Complex.exp_nat_mul]
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have e : Complex.exp ((gridAngle n : ℂ) * Complex.I) *
      (Complex.exp (-(2 * Real.pi * Complex.I * ((gridOffset n * toNat k : ℝ) : ℂ))) *
        (((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * Complex.exp (((toNat k * toNat x : ℕ) : ℂ) *
          (2 * Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ)))) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((gridOffset n * toNat x : ℝ) : ℂ)))) =
      ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * (Complex.exp ((gridAngle n : ℂ) * Complex.I) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((gridOffset n * toNat k : ℝ) : ℂ))) *
        Complex.exp (((toNat k * toNat x : ℕ) : ℂ) *
          (2 * Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ))) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((gridOffset n * toNat x : ℝ) : ℂ)))) := by
    ring
  rw [e, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  rw [gridAngle]
  push_cast
  field_simp
  ring

lemma star_exp_angle (θ : ℝ) : star (Complex.exp ((θ : ℂ) * Complex.I)) =
    Complex.exp (-((θ : ℂ) * Complex.I)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

lemma qftG_mem_unitaryGroup (n : ℕ) : qftG n ∈ unitaryGroup (Qubits n) ℂ := by
  rw [qftG_eq, mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, star_exp_angle, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_smul, ← star_eq_conjTranspose, ← mem_unitaryGroup_iff]
  exact mul_mem (mul_mem (gridD_mem_unitaryGroup n) qftOp_mem_unitaryGroup)
    (gridD_mem_unitaryGroup n)

lemma conjTranspose_qftG_mem_unitaryGroup (n : ℕ) : (qftG n)ᴴ ∈ unitaryGroup (Qubits n) ℂ := by
  rw [← star_eq_conjTranspose]
  exact Unitary.star_mem (qftG_mem_unitaryGroup n)

/-- The phase gate on wire `t` is the diagonal of `e^{iφ x_t}`. -/
lemma embed_wire1_phase (t : Fin n) (φ : ℝ) :
    embed (wire1 t) (Gate.phase φ).mat =
      Matrix.diagonal fun x : Qubits n => Complex.exp ((φ * ((x t : ℕ) : ℝ) : ℝ) * Complex.I) := by
  ext x y
  rw [embed_apply]
  have hw : ∀ z : Qubits n, z ∘ wire1 t = ![z t] := by
    intro z
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hmat : (Gate.phase φ).mat (x ∘ wire1 t) (y ∘ wire1 t) = phaseMat φ (x t) (y t) := by
    rw [hw, hw]
    exact op1_apply _ _ _
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (Agree.refl _ _), hmat, Matrix.diagonal_apply_eq]
    have hc : x t = 0 ∨ x t = 1 := by omega
    rcases hc with h | h <;> simp [phaseMat, h]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    by_cases ha : Agree (wire1 t) x y
    · rw [if_pos ha, hmat]
      have hne : x t ≠ y t := by
        intro he
        apply hxy
        funext j
        by_cases hj : j = t
        · rw [hj, he]
        · exact ha j fun i => by
            rw [Fin.fin_one_eq_zero i]
            exact fun h => hj h.symm
      have h1 : x t = 0 ∨ x t = 1 := by omega
      have h2 : y t = 0 ∨ y t = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all [phaseMat]
    · rw [if_neg ha]

lemma eval_phases_list (l : List (Fin n)) :
    Circuit.eval (fun _ g => g.mat) (l.map phaseInstr) =
      Matrix.diagonal fun x : Qubits n => (l.map fun t : Fin n => Complex.exp
        (((2 * Real.pi * (gridOffset n * 2 ^ (n - 1 - (t : ℕ)))) * ((x t : ℕ) : ℝ) : ℝ) *
          Complex.I)).prod := by
  induction l with
  | nil =>
    simp [Circuit.eval, Matrix.diagonal_one]
  | cons t l ih =>
    rw [List.map_cons, Circuit.eval_cons, ih, Instr.eval]
    show _ * embed (wire1 t) (Gate.phase _).mat = _
    rw [embed_wire1_phase, diagonal_mul_diagonal]
    congr 1
    funext x
    simp only [List.map_cons, List.prod_cons]
    ring

lemma eval_gridPhases (n : ℕ) :
    Circuit.eval (fun _ g => g.mat) (gridPhases n) = (gridD n)ᴴ := by
  rw [gridPhases, eval_phases_list, gridD_conjTranspose]
  congr 1
  funext x
  have hsum : ((List.finRange n).map fun t : Fin n => Complex.exp
      (((2 * Real.pi * (gridOffset n * 2 ^ (n - 1 - (t : ℕ)))) * ((x t : ℕ) : ℝ) : ℝ) *
        Complex.I)).prod = ∏ t : Fin n, Complex.exp
      (((2 * Real.pi * (gridOffset n * 2 ^ (n - 1 - (t : ℕ)))) * ((x t : ℕ) : ℝ) : ℝ) *
        Complex.I) := by
    rw [Fin.prod_univ_def]
  rw [hsum, ← Complex.exp_sum]
  congr 1
  have hT : ((toNat x : ℕ) : ℝ) = ∑ ℓ : Fin n, ((x ℓ : ℕ) : ℝ) * 2 ^ (n - 1 - (ℓ : ℕ)) := by
    simp [CIRCUIT.toNat]
  rw [hT, Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  ring

lemma eval_gridIQFT (n : ℕ) :
    Circuit.eval (fun _ g => g.mat) (gridIQFT n) =
      Complex.exp ((gridAngle n : ℂ) * Complex.I) • (qftG n)ᴴ := by
  obtain ⟨h1, h2, -⟩ := inverseCircuit n
  rw [gridIQFT, Circuit.eval_append, Circuit.eval_append, eval_gridPhases, h1, h2]
  conv_rhs => rw [qftG_eq]
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, smul_smul, star_exp_angle,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

theorem claim19 : Claim19 := by
  intro n
  refine ⟨qftG_mem_unitaryGroup n, fun x => ?_, fun x => ?_, qftG_eq n, eval_gridPhases n,
    eval_gridIQFT n⟩
  · rw [act_ket_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [qftG_apply, smul_smul]
  · rw [act_ket_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_qftG_apply, smul_smul]
    congr 3
    push_cast
    ring

end

end QCertBench.JORDANGRAD
