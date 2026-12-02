import QCertBench.AE.Eigen

/-!
# AE: the displays of the proof of BHMT Theorem 12

On an eigenvector of `Q` with eigenvalue `e^{2πıω}`, steps 2–3 give `|S_M(ω)⟩` in the first register
(`step3_eigen`), and `F_M⁻¹` gives BHMT's state. By linearity and `eq6` we get the proof's displays;
`prob_firstMeas_two` gives the equally weighted mixture. The same with one eigenvector for `a = 0`
and `a = 1`.
-/

namespace QCertBench.AE

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped Kronecker InnerProductSpace

noncomputable section

variable {M n : ℕ}

lemma pair_add_right (φ : EuclideanSpace ℂ (Fin M)) (u v : State n) :
    pair φ (u + v) = pair φ u + pair φ v := by
  ext p
  simp [pair_apply, mul_add]

lemma pair_smul_right (φ : EuclideanSpace ℂ (Fin M)) (c : ℂ) (u : State n) :
    pair φ (c • u) = c • pair φ u := by
  ext p
  simp [pair_apply]
  ring

lemma pair_sub_right (φ : EuclideanSpace ℂ (Fin M)) (u v : State n) :
    pair φ (u - v) = pair φ u - pair φ v := by
  ext p
  simp [pair_apply, mul_sub]

lemma fourierState_eq (ω : ℝ) (j : Fin M) :
    BHMTPHASE.fourierState M ω j = ((Real.sqrt M : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * ((ω * (j : ℕ) : ℝ) : ℂ)) :=
  rfl

/-- `F_M|0⟩ = |S_M(0)⟩`. -/
lemma dft_zero [NeZero M] :
    toEuclideanCLM (𝕜 := ℂ) (DFT.dft M) (EuclideanSpace.single (0 : Fin M) 1) =
      BHMTPHASE.fourierState M 0 := by
  have h := BHMTPHASE.dft_single (M := M) (0 : Fin M)
  rw [h]
  simp

/-- Steps 2–3 on `|0⟩|u⟩`, for an eigenvector `u` of `V` with eigenvalue `e^{2πıω}`. -/
lemma step3_eigen [NeZero M] {V : Op n} {u : State n} {ω : ℝ}
    (h : act V u = Complex.exp (2 * Real.pi * Complex.I * ω) • u) :
    jointAct (lambdaOp M V) (jointAct (DFT.dft M ⊗ₖ (1 : Op n))
        (pair (EuclideanSpace.single 0 1) u)) =
      pair (BHMTPHASE.fourierState M ω) u := by
  rw [jointAct_kron_pair, dft_zero, lambda_pair_eigen h]
  congr 1
  ext j
  simp only [fourierState_eq]
  rw [← Complex.exp_nat_mul]
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  congr 2
  push_cast
  ring

/-- `Est_Amp`'s state in terms of the state after step 3. -/
lemma estAmpState_eq [NeZero M] (U : Op n) (χ : Qubits n → Fin 2) :
    estAmpState M U χ =
      jointAct ((DFT.dft M)⁻¹ ⊗ₖ (1 : Op n)) (jointAct (lambdaOp M (iterOp U χ))
        (jointAct (DFT.dft M ⊗ₖ (1 : Op n)) (pair (EuclideanSpace.single 0 1) (act U (ket 0))))) := by
  rw [estAmpState, estAmpOp, jointAct_mul, jointAct_mul]

/-- `‖(F_M⁻¹|S_M(ω)⟩)_y‖²` is BHMTPHASE's `Prob(X = y)`. -/
lemma outcomeProb_eq_norm (ω : ℝ) (y : Fin M) :
    BHMTPHASE.outcomeProb M ω y =
      ‖toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (BHMTPHASE.fourierState M ω) y‖ ^ 2 := by
  rw [BHMTPHASE.outcomeProb, BHMTPHASE.prob_basisMeas]

/-! ## `0 < a < 1` -/

section Plane

variable {U : Op n} {χ : Qubits n → Fin 2} {θ : ℝ}

/-- `e^{ı2θ} = e^{2πı(θ/π)}`. -/
lemma exp_plus (θ : ℝ) : Complex.exp (Complex.I * (2 * θ : ℝ)) =
    Complex.exp (2 * Real.pi * Complex.I * ((θ / Real.pi : ℝ) : ℂ)) := by
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- `e^{−ı2θ} = e^{2πı(1 − θ/π)}`. -/
lemma exp_minus (θ : ℝ) : Complex.exp (-Complex.I * (2 * θ : ℝ)) =
    Complex.exp (2 * Real.pi * Complex.I * ((1 - θ / Real.pi : ℝ) : ℂ)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h : 2 * Real.pi * Complex.I * ((1 - θ / Real.pi : ℝ) : ℂ) =
      -Complex.I * (2 * θ : ℝ) + 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The coefficients of Eq. (6) have squared norm `1/2`. -/
lemma norm_coeff_sq (x : ℝ) :
    ‖(-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * (x : ℝ))‖ ^ 2 = 1 / 2 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h2, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

lemma norm_coeff_sq' (x : ℝ) :
    ‖(-Complex.I / ((Real.sqrt 2 : ℝ) : ℂ)) * -Complex.exp (-Complex.I * (x : ℝ))‖ ^ 2 = 1 / 2 := by
  have h : -Complex.I * ((x : ℝ) : ℂ) = Complex.I * ((-x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [mul_neg, norm_neg, h]
  exact norm_coeff_sq (-x)

theorem proofDisplays : ProofDisplays := by
  intro n U χ hU ha0 ha1 θ hθ hθ0 hθ1 M _
  obtain ⟨g, b, h⟩ := exists_planeData hU ha0 ha1 hθ hθ0 hθ1
  set ψp := eigenPlus χ (act U (ket 0)) with hψp
  set ψm := eigenMinus χ (act U (ket 0)) with hψm
  set c : ℂ := -Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) with hc
  set E : ℂ := Complex.exp (Complex.I * (θ : ℝ)) with hE
  set E' : ℂ := Complex.exp (-Complex.I * (θ : ℝ)) with hE'
  have hp : act (iterOp U χ) ψp =
      Complex.exp (2 * Real.pi * Complex.I * ((θ / Real.pi : ℝ) : ℂ)) • ψp := by
    rw [← exp_plus]
    exact h.eigen_plus hU
  have hm : act (iterOp U χ) ψm =
      Complex.exp (2 * Real.pi * Complex.I * ((1 - θ / Real.pi : ℝ) : ℂ)) • ψm := by
    rw [← exp_minus]
    exact h.eigen_minus hU
  have hpair : pair (EuclideanSpace.single (0 : Fin M) 1) (act U (ket 0)) =
      c • (E • pair (EuclideanSpace.single 0 1) ψp - E' • pair (EuclideanSpace.single 0 1) ψm) := by
    conv_lhs => rw [h.eq6]
    rw [pair_smul_right, pair_sub_right, pair_smul_right, pair_smul_right]
  have hstep3 : jointAct (lambdaOp M (iterOp U χ)) (jointAct (DFT.dft M ⊗ₖ (1 : Op n))
        (pair (EuclideanSpace.single 0 1) (act U (ket 0)))) =
      c • (E • pair (BHMTPHASE.fourierState M (θ / Real.pi)) ψp -
        E' • pair (BHMTPHASE.fourierState M (1 - θ / Real.pi)) ψm) := by
    rw [hpair]
    simp only [map_smul, map_sub]
    rw [step3_eigen hp, step3_eigen hm]
  have hstep4 : estAmpState M U χ =
      c • (E • pair (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹
          (BHMTPHASE.fourierState M (θ / Real.pi))) ψp -
        E' • pair (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹
          (BHMTPHASE.fourierState M (1 - θ / Real.pi))) ψm) := by
    rw [estAmpState_eq, hstep3]
    simp only [map_smul, map_sub]
    rw [jointAct_kron_pair, jointAct_kron_pair]
  refine ⟨hstep3, hstep4, fun y => ?_⟩
  have hform : estAmpState M U χ =
      (c * E) • pair (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹
          (BHMTPHASE.fourierState M (θ / Real.pi))) ψp +
        (c * -E') • pair (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹
          (BHMTPHASE.fourierState M (1 - θ / Real.pi))) ψm := by
    rw [hstep4]
    module
  rw [estAmpProb, hform, prob_firstMeas_two _ _ _ _ h.norm_plus h.norm_minus h.inner_plus_minus,
    norm_coeff_sq, norm_coeff_sq', ← outcomeProb_eq_norm, ← outcomeProb_eq_norm]

end Plane

/-! ## The symmetry step -/

lemma estimate_mirror [NeZero M] (y : Fin M) : estimate M (mirror y : Fin M) = estimate M y := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  by_cases hy : (y : ℕ) = 0
  · have : (mirror y : ℕ) = 0 := by
      show (M - (y : ℕ)) % M = 0
      rw [hy, Nat.sub_zero, Nat.mod_self]
    rw [this, hy]
  · have hlt : M - (y : ℕ) < M := Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne M)) (Nat.pos_of_ne_zero hy)
    have h1 : (mirror y : ℕ) = M - (y : ℕ) := Nat.mod_eq_of_lt hlt
    rw [h1, estimate, estimate, Nat.cast_sub y.isLt.le]
    have : Real.pi * (((M : ℝ) - ((y : ℕ) : ℝ)) / M) = Real.pi - Real.pi * (((y : ℕ) : ℝ) / M) := by
      field_simp
    rw [this, Real.sin_pi_sub]

theorem mirror_claim : Mirror := by
  intro M _ ω _ _ y
  refine ⟨?_, estimate_mirror y⟩
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [BHMTPHASE.outcomeProb_eq_geoM, BHMTPHASE.outcomeProb_eq_geoM]
  congr 1
  by_cases hy : (y : ℕ) = 0
  · have h0 : (mirror y : ℕ) = 0 := by
      show (M - (y : ℕ)) % M = 0
      rw [hy, Nat.sub_zero, Nat.mod_self]
    rw [h0, hy]
    have e : 1 - ω - ((0 : ℕ) : ℝ) / M = -(ω - ((0 : ℕ) : ℝ) / M) + ((1 : ℤ) : ℝ) := by
      push_cast
      ring
    rw [e, BHMTPHASE.geoM_add_int, BHMTPHASE.norm_geoM_neg]
  · have hlt : M - (y : ℕ) < M := Nat.sub_lt hM0 (Nat.pos_of_ne_zero hy)
    have h1 : (mirror y : ℕ) = M - (y : ℕ) := Nat.mod_eq_of_lt hlt
    rw [h1, Nat.cast_sub y.isLt.le]
    have e : ω - ((M : ℝ) - ((y : ℕ) : ℝ)) / M = -(1 - ω - ((y : ℕ) : ℝ) / M) := by
      field_simp
      ring
    rw [e, BHMTPHASE.norm_geoM_neg]

/-! ## `a = 0` and `a = 1` -/

theorem degenerate : Degenerate := by
  intro n U χ hU
  have hψ1 := AA.norm_act_ket_zero hU
  constructor
  · intro ha
    have hit := iter_eq_of_goodProb_zero hU ha
    refine ⟨hit, fun M _ => ?_⟩
    have he : act (iterOp U χ) (act U (ket 0)) =
        Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) • act U (ket 0) := by
      rw [hit]
      simp
    have hstate : estAmpState M U χ =
        pair (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (BHMTPHASE.fourierState M 0)) (act U (ket 0)) := by
      rw [estAmpState_eq, step3_eigen he, jointAct_kron_pair]
    refine ⟨hstate, fun y => ?_⟩
    rw [estAmpProb, hstate, prob_firstMeas_one _ hψ1, outcomeProb_eq_norm]
  · intro ha
    have hit := iter_eq_of_goodProb_one hU ha
    refine ⟨hit, fun M _ => ?_⟩
    have he : act (iterOp U χ) (act U (ket 0)) =
        Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) • act U (ket 0) := by
      rw [hit]
      have : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
        push_cast
        ring
      rw [this, Complex.exp_pi_mul_I]
      simp
    have hstate : estAmpState M U χ =
        pair (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (BHMTPHASE.fourierState M (1 / 2)))
          (act U (ket 0)) := by
      rw [estAmpState_eq, step3_eigen he, jointAct_kron_pair]
    refine ⟨hstate, fun y => ?_⟩
    rw [estAmpProb, hstate, prob_firstMeas_one _ hψ1, outcomeProb_eq_norm]

/-! ## Eq. (14) -/

theorem lambda14 : Lambda14 := by
  intro M n V _
  refine ⟨fun j u => lambda_single V j u, fun u ω h j => ?_⟩
  rw [lambda_single, act_pow_eigen h, pair_smul_right]
  congr 1
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end

end QCertBench.AE
