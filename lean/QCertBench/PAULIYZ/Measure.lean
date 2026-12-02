import QCertBench.PAULIYZ.YRule

/-!
# PAULIYZ: the measurements, their probabilities and the states after them

* `isProjMeas_pauliMeas`: `P^a_{j,±} = (1 ± σ_j^a)/2` form CIRCUIT's projective measurement.
* `prob_post_of_eq`: if `P_m ψ = c φ` with `‖φ‖ = 1`, `c ≠ 0`, then `prob = |c|²` and `post = (c/|c|) φ`.
* `yzMeasurement`: the `σ_z` and `σ_y` measurements: probability `1/2`, and the rules' states.
-/

namespace QCertBench.PAULIYZ

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP

noncomputable section

universe u

/-! ## The projectors -/

lemma sgn_mul_self (s : Fin 2) : sgn s * sgn s = 1 := by
  fin_cases s <;> simp [sgn]

lemma star_sgn (s : Fin 2) : star (sgn s) = sgn s := by
  fin_cases s <;> simp [sgn]

lemma pauliProj_mul_self (j : Fin 4) (s : Fin 2) : pauliProj j s * pauliProj j s = pauliProj j s := by
  rw [pauliProj, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, smul_mul_smul_comm, pauliMat_mul_self, sgn_mul_self, one_smul]
  module

lemma pauliProj_conjTranspose (j : Fin 4) (s : Fin 2) : (pauliProj j s)ᴴ = pauliProj j s := by
  rw [pauliProj, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    pauliMat_conjTranspose, star_sgn]
  congr 1
  norm_num

lemma pauliProj_add' (j : Fin 4) : pauliProj j 0 + pauliProj j 1 = 1 := by
  rw [pauliProj, pauliProj, ← smul_add]
  simp only [sgn, Fin.isValue, ite_true, one_smul, one_ne_zero, ite_false, neg_smul]
  rw [show (1 + pauliMat j + (1 + -pauliMat j) : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ) • 1 by
    rw [two_smul]; abel, smul_smul]
  norm_num

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **The measurement of `σ_j` at `a` is projective** (CIRCUIT's `IsProjMeas`). -/
theorem isProjMeas_pauliMeas (a : V) (j : Fin 4) : IsProjMeas (pauliMeas a j) := by
  refine ⟨fun s => isStarProjection_vact ?_ ?_, ?_⟩
  · rw [← onSite_mul, pauliProj_mul_self]
  · rw [← onSite_conjTranspose, pauliProj_conjTranspose]
  · rw [Fin.sum_univ_two, pauliMeas, pauliMeas, ← vact_add, ← onSite_add, pauliProj_add', onSite_one,
      vact_one]

/-! ## Probabilities and states -/

/-- If `P_m ψ = c φ` with `‖φ‖ = 1`, the outcome `m` has probability `|c|²` and leaves
`(c/|c|) φ`. -/
lemma prob_post_of_eq {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : M → E →L[ℂ] E) (ψ φ : E) (m : M) (c : ℂ) (hφ : ‖φ‖ = 1) (h : P m ψ = c • φ) :
    prob P ψ m = ‖c‖ ^ 2 ∧ post P ψ m = ((‖c‖ : ℂ)⁻¹ * c) • φ := by
  refine ⟨by rw [prob, h, norm_smul, hφ, mul_one], ?_⟩
  rw [post, h, norm_smul, hφ, mul_one, smul_smul]

lemma vEqUpToPhase_of_post {W : Type*} [Fintype W] [DecidableEq W] (c : ℂ) (hc : c ≠ 0)
    (φ : VState W) : VEqUpToPhase (((‖c‖ : ℂ)⁻¹ * c) • φ) φ := by
  refine ⟨(‖c‖ : ℂ)⁻¹ * c, ?_, rfl⟩
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]

lemma norm_withVertex (a : V) (φ : State 1) (χ : VState {b // b ≠ a}) :
    ‖withVertex a φ χ‖ = ‖φ‖ * ‖χ‖ := by
  rw [withVertex, LinearIsometryEquiv.norm_map, norm_vtensor, mul_comm]

lemma norm_xKet (s : Fin 2) : ‖xKet s‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  have hs : ‖sgn s‖ = 1 := by fin_cases s <;> simp [sgn]
  have : ∀ x : Qubits 1, ‖(xKet s) x‖ ^ 2 = 1 / 2 := by
    intro x
    simp only [xKet, PiLp.toLp_apply]
    split_ifs <;> simp [hs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

lemma norm_yKet (s : Fin 2) : ‖yKet s‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  have hs : ‖sgn s‖ = 1 := by fin_cases s <;> simp [sgn]
  have : ∀ x : Qubits 1, ‖(yKet s) x‖ ^ 2 = 1 / 2 := by
    intro x
    simp only [yKet, PiLp.toLp_apply]
    split_ifs <;> simp [hs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

lemma onSet_mem_unitaryGroup {W : Type*} [Fintype W] [DecidableEq W] (U : Finset W)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * Aᴴ = 1) : onSet U A ∈ unitaryGroup (VQubits W) ℂ := by
  rw [onSet]
  exact siteProd_mem_unitaryGroup fun b => by split_ifs <;> simp [hA]

lemma uZ_mem (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (s : Fin 2) :
    uZ G a s ∈ unitaryGroup (VQubits {b // b ≠ a}) ℂ := by
  rw [uZ]
  split_ifs
  · exact one_mem _
  · exact onSet_mem_unitaryGroup _ (by rw [pauliMat_conjTranspose, pauliMat_mul_self])

lemma uY_mem (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (s : Fin 2) :
    uY G a s ∈ unitaryGroup (VQubits {b // b ≠ a}) ℂ :=
  onSet_mem_unitaryGroup _ (expPauli_mul_conjTranspose _ _)

/-- The rules' states have norm `1`. -/
lemma norm_rule_state (a : V) (φ : State 1) (hφ : ‖φ‖ = 1) {U : VOp {b // b ≠ a}}
    (hU : U ∈ unitaryGroup (VQubits {b // b ≠ a}) ℂ) (G' : SimpleGraph {b // b ≠ a})
    [DecidableRel G'.Adj] : ‖withVertex a φ (vact U (graphState G'))‖ = 1 := by
  rw [norm_withVertex, hφ, norm_vact_of_mem hU, norm_graphState, mul_one]

/-! ## The `σ_z` and `σ_y` measurements -/

theorem zMeasurement (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (s : Fin 2) :
    prob (pauliMeas a 3) (graphState G) s = 1 / 2 ∧
      post (pauliMeas a 3) (graphState G) s =
        withVertex a (zKet s) (vact (uZ G a s) (graphState (deleteVertex G a))) := by
  obtain ⟨hp, hq⟩ := prob_post_of_eq (pauliMeas a 3) _ _ s _
    (norm_rule_state a (zKet s) (norm_ket _) (uZ_mem G a s) _) (zRule_apply G a s)
  refine ⟨?_, ?_⟩
  · rw [hp, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [hq, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Complex.ofReal_inv, inv_inv, mul_inv_cancel₀ (by simp), one_smul]

theorem yMeasurement (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (s : Fin 2) :
    prob (pauliMeas a 2) (graphState G) s = 1 / 2 ∧
      VEqUpToPhase (post (pauliMeas a 2) (graphState G) s)
        (withVertex a (yKet s) (vact (uY G a s) (graphState (deleteVertex (localComp G a) a)))) := by
  obtain ⟨c, hc, h⟩ := yRule_apply G a s
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc
    exact absurd hc.symm (by positivity)
  obtain ⟨hp, hq⟩ := prob_post_of_eq (pauliMeas a 2) _ _ s c
    (norm_rule_state a (yKet s) (norm_yKet s) (uY_mem G a s) _) h
  refine ⟨?_, ?_⟩
  · rw [hp, hc, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [hq]
    exact vEqUpToPhase_of_post c hc0 _

end

end QCertBench.PAULIYZ
