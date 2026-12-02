import QCertBench.AE.Statement
import QCertBench.BHMTPHASE.Main
import QCertBench.AA.Main

/-!
# AE: the two registers of `Est_Amp`, for every `M`

The states `|φ⟩|u⟩`, the operators `A ⊗ I` and `Λ_M(V)` on them (BHMT Eq. (14)), and the measurement
of the first register. The main facts are `lambda_pair_eigen` (phase kickback for every `M`) and
`prob_firstMeas_two` (for orthonormal `u₁, u₂`, the state `b₁|φ₁⟩|u₁⟩ + b₂|φ₂⟩|u₂⟩` gives the outcome
`y` with probability `|b₁|²|φ₁(y)|² + |b₂|²|φ₂(y)|²`, BHMT's "tracing out the second register").
-/

namespace QCertBench.AE

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped Kronecker InnerProductSpace ComplexConjugate

noncomputable section

variable {M n : ℕ}

lemma jointAct_apply (A : JointOp M n) (φ : JointState M n) (p : Fin M × Qubits n) :
    jointAct A φ p = ∑ q, A p q * φ q := by
  rw [jointAct, show toEuclideanCLM (𝕜 := ℂ) A φ = WithLp.toLp 2 (A *ᵥ WithLp.ofLp φ) from
    Matrix.toEuclideanCLM_toLp A (WithLp.ofLp φ)]
  rfl

lemma pair_apply (φ : EuclideanSpace ℂ (Fin M)) (u : State n) (p : Fin M × Qubits n) :
    pair φ u p = φ p.1 * u p.2 :=
  rfl

lemma jointAct_mul (A B : JointOp M n) (φ : JointState M n) :
    jointAct (A * B) φ = jointAct A (jointAct B φ) := by
  show (toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Qubits n) (A * B)) φ = _
  rw [map_mul]
  rfl

lemma clm_apply' (A : Matrix (Fin M) (Fin M) ℂ) (φ : EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    toEuclideanCLM (𝕜 := ℂ) A φ i = ∑ j, A i j * φ j :=
  BHMTPHASE.clm_apply A φ i

/-- `(A ⊗ I)|φ⟩|u⟩ = (A|φ⟩)|u⟩`. -/
lemma jointAct_kron_pair (A : Matrix (Fin M) (Fin M) ℂ) (φ : EuclideanSpace ℂ (Fin M))
    (u : State n) :
    jointAct (A ⊗ₖ (1 : Op n)) (pair φ u) = pair (toEuclideanCLM (𝕜 := ℂ) A φ) u := by
  ext ⟨j, z⟩
  rw [jointAct_apply, pair_apply, clm_apply', Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single z]
  · simp [pair_apply, kroneckerMap_apply, one_apply]
    ring
  · intro w _ hw
    simp [kroneckerMap_apply, one_apply, Ne.symm hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `Λ_M(V)` on `∑_j φ_j |j⟩|u⟩`: the second register of label `j` gets `V^j`. -/
lemma lambda_apply (V : Op n) (Φ : JointState M n) (j : Fin M) (z : Qubits n) :
    jointAct (lambdaOp M V) Φ (j, z) = ∑ w, (V ^ (j : ℕ)) z w * Φ (j, w) := by
  rw [jointAct_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [lambdaOp]
  · intro i _ hi
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [lambdaOp, Ne.symm hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- BHMT Eq. (14) on `|φ⟩|u⟩`. -/
lemma lambda_pair (V : Op n) (φ : EuclideanSpace ℂ (Fin M)) (u : State n) (j : Fin M)
    (z : Qubits n) :
    jointAct (lambdaOp M V) (pair φ u) (j, z) = φ j * act (V ^ (j : ℕ)) u z := by
  rw [lambda_apply, act_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pair_apply]
  ring

lemma act_pow_eigen {V : Op n} {u : State n} {c : ℂ} (h : act V u = c • u) (j : ℕ) :
    act (V ^ j) u = c ^ j • u := by
  induction j with
  | zero => simp [act_one]
  | succ j ih =>
    rw [pow_succ, AA.act_mul_apply, h, map_smul, ih, smul_smul, pow_succ, mul_comm]

/-- Phase kickback for every `M`: on an eigenvector, `Λ_M(V)` multiplies the amplitude of `|j⟩` by
`c^j`. -/
lemma lambda_pair_eigen {V : Op n} {u : State n} {c : ℂ} (h : act V u = c • u)
    (φ : EuclideanSpace ℂ (Fin M)) :
    jointAct (lambdaOp M V) (pair φ u) =
      pair (WithLp.toLp 2 fun j : Fin M => φ j * c ^ (j : ℕ)) u := by
  ext ⟨j, z⟩
  rw [lambda_pair, act_pow_eigen h, pair_apply]
  simp
  ring

/-! ## Basis states -/

lemma single_apply' (j i : Fin M) :
    (EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ (Fin M)) i = if i = j then 1 else 0 :=
  BHMTPHASE.single_one_apply j i

/-- BHMT Eq. (14). -/
lemma lambda_single (V : Op n) (j : Fin M) (u : State n) :
    jointAct (lambdaOp M V) (pair (EuclideanSpace.single j 1) u) =
      pair (EuclideanSpace.single j 1) (act (V ^ (j : ℕ)) u) := by
  ext ⟨i, z⟩
  rw [lambda_pair, pair_apply]
  simp only [single_apply']
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-! ## The measurement of the first register -/

lemma firstMeas_apply (y : Fin M) (Φ : JointState M n) (p : Fin M × Qubits n) :
    firstMeas M n y Φ p = if p.1 = y then Φ p else 0 := by
  obtain ⟨j, z⟩ := p
  rw [firstMeas, jointAct_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single z]
    · by_cases h : j = y
      · subst h
        simp [kroneckerMap_apply, one_apply]
      · simp [kroneckerMap_apply, one_apply, h, Ne.symm h]
    · intro w _ hw
      simp [kroneckerMap_apply, one_apply, Ne.symm hw]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [kroneckerMap_apply, Ne.symm hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Born's rule for the first register. -/
lemma prob_firstMeas (Φ : JointState M n) (y : Fin M) :
    prob (firstMeas M n) Φ y = ∑ z : Qubits n, ‖Φ (y, z)‖ ^ 2 := by
  rw [prob, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single y]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [firstMeas_apply, ite_eq_left rfl]
  · intro i _ hi
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [firstMeas_apply, ite_eq_right hi, norm_zero]
    norm_num
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sum_single_kron :
    ∑ y : Fin M, (Matrix.single y y (1 : ℂ) ⊗ₖ (1 : Op n)) = 1 := by
  ext ⟨i, z⟩ ⟨j, w⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [kroneckerMap_apply, single_apply, one_apply, Prod.ext_iff]
    by_cases h : i = j <;> by_cases h' : z = w <;> simp [h, h']
  · intro y _ hy
    simp [kroneckerMap_apply, hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem firstMeasurement : FirstMeasurement := by
  intro M n
  refine ⟨⟨fun y => ?_, ?_⟩, prob_firstMeas⟩
  · rw [isStarProjection_iff]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      ext Φ p
      show firstMeas M n y (firstMeas M n y Φ) p = _
      rw [firstMeas_apply, firstMeas_apply]
      split_ifs <;> rfl
    · rw [IsSelfAdjoint, firstMeas, jointAct,
        ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Qubits n)),
        star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, conjTranspose_single,
        star_one]
  · simp only [firstMeas, jointAct]
    rw [← map_sum (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M × Qubits n)), sum_single_kron, map_one]

/-! ## Two orthonormal vectors in the second register -/

/-- The second register of `b₁|φ₁⟩|u₁⟩ + b₂|φ₂⟩|u₂⟩` when the first is `y`. -/
lemma sum_norm_two (b₁ b₂ : ℂ) (φ₁ φ₂ : EuclideanSpace ℂ (Fin M)) (u₁ u₂ : State n) (y : Fin M) :
    ∑ z : Qubits n, ‖(b₁ • pair φ₁ u₁ + b₂ • pair φ₂ u₂) (y, z)‖ ^ 2 =
      ‖(b₁ * φ₁ y) • u₁ + (b₂ * φ₂ y) • u₂‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 2
  simp [pair_apply]
  ring

/-- `‖c₁u₁ + c₂u₂‖² = |c₁|² + |c₂|²` for orthonormal `u₁, u₂`. -/
lemma norm_comb_sq {u₁ u₂ : State n} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h12 : ⟪u₁, u₂⟫_ℂ = 0)
    (c₁ c₂ : ℂ) : ‖c₁ • u₁ + c₂ • u₂‖ ^ 2 = ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 := by
  have h0 : ⟪c₁ • u₁, c₂ • u₂⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, h12, mul_zero, mul_zero]
  have h := norm_add_sq (𝕜 := ℂ) (c₁ • u₁) (c₂ • u₂)
  rw [h0] at h
  simp only [map_zero, mul_zero, add_zero, norm_smul, h1, h2, mul_one] at h
  linarith

/-- BHMT's "tracing out the second register in the eigenvector basis". -/
lemma prob_firstMeas_two (b₁ b₂ : ℂ) (φ₁ φ₂ : EuclideanSpace ℂ (Fin M)) {u₁ u₂ : State n}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h12 : ⟪u₁, u₂⟫_ℂ = 0) (y : Fin M) :
    prob (firstMeas M n) (b₁ • pair φ₁ u₁ + b₂ • pair φ₂ u₂) y =
      ‖b₁‖ ^ 2 * ‖φ₁ y‖ ^ 2 + ‖b₂‖ ^ 2 * ‖φ₂ y‖ ^ 2 := by
  rw [prob_firstMeas, sum_norm_two, norm_comb_sq h1 h2 h12, norm_mul, norm_mul, mul_pow, mul_pow]

/-- One unit vector in the second register. -/
lemma prob_firstMeas_one (φ : EuclideanSpace ℂ (Fin M)) {u : State n} (h : ‖u‖ = 1) (y : Fin M) :
    prob (firstMeas M n) (pair φ u) y = ‖φ y‖ ^ 2 := by
  rw [prob_firstMeas]
  have : ∀ z, ‖pair φ u (y, z)‖ ^ 2 = ‖φ y‖ ^ 2 * ‖u z‖ ^ 2 := by
    intro z
    rw [pair_apply, norm_mul, mul_pow]
  simp_rw [this]
  rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, h]
  ring

end

end QCertBench.AE
