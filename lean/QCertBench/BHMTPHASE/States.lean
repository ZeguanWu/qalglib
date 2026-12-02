import QCertBench.BHMTPHASE.Geom
import QCertBench.BHMTPHASE.Statement
import QCertBench.DFT.Basic

/-!
# BHMTPHASE: the states `|S_M(ω)⟩`, `F_M` and the measurement

* the measurement in the computational basis of `EuclideanSpace ℂ (Fin M)` is projective, with
  `Prob(x) = |φ_x|²` (`BasisMeasurement`);
* `F_M|x⟩ = |S_M(x/M)⟩` and `‖S_M(ω)‖ = 1` (BHMT Definition 8);
* `⟨S_M(ω₀)|S_M(ω₁)⟩ = (1/M) ∑_y e^{2πi(ω₁ - ω₀)y}` (the proof of BHMT Lemma 10);
* the amplitude of `x` in `F_M^{-1}|S_M(ω)⟩` is `⟨S_M(x/M)|S_M(ω)⟩ = (1/M) ∑_y e^{2πi(ω - x/M)y}`
  (the first display of the proof of BHMT Theorem 11), and the outcome probabilities sum to `1`.

`F_M` is DFT's `dft M` (de Wolf §4.1), whose facts are in `QCertBench.DFT.Basic`.
-/

namespace QCertBench.BHMTPHASE

open QCertBench.CIRCUIT QCertBench.QPE Matrix
open scoped InnerProductSpace

noncomputable section

variable {M : ℕ}

/-! ## Matrices acting on `EuclideanSpace ℂ (Fin M)` -/

lemma clm_apply (A : Matrix (Fin M) (Fin M) ℂ) (φ : EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    toEuclideanCLM (𝕜 := ℂ) A φ i = ∑ j, A i j * φ j := by
  rw [show toEuclideanCLM (𝕜 := ℂ) A φ = WithLp.toLp 2 (A *ᵥ WithLp.ofLp φ) from
    Matrix.toEuclideanCLM_toLp A (WithLp.ofLp φ)]
  rfl

lemma clm_mul (A B : Matrix (Fin M) (Fin M) ℂ) :
    toEuclideanCLM (𝕜 := ℂ) (A * B) = toEuclideanCLM (𝕜 := ℂ) A * toEuclideanCLM (𝕜 := ℂ) B :=
  map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M)) A B

lemma clm_one : toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin M) (Fin M) ℂ) = 1 :=
  map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M))

lemma single_one_apply (x z : Fin M) :
    (EuclideanSpace.single x (1 : ℂ) : EuclideanSpace ℂ (Fin M)) z = if z = x then 1 else 0 := by
  simp [EuclideanSpace.single]

/-! ## The measurement in the computational basis -/

lemma basisMeas_apply (x : Fin M) (φ : EuclideanSpace ℂ (Fin M)) (z : Fin M) :
    basisMeas M x φ z = if z = x then φ x else 0 := by
  rw [basisMeas, clm_apply]
  by_cases h : z = x
  · subst h
    rw [Finset.sum_eq_single z]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Ne.symm h]

lemma prob_basisMeas (φ : EuclideanSpace ℂ (Fin M)) (x : Fin M) :
    prob (basisMeas M) φ x = ‖φ x‖ ^ 2 := by
  rw [prob, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single x]
  · rw [show (basisMeas M x φ).ofLp x = basisMeas M x φ x from rfl, basisMeas_apply,
      ite_eq_left rfl]
  · intro z _ hz
    rw [show (basisMeas M x φ).ofLp z = basisMeas M x φ z from rfl, basisMeas_apply,
      ite_eq_right hz, norm_zero]
    norm_num
  · simp

lemma sum_single_self : ∑ x : Fin M, Matrix.single x x (1 : ℂ) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h' => h (h'.1.symm.trans h'.2)

lemma isProjMeas_basisMeas : IsProjMeas (basisMeas M) := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [isStarProjection_iff]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, basisMeas, ← clm_mul, Matrix.single_mul_single_same, mul_one]
    · rw [IsSelfAdjoint, basisMeas,
        ← map_star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M)), Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_single, star_one]
  · simp only [basisMeas]
    rw [← map_sum (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin M)), sum_single_self, clm_one]

theorem basisMeasurement : BasisMeasurement :=
  fun _ => ⟨isProjMeas_basisMeas, prob_basisMeas⟩

/-! ## `|S_M(ω)⟩` and `F_M` (Definition 8) -/

lemma fourierState_apply (ω : ℝ) (y : Fin M) :
    fourierState M ω y = DFT.scale M * ex (ω * (y : ℕ)) :=
  rfl

/-- `ω_M^n = e(n/M)`. -/
lemma root_pow (M n : ℕ) : DFT.root M ^ n = ex ((n : ℝ) / M) := by
  rw [DFT.root, ← Complex.exp_nat_mul]
  unfold ex
  congr 1
  push_cast
  ring

/-- Column `x` of `F_M` is `|S_M(x/M)⟩`. -/
lemma dft_apply_eq (x j : Fin M) : DFT.dft M j x = fourierState M ((x : ℕ) / M) j := by
  rw [DFT.dft_apply, root_pow, fourierState_apply]
  congr 2
  push_cast
  ring

/-- BHMT Definition 8: `F_M|x⟩ = |S_M(x/M)⟩`. -/
lemma dft_single (x : Fin M) :
    toEuclideanCLM (𝕜 := ℂ) (DFT.dft M) (EuclideanSpace.single x 1) =
      fourierState M ((x : ℕ) / M) := by
  ext j
  rw [clm_apply, Finset.sum_eq_single x]
  · rw [single_one_apply, ite_eq_left rfl, mul_one]
    exact dft_apply_eq x j
  · intro k _ hk
    rw [single_one_apply, ite_eq_right hk, mul_zero]
  · simp

lemma norm_fourierState (hM : 0 < M) (ω : ℝ) : ‖fourierState M ω‖ = 1 := by
  have h : ‖fourierState M ω‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have e : ∀ y : Fin M, ‖(fourierState M ω).ofLp y‖ ^ 2 = (M : ℝ)⁻¹ := by
      intro y
      rw [show (fourierState M ω).ofLp y = fourierState M ω y from rfl, fourierState_apply,
        norm_mul, norm_ex, mul_one, DFT.norm_scale, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg M)]
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hM.ne')
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_one]

theorem definition8 : Definition8 :=
  fun _ hM => ⟨fun ω _ _ => norm_fourierState hM ω, dft_single⟩

/-! ## Overlaps (the proof of Lemma 10) -/

/-- `⟨S_M(ω₀)|S_M(ω₁)⟩ = (1/M) ∑_{y<M} e^{2πi(ω₁ - ω₀)y}`. -/
lemma inner_fourierState (ω₀ ω₁ : ℝ) :
    ⟪fourierState M ω₀, fourierState M ω₁⟫_ℂ = geoM M (ω₁ - ω₀) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have e : ∀ y : Fin M, (fourierState M ω₁).ofLp y * star ((fourierState M ω₀).ofLp y) =
      (M : ℂ)⁻¹ * ex (ω₁ - ω₀) ^ (y : ℕ) := by
    intro y
    rw [show (fourierState M ω₁).ofLp y = fourierState M ω₁ y from rfl,
      show (fourierState M ω₀).ofLp y = fourierState M ω₀ y from rfl, fourierState_apply,
      fourierState_apply, star_mul', DFT.star_scale, star_ex, ex_pow]
    calc DFT.scale M * ex (ω₁ * (y : ℕ)) * (DFT.scale M * ex (-(ω₀ * (y : ℕ))))
        = (DFT.scale M * DFT.scale M) * (ex (ω₁ * (y : ℕ)) * ex (-(ω₀ * (y : ℕ)))) := by ring
      _ = (M : ℂ)⁻¹ * ex ((y : ℕ) * (ω₁ - ω₀)) := by
          rw [DFT.scale_mul_scale, ← ex_add]
          congr 2
          ring
  simp only [dotProduct, Pi.star_apply]
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun y => ex (ω₁ - ω₀) ^ y) M]
  rfl

/-! ## The outcome probabilities (the proof of Theorem 11) -/

lemma inv_dft_apply (x j : Fin M) : (DFT.dft M)⁻¹ x j = star (DFT.dft M j x) := by
  rw [DFT.inv_dft, conjTranspose_apply]

/-- The amplitude of `x` in `F_M^{-1}|S_M(ω)⟩` is `⟨S_M(x/M)|S_M(ω)⟩`. -/
lemma inv_dft_fourierState_apply (ω : ℝ) (x : Fin M) :
    toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (fourierState M ω) x =
      ⟪fourierState M ((x : ℕ) / M), fourierState M ω⟫_ℂ := by
  rw [clm_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inv_dft_apply, dft_apply_eq, mul_comm]

lemma inv_dft_fourierState_apply_geoM (ω : ℝ) (x : Fin M) :
    toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (fourierState M ω) x = geoM M (ω - (x : ℕ) / M) := by
  rw [inv_dft_fourierState_apply, inner_fourierState]

lemma outcomeProb_eq_inner (ω : ℝ) (x : Fin M) :
    outcomeProb M ω x = ‖⟪fourierState M ((x : ℕ) / M), fourierState M ω⟫_ℂ‖ ^ 2 := by
  rw [outcomeProb, prob_basisMeas, inv_dft_fourierState_apply]

lemma outcomeProb_eq_geoM (ω : ℝ) (x : Fin M) :
    outcomeProb M ω x = ‖geoM M (ω - (x : ℕ) / M)‖ ^ 2 := by
  rw [outcomeProb_eq_inner, inner_fourierState]

lemma outcomeProb_nonneg (ω : ℝ) (x : Fin M) : 0 ≤ outcomeProb M ω x :=
  sq_nonneg _

lemma inv_dft_mem_unitary (M : ℕ) : (DFT.dft M)⁻¹ ∈ unitaryGroup (Fin M) ℂ := by
  rw [DFT.inv_dft, ← star_eq_conjTranspose]
  exact Unitary.star_mem (DFT.dft_mem_unitaryGroup M)

/-- The outcome probabilities sum to `1`: `F_M^{-1}` keeps the norm of the unit vector
`|S_M(ω)⟩`. -/
lemma sum_outcomeProb (hM : 0 < M) (ω : ℝ) : ∑ x : Fin M, outcomeProb M ω x = 1 := by
  have hn : ‖toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (fourierState M ω)‖ = 1 := by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary
      (Unitary.map_mem (toEuclideanCLM (𝕜 := ℂ) (n := Fin M)) (inv_dft_mem_unitary M)),
      norm_fourierState hM]
  have h := EuclideanSpace.norm_sq_eq (toEuclideanCLM (𝕜 := ℂ) (DFT.dft M)⁻¹ (fourierState M ω))
  rw [hn, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [outcomeProb, prob_basisMeas]

end

end QCertBench.BHMTPHASE
