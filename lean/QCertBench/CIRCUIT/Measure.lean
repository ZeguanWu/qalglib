import QCertBench.CIRCUIT.Gates

/-!
# CIRCUIT: measurement and postselection

Proves the claims `BornRule`, `RegisterMeasurement` and `Postselection` of
`QCertBench.CIRCUIT.Statement`, and the measurement part of `FlagMeasurement`
(`flag_measurement_outcomes`). The runs part is in `QCertBench.CIRCUIT.Runs`.
-/

namespace QCertBench.CIRCUIT

open Matrix
open scoped Kronecker InnerProductSpace

noncomputable section

/-! ## Projective measurements on any inner product space -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma starProj_apply_apply {P : E →L[ℂ] E} (hP : IsStarProjection P) (φ : E) :
    P (P φ) = P φ := by
  have h := ((isStarProjection_iff P).1 hP).1
  exact congrArg (fun Q : E →L[ℂ] E => Q φ) h

lemma starProj_adjoint_eq {P : E →L[ℂ] E} (hP : IsStarProjection P) :
    ContinuousLinearMap.adjoint P = P := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact ((isStarProjection_iff P).1 hP).2

/-- `⟨φ, Pφ⟩ = ‖Pφ‖²` for an orthogonal projection. -/
lemma starProj_inner_apply_self {P : E →L[ℂ] E} (hP : IsStarProjection P) (φ : E) :
    ⟪φ, P φ⟫_ℂ = ⟪P φ, P φ⟫_ℂ := by
  conv_lhs => rw [← starProj_apply_apply hP φ]
  rw [← ContinuousLinearMap.adjoint_inner_left, starProj_adjoint_eq hP]

theorem born_rule : BornRule.{u} := by
  intro E _ _ _ M _ P φ hP hφ
  have hprob : ∀ m, prob P φ m = RCLike.re ⟪φ, P m φ⟫_ℂ := fun m => by
    rw [starProj_inner_apply_self (hP.1 m), inner_self_eq_norm_sq, prob]
  refine ⟨hprob, ?_, fun m hm => ?_⟩
  · simp_rw [hprob, ← map_sum, ← inner_sum, ← _root_.sum_apply, hP.2,
      one_apply_eq_self, inner_self_eq_norm_sq, hφ, one_pow]
  · have hne : ‖P m φ‖ ≠ 0 := fun h => hm (by rw [prob, h]; ring)
    refine ⟨?_, ?_⟩
    · rw [post, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hne]
    · rw [post, map_smul, starProj_apply_apply (hP.1 m)]

end General

/-! ## Measuring wires of a register -/

lemma measProj_eq {m n : ℕ} (w : Fin m ↪ Fin n) (a : Qubits m) :
    measProj w a = act (embed w (proj a)) :=
  rfl

lemma measProj_isStarProjection {m n : ℕ} (w : Fin m ↪ Fin n) (a : Qubits m) :
    IsStarProjection (measProj w a) := by
  rw [isStarProjection_iff, measProj_eq]
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← act_mul, ← embed_mul, proj_mul_self]
  · rw [IsSelfAdjoint, star_act, ← embed_conjTranspose, proj_conjTranspose]

lemma isProjMeas_measProj {m n : ℕ} (w : Fin m ↪ Fin n) : IsProjMeas (measProj w) := by
  refine ⟨measProj_isStarProjection w, ?_⟩
  simp_rw [measProj_eq]
  rw [← act_sum, ← embed_sum, sum_proj, embed_one, act_one]

lemma measProj_apply {m n : ℕ} (w : Fin m ↪ Fin n) (a : Qubits m) (φ : State n) (x : Qubits n) :
    measProj w a φ x = if x ∘ w = a then φ x else 0 := by
  rw [measProj_eq, act_apply, Finset.sum_eq_single x]
  · rw [embed_apply, ite_eq_left (Agree.refl w x), proj, single_apply]
    by_cases h : x ∘ w = a
    · rw [ite_eq_left ⟨h.symm, h.symm⟩, ite_eq_left h, one_mul]
    · rw [ite_eq_right fun h' => h h'.1.symm, ite_eq_right h, zero_mul]
  · intro y _ hy
    rw [embed_apply, proj, single_apply]
    split_ifs with h1 h2
    · exact absurd (eq_of_agree_of_comp_eq h1 (h2.1.symm.trans h2.2)).symm hy
    · rw [zero_mul]
    · rw [zero_mul]
  · simp

theorem register_measurement : RegisterMeasurement := by
  intro m n w
  refine ⟨isProjMeas_measProj w, fun φ a => ?_⟩
  rw [prob, EuclideanSpace.norm_sq_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : Qubits n => x ∘ w = a)]
  have h0 : ∑ x ∈ Finset.univ.filter (fun x : Qubits n => ¬ x ∘ w = a),
      ‖(measProj w a φ).ofLp x‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [(Finset.mem_filter.1 hx).2 |> fun h => (show (measProj w a φ).ofLp x = 0 from by
        rw [show (measProj w a φ).ofLp x = measProj w a φ x from rfl, measProj_apply,
          ite_eq_right h])]
      simp
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [show (measProj w a φ).ofLp x = measProj w a φ x from rfl, measProj_apply,
    ite_eq_left (Finset.mem_filter.1 hx).2]

/-! ## Postselection on the first register -/

/-- Measuring the first register of `|b⟩|ψ⟩` with outcome `a`. -/
lemma measProj_tensor_ket {m k : ℕ} (a b : Qubits m) (ψ : State k) :
    measProj (Fin.castAddEmb k) a (tensor (ket b) ψ) = if b = a then tensor (ket b) ψ else 0 := by
  rw [measProj_eq, embed_castAddEmb, act_reindex_kronecker, act_proj_ket, act_one,
    one_apply_eq_self]
  split_ifs
  · rfl
  · exact tensor_zero_left ψ

lemma inner_eq_zero_of_measProj {m k : ℕ} {a : Qubits m} {ψ : State k} {χ : State (m + k)}
    (hχ : measProj (Fin.castAddEmb k) a χ = 0) : ⟪tensor (ket a) ψ, χ⟫_ℂ = 0 := by
  have hP := measProj_isStarProjection (Fin.castAddEmb k) a
  have hPt : measProj (Fin.castAddEmb k) a (tensor (ket a) ψ) = tensor (ket a) ψ := by
    rw [measProj_tensor_ket, ite_eq_left rfl]
  rw [← hPt, ← ContinuousLinearMap.adjoint_inner_right, starProj_adjoint_eq hP, hχ,
    inner_zero_right]

lemma sqrt_mul_self' {p : ℝ} (hp : 0 ≤ p) : ((Real.sqrt p : ℂ)) * (Real.sqrt p : ℂ) = p := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp]

lemma norm_sqrt_smul {p : ℝ} {n : ℕ} (v : State n) : ‖(Real.sqrt p : ℂ) • v‖ = Real.sqrt p * ‖v‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg p)]

theorem postselection : Postselection := by
  intro m k a p ψ χ hp0 hp1 hψ hχ hPχ
  have ht : ‖tensor (ket a) ψ‖ = 1 := by rw [norm_tensor, norm_ket, hψ, one_mul]
  have hPt : measProj (Fin.castAddEmb k) a (tensor (ket a) ψ) = tensor (ket a) ψ := by
    rw [measProj_tensor_ket, ite_eq_left rfl]
  have horth : ⟪(Real.sqrt p : ℂ) • tensor (ket a) ψ, (Real.sqrt (1 - p) : ℂ) • χ⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_eq_zero_of_measProj hPχ, mul_zero, mul_zero]
  have hPφ : measProj (Fin.castAddEmb k) a
      ((Real.sqrt p : ℂ) • tensor (ket a) ψ + (Real.sqrt (1 - p) : ℂ) • χ) =
        (Real.sqrt p : ℂ) • tensor (ket a) ψ := by
    rw [map_add, map_smul, map_smul, hPt, hPχ, smul_zero, add_zero]
  refine ⟨?_, ?_, fun hp => ?_⟩
  · have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [norm_sqrt_smul, norm_sqrt_smul, ht, hχ, mul_one, mul_one,
      Real.mul_self_sqrt hp0, Real.mul_self_sqrt (by linarith)] at h
    have h1 : ‖(Real.sqrt p : ℂ) • tensor (ket a) ψ + (Real.sqrt (1 - p) : ℂ) • χ‖ *
        ‖(Real.sqrt p : ℂ) • tensor (ket a) ψ + (Real.sqrt (1 - p) : ℂ) • χ‖ = 1 := by
      rw [h]
      ring
    rcases mul_self_eq_one_iff.1 h1 with h2 | h2
    · exact h2
    · linarith [norm_nonneg ((Real.sqrt p : ℂ) • tensor (ket a) ψ + (Real.sqrt (1 - p) : ℂ) • χ)]
  · rw [prob, hPφ, norm_sqrt_smul, ht, mul_one, Real.sq_sqrt hp0]
  · have hs : Real.sqrt p ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne hp0 (Ne.symm hp))
    rw [post, hPφ, norm_sqrt_smul, ht, mul_one, smul_smul, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hs, Complex.ofReal_one, one_smul]

/-- The measurement part of `FlagMeasurement`: the block's one-qubit flag. -/
theorem flag_measurement_outcomes (k : ℕ) (p : ℝ) (ψ₀ ψ₁ : State k) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1) :
    let φ : State (1 + k) :=
      (Real.sqrt p : ℂ) • tensor (ket ![1]) ψ₁ + (Real.sqrt (1 - p) : ℂ) • tensor (ket ![0]) ψ₀
    prob (measProj (Fin.castAddEmb k)) φ ![1] = p ∧
    prob (measProj (Fin.castAddEmb k)) φ ![0] = 1 - p ∧
    (p ≠ 0 → post (measProj (Fin.castAddEmb k)) φ ![1] = tensor (ket ![1]) ψ₁) := by
  intro φ
  have hne : (![0] : Qubits 1) ≠ ![1] := vec1_zero_ne_one
  have hχ : measProj (Fin.castAddEmb k) ![1] (tensor (ket ![0]) ψ₀) = 0 := by
    rw [measProj_tensor_ket, ite_eq_right hne]
  have hχn : ‖tensor (ket (![0] : Qubits 1)) ψ₀‖ = 1 := by
    rw [norm_tensor, norm_ket, hψ₀, one_mul]
  obtain ⟨-, h1, h2⟩ := postselection 1 k ![1] p ψ₁ _ hp0 hp1 hψ₁ hχn hχ
  refine ⟨h1, ?_, h2⟩
  have hP0 : measProj (Fin.castAddEmb k) ![0] φ = (Real.sqrt (1 - p) : ℂ) • tensor (ket ![0]) ψ₀ := by
    simp only [φ, map_add, map_smul, measProj_tensor_ket, ite_eq_right hne.symm, smul_zero,
      zero_add, ↓reduceIte]
  rw [prob, hP0, norm_sqrt_smul, hχn, mul_one, Real.sq_sqrt (by linarith)]

end

end QCertBench.CIRCUIT
