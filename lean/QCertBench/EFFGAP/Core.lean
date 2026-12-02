import QCertBench.EFFGAP.Eigen

/-!
# EFFGAP: the proof of `LMRSS11` Lemma 4.2

The source's direct proof (arXiv:1011.3020v2, p. 6), step by step. With `|v⟩ = P_Θ Π|w⟩`,
`|v′⟩ = (2Λ − 1)|v⟩` and `|v″⟩ = (2Π − 1)|v′⟩ = R|v⟩`:

* `norm_sub_le` is the display `‖|v⟩ − |v″⟩‖² ≤ Θ²‖|v⟩‖²`. The source's middle term `2(1 − cos Θ)` is
  false for `Θ > π` (issue EFFGAP-2), so the step goes through `|1 − e^{iθ}| ≤ |θ| ≤ Θ` directly.
* `two_inner_eq` is the chain of inner products: `|v⟩ + |v′⟩` is fixed by `Λ`, `Π` fixes `|v′⟩ + |v″⟩`,
  and `Π̄ = 1 − Π` fixes `|v′⟩ − |v″⟩`, so `2⟨v|Π|w⟩ = ⟨v − v″|(Π − Π̄)|w⟩`. Here `Π − Π̄ = 2Π − 1`. It holds
  for every `v`.
* `inner_lmrProj` is `‖|v⟩‖² = ⟨v|Π|w⟩`.
* `lmr_bound` is the conclusion.

In the Lean text `A` is `Λ` (`Π_A`) and `B` is `Π` (`Π_B`).
-/

namespace QCertBench.EFFGAP

open scoped InnerProductSpace
open QCertBench.JORDANROT QCertBench.JORDAN

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The norm of a combination of orthonormal vectors. -/
theorem norm_sum_sq {ι : Type*} {v : ι → E} (hv : Orthonormal ℂ v) (s : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  have h2 : ∀ i ∈ s, (starRingEnd ℂ) (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := fun i _ => by
    rw [Complex.conj_mul']
    push_cast
    rfl
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hv.inner_sum c c s, Finset.sum_congr rfl h2,
    ← Complex.ofReal_sum]
  exact Complex.ofReal_re _

/-- **`‖|v⟩ − R|v⟩‖ ≤ Θ‖|v⟩‖`** for `|v⟩ = P_Θ|x⟩`. -/
theorem norm_sub_le {U : E →L[ℂ] E} {n : ℕ} {b : OrthonormalBasis (Fin n) ℂ E} {θ : Fin n → ℝ}
    (hb : IsPhaseEigenbasis U b θ) {Θ : ℝ} (hΘ : 0 ≤ Θ) (x : E) :
    ‖lmrProj b θ Θ x - U (lmrProj b θ Θ x)‖ ≤ Θ * ‖lmrProj b θ Θ x‖ := by
  set S := Finset.univ.filter (fun i => |θ i| ≤ Θ) with hS
  have hdiff : lmrProj b θ Θ x - U (lmrProj b θ Θ x) =
      ∑ i ∈ S, (⟪b i, x⟫_ℂ * (1 - Complex.exp ((θ i : ℂ) * Complex.I))) • b i := by
    rw [lmrProj, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, (hb i).2, smul_smul, ← sub_smul]
    ring_nf
  have hphase : ∀ i ∈ S, ‖1 - Complex.exp ((θ i : ℂ) * Complex.I)‖ ≤ Θ := by
    intro i hi
    have hle : |θ i| ≤ Θ := (Finset.mem_filter.mp hi).2
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ i)
    rw [mul_comm Complex.I, Real.norm_eq_abs] at h
    rw [norm_sub_rev]
    exact h.trans hle
  have hsq : ‖lmrProj b θ Θ x - U (lmrProj b θ Θ x)‖ ^ 2 ≤ (Θ * ‖lmrProj b θ Θ x‖) ^ 2 := by
    rw [hdiff, mul_pow, lmrProj, norm_sum_sq b.orthonormal, norm_sum_sq b.orthonormal,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hphase i hi) 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hΘ (norm_nonneg _))).mp hsq

variable [FiniteDimensional ℂ E]

/-- **The source's chain of inner products**: if `Λ|w⟩ = 0`, then for every `|v⟩`,
`2⟨v|Π|w⟩ = ⟨v − v″|(Π − Π̄)|w⟩`, with `|v″⟩ = R|v⟩`. -/
theorem two_inner_eq {A B : E →L[ℂ] E} (hA : IsStarProjection A) (hB : IsStarProjection B) {w : E}
    (hw : A w = 0) (v : E) :
    2 * ⟪v, B w⟫_ℂ = ⟪v - reflProd B A v, refl B w⟫_ℂ := by
  set v' := refl A v with hv'
  set v'' := refl B v' with hv''
  have hUv : reflProd B A v = v'' := reflProd_apply B A v
  have h2c : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  -- `|v⟩ + |v′⟩` is fixed by `Λ`, and `Λ|w⟩ = 0`.
  have h1 : ⟪v, w⟫_ℂ + ⟪v', w⟫_ℂ = 0 := by
    rw [hv', refl_apply, inner_sub_left, inner_smul_left, proj_inner hA, hw]
    simp
  -- `Π` fixes `|v′⟩ + |v″⟩` and `Π̄` fixes `|v′⟩ − |v″⟩`.
  have hBB : ⟪B v', B w⟫_ℂ = ⟪v', B w⟫_ℂ := by rw [proj_inner hB, proj_idem hB]
  have h2 : ⟪v'', B w⟫_ℂ = ⟪v', B w⟫_ℂ := by
    rw [hv'', refl_apply, inner_sub_left, inner_smul_left, hBB, h2c]
    ring
  have h3 : ⟪v'', w⟫_ℂ = 2 * ⟪v', B w⟫_ℂ - ⟪v', w⟫_ℂ := by
    rw [hv'', refl_apply, inner_sub_left, inner_smul_left, proj_inner hB, h2c]
  rw [hUv, refl_apply, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right,
    inner_smul_right, h2, h3]
  linear_combination h1

omit [FiniteDimensional ℂ E] in
/-- `‖|v⟩‖² = ⟨v|x⟩` for `|v⟩ = P_Θ|x⟩`. -/
theorem inner_lmrProj {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E) (θ : Fin n → ℝ) (Θ : ℝ) (x : E) :
    ⟪lmrProj b θ Θ x, x⟫_ℂ = ((‖lmrProj b θ Θ x‖ ^ 2 : ℝ) : ℂ) := by
  have hsq := norm_sum_sq b.orthonormal (Finset.univ.filter (fun i => |θ i| ≤ Θ))
    (fun i => ⟪b i, x⟫_ℂ)
  rw [lmrProj, hsq, sum_inner]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, Complex.conj_mul']

/-- **`LMRSS11` Lemma 4.2**: `‖P_Θ Π|w⟩‖ ≤ (Θ/2)‖|w⟩‖`. -/
theorem lmr_bound {A B : E →L[ℂ] E} (hA : IsStarProjection A) (hB : IsStarProjection B) {n : ℕ}
    {b : OrthonormalBasis (Fin n) ℂ E} {θ : Fin n → ℝ}
    (hb : IsPhaseEigenbasis (reflProd B A) b θ) {Θ : ℝ} (hΘ : 0 ≤ Θ) {w : E} (hw : A w = 0) :
    ‖lmrProj b θ Θ (B w)‖ ≤ Θ / 2 * ‖w‖ := by
  set v := lmrProj b θ Θ (B w) with hv
  have h1 : (2 : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v - reflProd B A v, refl B w⟫_ℂ := by
    rw [← two_inner_eq hA hB hw v, hv, inner_lmrProj]
  have h2 : 2 * ‖v‖ ^ 2 ≤ Θ * ‖v‖ * ‖w‖ := by
    have h3 : ‖(2 : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)‖ = 2 * ‖v‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      simp
    calc 2 * ‖v‖ ^ 2 = ‖⟪v - reflProd B A v, refl B w⟫_ℂ‖ := by rw [← h1, h3]
      _ ≤ ‖v - reflProd B A v‖ * ‖refl B w‖ := norm_inner_le_norm _ _
      _ = ‖v - reflProd B A v‖ * ‖w‖ := by rw [refl_norm hB]
      _ ≤ Θ * ‖v‖ * ‖w‖ :=
        mul_le_mul_of_nonneg_right (norm_sub_le hb hΘ (B w)) (norm_nonneg _)
  rcases (norm_nonneg v).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  · have h4 : ‖v‖ * (2 * ‖v‖) ≤ ‖v‖ * (Θ * ‖w‖) := by nlinarith
    have h5 := le_of_mul_le_mul_left h4 hpos
    linarith

end

end QCertBench.EFFGAP
