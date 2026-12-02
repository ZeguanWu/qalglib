import QCertBench.QREJSAMP.Model
import QCertBench.QREJSAMP.WaterFill
import QCertBench.QREJSAMP.Sanity

/-!
# QREJSAMP: Theorem 1 for `p ≤ p_min` and `p > p_max`

ORR13 (arXiv:1103.2774v4), proof of Theorem 1 (p. 9): "When `p ≤ p_min`, the state `|π^ξ⟩` is already
close enough to `|σ^ξ⟩` to satisfy the constraint on the success probability, therefore one call to
`O` is sufficient, which is clearly optimal. When `p > p_max`, the oracle gives no information about
some of the unknown states `|ξ_k⟩` (when `π_k = 0`), but the target state should have some overlap
on `|ξ_k⟩|k⟩` to satisfy the constraint on the success probability, therefore the problem is not
solvable."

* `theorem1Small`: one query suffices (`Sanity.oneQuery_solves`); for `p > 0` none is not enough,
  since without queries the final state is the same for the oracles `O` (for `ξ`) and `−O` (for
  `−ξ`), whose targets have opposite signs.
* `theorem1Large`: the oracle for `ξ_k = e₀` is also an oracle for `ξ'`, which negates `ξ_k` where
  `π_k = 0`; the two targets add up to `2∑_{π_k > 0} σ_k|e₀⟩|k⟩`, of norm `2√p_max`.
-/

namespace QCertBench.QREJSAMP

open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {d n : ℕ}

/-! ## Unit vectors and reference oracles -/

/-- `|0⟩ ∈ ℂ^d`. -/
def e0 (d : ℕ) [NeZero d] : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single 0 1

theorem norm_e0 [NeZero d] : ‖e0 d‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 _

theorem norm_zeroBar [NeZero d] [NeZero n] : ‖zeroBar d n‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 _

theorem norm_sq_stateOf (a : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d))
    (hξ : ∀ k, ‖ξ k‖ = 1) : ‖stateOf a ξ‖ ^ 2 = ∑ k, a k ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := EuclideanSpace.norm_sq_eq (ξ k)
  rw [hξ k, one_pow] at h
  calc ∑ i, ‖stateOf a ξ (i, k)‖ ^ 2 = ∑ i, a k ^ 2 * ‖ξ k i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [stateOf, norm_mul, mul_pow]
    _ = a k ^ 2 := by rw [← Finset.mul_sum, ← h, mul_one]

theorem norm_stateOf {a : Fin n → ℝ} (ha : norm2 a = 1) (ξ : Fin n → EuclideanSpace ℂ (Fin d))
    (hξ : ∀ k, ‖ξ k‖ = 1) : ‖stateOf a ξ‖ = 1 := by
  have h := norm_sq_stateOf a ξ hξ
  rw [← Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (a k)), ← norm2, ha] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

theorem stateOf_neg (a : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d)) :
    stateOf a (fun k => -ξ k) = -stateOf a ξ := by
  ext r
  simp [stateOf]

theorem tens_neg {W : Type} [Fintype W] (x : H d n) (y : EuclideanSpace ℂ W) :
    tens (-x) y = -tens x y := by
  ext rw
  simp

/-- An oracle for `ξ_k = e₀` (every `k`): a unitary with `O|0̄⟩ = ∑_k π_k|0⟩|k⟩`. -/
theorem exists_oracle [NeZero d] [NeZero n] {π σ : Fin n → ℝ} (h : Admissible π σ) :
    ∃ O : unitary (H d n →L[ℂ] H d n),
      (O : H d n →L[ℂ] H d n) (zeroBar d n) = stateOf π (fun _ => e0 d) := by
  have hb := norm_stateOf h.2.2.1 (fun _ => e0 d) (fun _ => norm_e0)
  have him : (⟪zeroBar d n, stateOf π (fun _ => e0 d)⟫_ℂ).im = 0 := by
    rw [zeroBar, EuclideanSpace.inner_single_left]
    simp [stateOf, e0]
  obtain ⟨O, hO, -⟩ := exists_rot norm_zeroBar hb him
  exact ⟨O, hO⟩

/-- `−O` as a unitary. -/
def negU (O : unitary (H d n →L[ℂ] H d n)) : unitary (H d n →L[ℂ] H d n) :=
  unitaryOfIsometry (-(O : H d n →L[ℂ] H d n)) (fun x => by simp [Unitary.norm_map])

/-! ## `p ≤ p_min` -/

/-- **Theorem 1, `p ≤ p_min`**, as the source's proof supports it. -/
theorem theorem1Small : Theorem1Small := by
  intro d n _ _ π σ p h hp
  refine ⟨⟨Sanity.oneQuery d n, rfl, Sanity.oneQuery_solves h hp⟩, fun hp0 A hA => ?_⟩
  by_contra hT
  have hT0 : A.T = 0 := by omega
  obtain ⟨O, hO⟩ := exists_oracle (d := d) h
  set ξ : Fin n → EuclideanSpace ℂ (Fin d) := fun _ => e0 d
  have h1 := hA.2 ξ O (fun _ => norm_e0) hO
  have h2 := hA.2 (fun k => -ξ k) (negU O) (fun _ => by simp [ξ, norm_e0])
    (by simp [negU, hO, stateOf_neg])
  rw [A.run_eq_of_T_eq_zero hT0 (negU O) O, target_eq, stateOf_neg, tens_neg, inner_neg_left,
    Complex.neg_re, ← target_eq] at h2
  have := Real.sqrt_pos.2 hp0
  linarith

/-! ## `p > p_max` -/

/-- **Theorem 1, `p > p_max`**: no algorithm succeeds. -/
theorem theorem1Large : Theorem1Large := by
  intro d n _ _ π σ p h hp A hA
  obtain ⟨O, hO⟩ := exists_oracle (d := d) h
  set ξ : Fin n → EuclideanSpace ℂ (Fin d) := fun _ => e0 d with hξ
  set ξ' : Fin n → EuclideanSpace ℂ (Fin d) := fun k => if 0 < π k then e0 d else -e0 d with hξ'
  have hunit' : ∀ k, ‖ξ' k‖ = 1 := fun k => by
    simp only [hξ']
    split_ifs <;> simp [norm_e0]
  have hsame : stateOf π ξ' = stateOf π ξ := by
    ext r
    simp only [stateOf, hξ, hξ', WithLp.equiv_symm_apply, PiLp.toLp_apply]
    split_ifs with hk
    · rfl
    · simp [h.pi_eq_zero hk]
  have h1 := hA.2 ξ O (fun _ => norm_e0) hO
  have h2 := hA.2 ξ' O hunit' (hO.trans hsame.symm)
  set ψ := A.run (O : H d n →L[ℂ] H d n)
  -- the two targets add up to `(2 ∑_{π_k > 0} σ_k |e₀⟩|k⟩) ⊗ std`
  set a : Fin n → ℝ := fun k => if 0 < π k then 2 * σ k else 0 with ha
  have hadd : stateOf σ ξ + stateOf σ ξ' = stateOf a ξ := by
    ext r
    simp only [stateOf, hξ, hξ', ha, WithLp.equiv_symm_apply, PiLp.toLp_apply, PiLp.add_apply,
      PiLp.neg_apply]
    split_ifs <;> (try simp only [PiLp.neg_apply]) <;> push_cast <;> ring
  have hP0 : 0 ≤ pMax π σ := h.pMax_pos.le
  have hnorm : ‖stateOf a ξ‖ = 2 * Real.sqrt (pMax π σ) := by
    have hsq := norm_sq_stateOf a ξ (fun _ => norm_e0)
    have e : ∑ k, a k ^ 2 = (2 * Real.sqrt (pMax π σ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hP0, pMax, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ha]
      split_ifs <;> ring
    rw [e] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hle : (⟪target A.W σ ξ A.std, ψ⟫_ℂ).re + (⟪target A.W σ ξ' A.std, ψ⟫_ℂ).re ≤
      2 * Real.sqrt (pMax π σ) := by
    rw [← Complex.add_re, ← inner_add_left, target_eq, target_eq, ← tens_add, hadd]
    have := re_inner_le_norm (𝕜 := ℂ) (tens (stateOf a ξ) A.std) ψ
    rw [RCLike.re_to_complex, norm_tens, hnorm, hA.1, A.norm_run, mul_one, mul_one] at this
    exact this
  have hlt : Real.sqrt (pMax π σ) < Real.sqrt p :=
    Real.sqrt_lt_sqrt hP0 hp
  linarith

end

end QCertBench.QREJSAMP
