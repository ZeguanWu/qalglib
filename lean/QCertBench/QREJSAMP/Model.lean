import QCertBench.QREJSAMP.Rot

/-!
# QREJSAMP: facts about the query model

* `slice`, `tens`: the workspace slices of a state on `ℂ^d ⊗ ℂ^n ⊗ ℂ^W`, and `x ⊗ y`.
* `liftOp`: `O ⊗ I` acts slice by slice, has norm at most `‖O‖`, and is an isometry (a unitary,
  `liftU`) for unitary `O`.
* `Algorithm.norm_stateAt`: the states of an algorithm run with a unitary oracle are unit vectors.
* `Algorithm.hybrid_run`: the hybrid argument (ORR13 (6) and footnote 2, after BBBV97 and
  Vazirani's): `‖ψ_T(O) − ψ_T(O')‖ ≤ T‖O − O'‖` for unitary `O, O'`.
-/

namespace QCertBench.QREJSAMP

open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {d n : ℕ} {W : Type} [Fintype W]

/-! ## Slices and tensor products -/

/-- The slice of `v ∈ ℂ^d ⊗ ℂ^n ⊗ ℂ^W` at the workspace basis state `w`. -/
def slice (v : Full d n W) (w : W) : H d n := (WithLp.equiv 2 _).symm fun r => v (r, w)

@[simp]
theorem slice_apply (v : Full d n W) (w : W) (r : Fin d × Fin n) : slice v w r = v (r, w) := rfl

/-- `x ⊗ y`. -/
def tens (x : H d n) (y : EuclideanSpace ℂ W) : Full d n W :=
  (WithLp.equiv 2 _).symm fun rw => x rw.1 * y rw.2

@[simp]
theorem tens_apply (x : H d n) (y : EuclideanSpace ℂ W) (rw : (Fin d × Fin n) × W) :
    tens x y rw = x rw.1 * y rw.2 := rfl

theorem target_eq (σ : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d))
    (std : EuclideanSpace ℂ W) : target W σ ξ std = tens (stateOf σ ξ) std := rfl

theorem norm_sq_full (v : Full d n W) : ‖v‖ ^ 2 = ∑ w, ‖slice v w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem inner_full (u v : Full d n W) : ⟪u, v⟫_ℂ = ∑ w, ⟪slice u w, slice v w⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [PiLp.inner_apply]
  rfl

theorem inner_tens_left (x : H d n) (y : EuclideanSpace ℂ W) (v : Full d n W) :
    ⟪tens x y, v⟫_ℂ = ∑ w, conj (y w) * ⟪x, slice v w⟫_ℂ := by
  rw [inner_full]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [RCLike.inner_apply', slice_apply, tens_apply, map_mul]
  ring

theorem slice_tens (x : H d n) (y : EuclideanSpace ℂ W) (w : W) : slice (tens x y) w = y w • x := by
  ext r
  simp [mul_comm]

theorem norm_tens (x : H d n) (y : EuclideanSpace ℂ W) : ‖tens x y‖ = ‖x‖ * ‖y‖ := by
  have h : ‖tens x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    rw [norm_sq_full, mul_pow, EuclideanSpace.norm_sq_eq y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [slice_tens, norm_smul, mul_pow, mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h

theorem tens_add (x x' : H d n) (y : EuclideanSpace ℂ W) : tens (x + x') y = tens x y + tens x' y := by
  ext rw
  simp [add_mul]

/-! ## `O ⊗ I` -/

theorem liftOp_apply (O : H d n →L[ℂ] H d n) (v : Full d n W) (rw : (Fin d × Fin n) × W) :
    liftOp W O v rw = O (slice v rw.2) rw.1 := rfl

theorem slice_liftOp (O : H d n →L[ℂ] H d n) (v : Full d n W) (w : W) :
    slice (liftOp W O v) w = O (slice v w) := by
  ext r
  rfl

theorem liftOp_sub (O O' : H d n →L[ℂ] H d n) (v : Full d n W) :
    liftOp W (O - O') v = liftOp W O v - liftOp W O' v := by
  ext rw
  simp only [liftOp_apply, ContinuousLinearMap.sub_apply, PiLp.sub_apply]

theorem liftOp_mul (O O' : H d n →L[ℂ] H d n) (v : Full d n W) :
    liftOp W (O * O') v = liftOp W O (liftOp W O' v) := by
  ext rw
  rw [liftOp_apply, liftOp_apply, slice_liftOp]
  rfl

theorem liftOp_one (v : Full d n W) : liftOp W (1 : H d n →L[ℂ] H d n) v = v := by
  ext rw
  rfl

theorem norm_liftOp_le (O : H d n →L[ℂ] H d n) (v : Full d n W) :
    ‖liftOp W O v‖ ≤ ‖O‖ * ‖v‖ := by
  have h : ‖liftOp W O v‖ ^ 2 ≤ (‖O‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_full, mul_pow, norm_sq_full, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [slice_liftOp, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (O.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    two_ne_zero).1 h

theorem norm_liftOp_unitary (O : unitary (H d n →L[ℂ] H d n)) (v : Full d n W) :
    ‖liftOp W (O : H d n →L[ℂ] H d n) v‖ = ‖v‖ := by
  have h : ‖liftOp W (O : H d n →L[ℂ] H d n) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_full, norm_sq_full]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [slice_liftOp, Unitary.norm_map]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- `O ⊗ I` as a unitary, for unitary `O`. -/
def liftU (W : Type) [Fintype W] (O : unitary (H d n →L[ℂ] H d n)) :
    unitary (Full d n W →L[ℂ] Full d n W) :=
  unitaryOfIsometry (liftOp W (O : H d n →L[ℂ] H d n)) (norm_liftOp_unitary O)

@[simp]
theorem liftU_apply (O : unitary (H d n →L[ℂ] H d n)) (v : Full d n W) :
    (liftU W O : Full d n W →L[ℂ] Full d n W) v = liftOp W (O : H d n →L[ℂ] H d n) v := rfl

theorem coe_star_unitary (O : unitary (H d n →L[ℂ] H d n)) :
    ((star O : unitary (H d n →L[ℂ] H d n)) : H d n →L[ℂ] H d n) =
      ContinuousLinearMap.adjoint (O : H d n →L[ℂ] H d n) := by
  rw [Unitary.coe_star, ContinuousLinearMap.star_eq_adjoint]

/-! ## Runs of an algorithm -/

namespace Algorithm

variable [NeZero d] [NeZero n] (A : Algorithm d n)

theorem stateAt_zero (O : H d n →L[ℂ] H d n) :
    A.stateAt O 0 =
      (A.U 0 : Full d n A.W →L[ℂ] Full d n A.W) (EuclideanSpace.single ((0, 0), A.w₀) 1) := rfl

theorem stateAt_succ (O : H d n →L[ℂ] H d n) {k : ℕ} (h : k < A.T) :
    A.stateAt O (k + 1) = (A.U ⟨k + 1, Nat.succ_lt_succ h⟩ : Full d n A.W →L[ℂ] Full d n A.W)
      (A.query O ⟨k, h⟩ (A.stateAt O k)) := by
  rw [stateAt, dif_pos h]

theorem stateAt_succ_of_le (O : H d n →L[ℂ] H d n) {k : ℕ} (h : A.T ≤ k) :
    A.stateAt O (k + 1) = A.stateAt O k := by
  rw [stateAt, dif_neg (not_lt.2 h)]

theorem query_sub (O O' : H d n →L[ℂ] H d n) (i : Fin A.T) (v : Full d n A.W) :
    ‖A.query O i v - A.query O' i v‖ ≤ ‖O - O'‖ * ‖v‖ := by
  unfold query
  split_ifs
  · rw [← liftOp_sub, ← map_sub]
    refine (norm_liftOp_le _ v).trans ?_
    rw [LinearIsometryEquiv.norm_map]
  · rw [← liftOp_sub]
    exact norm_liftOp_le _ v

theorem norm_query (O : unitary (H d n →L[ℂ] H d n)) (i : Fin A.T) (v : Full d n A.W) :
    ‖A.query (O : H d n →L[ℂ] H d n) i v‖ = ‖v‖ := by
  unfold query
  split_ifs
  · rw [← coe_star_unitary]
    exact norm_liftOp_unitary _ v
  · exact norm_liftOp_unitary O v

theorem norm_stateAt (O : unitary (H d n →L[ℂ] H d n)) (k : ℕ) :
    ‖A.stateAt (O : H d n →L[ℂ] H d n) k‖ = 1 := by
  induction k with
  | zero =>
    rw [stateAt_zero, Unitary.norm_map]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 _
  | succ k ih =>
    by_cases h : k < A.T
    · rw [stateAt_succ A _ h, Unitary.norm_map, norm_query, ih]
    · rw [stateAt_succ_of_le A _ (not_lt.1 h), ih]

theorem norm_run (O : unitary (H d n →L[ℂ] H d n)) : ‖A.run (O : H d n →L[ℂ] H d n)‖ = 1 :=
  A.norm_stateAt O A.T

/-- **The hybrid argument**: after `k` steps the states for two unitary oracles differ by at most
`k‖O − O'‖`. -/
theorem hybrid (O O' : unitary (H d n →L[ℂ] H d n)) (k : ℕ) :
    ‖A.stateAt (O : H d n →L[ℂ] H d n) k - A.stateAt (O' : H d n →L[ℂ] H d n) k‖ ≤
      k * ‖(O : H d n →L[ℂ] H d n) - O'‖ := by
  induction k with
  | zero => simp [stateAt_zero]
  | succ k ih =>
    by_cases h : k < A.T
    · rw [stateAt_succ A _ h, stateAt_succ A _ h, ← map_sub, Unitary.norm_map]
      set x := A.stateAt (O : H d n →L[ℂ] H d n) k
      set x' := A.stateAt (O' : H d n →L[ℂ] H d n) k
      have h1 : A.query (O : H d n →L[ℂ] H d n) ⟨k, h⟩ x -
          A.query (O' : H d n →L[ℂ] H d n) ⟨k, h⟩ x' =
          A.query (O : H d n →L[ℂ] H d n) ⟨k, h⟩ (x - x') +
            (A.query (O : H d n →L[ℂ] H d n) ⟨k, h⟩ x' -
              A.query (O' : H d n →L[ℂ] H d n) ⟨k, h⟩ x') := by
        rw [map_sub]; abel
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_query]
      have h2 := A.query_sub (O : H d n →L[ℂ] H d n) (O' : H d n →L[ℂ] H d n) ⟨k, h⟩ x'
      rw [A.norm_stateAt O' k, mul_one] at h2
      push_cast
      linarith
    · rw [stateAt_succ_of_le A _ (not_lt.1 h), stateAt_succ_of_le A _ (not_lt.1 h)]
      refine ih.trans ?_
      push_cast
      nlinarith [norm_nonneg ((O : H d n →L[ℂ] H d n) - O')]

/-- The hybrid argument for the final states. -/
theorem hybrid_run (O O' : unitary (H d n →L[ℂ] H d n)) :
    ‖A.run (O : H d n →L[ℂ] H d n) - A.run (O' : H d n →L[ℂ] H d n)‖ ≤
      A.T * ‖(O : H d n →L[ℂ] H d n) - O'‖ :=
  A.hybrid O O' A.T

/-- Without queries the final state does not depend on the oracle. -/
theorem run_eq_of_T_eq_zero (hT : A.T = 0) (O O' : unitary (H d n →L[ℂ] H d n)) :
    A.run (O : H d n →L[ℂ] H d n) = A.run (O' : H d n →L[ℂ] H d n) := by
  have := A.hybrid_run O O'
  rw [hT, Nat.cast_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end Algorithm

end

end QCertBench.QREJSAMP
