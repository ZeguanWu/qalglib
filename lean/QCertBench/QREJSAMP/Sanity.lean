import QCertBench.QREJSAMP.Statement

/-!
# QREJSAMP: sanity checks for the statement

* `admissible_ex`, `pMin_lt_pMax_ex`, `waterFill_pMin_ex`, `waterFill_pMax_ex`: for
  `π = (3/5, 4/5)` and `σ = (4/5, 3/5)` the hypotheses hold together with `p_min < p_max`, and
  Definition 5's vector exists at both ends of `[p_min, p_max]`.
* `oneQuery_solves`: the algorithm that queries `O` once solves the problem for every
  `p ≤ p_min` (any `d, n`, any admissible `π, σ`): Theorem 1's `p ≤ p_min` case is satisfiable.
* `pi_eq_sigma`: for `π = σ = (1)` the hypotheses of Theorem 1 hold at `p = 1` with
  `‖ε^p‖₂ = 1`, and one query suffices.
* `printed_small_false`: an algorithm without queries solves the problem with `p = 0 ≤ p_min`,
  so the printed "for `p ≤ p_min`, the query complexity is 1" is false at `p = 0`.
* `zeroQuery_fails`: the success condition is not trivial: that algorithm does not solve
  the problem with `p = 1/4` for `π = σ = (1)`.
-/

namespace QCertBench.QREJSAMP.Sanity

open QCertBench.QREJSAMP
open scoped InnerProductSpace

noncomputable section

/-! ## Two small algorithms -/

/-- The one-query algorithm: `|0̄⟩ ↦ O|0̄⟩ = |π^ξ⟩`, with a one-point workspace. -/
def oneQuery (d n : ℕ) : Algorithm d n where
  W := Unit
  w₀ := ()
  std := EuclideanSpace.single () 1
  T := 1
  dag := fun _ => false
  U := fun _ => 1

/-- An algorithm without queries whose standard workspace state is orthogonal to its start. -/
def zeroQuery (d n : ℕ) : Algorithm d n where
  W := Bool
  w₀ := false
  std := EuclideanSpace.single true 1
  T := 0
  dag := Fin.elim0
  U := fun _ => 1

theorem oneQuery_run_eq {d n : ℕ} [NeZero d] [NeZero n] (O : H d n →L[ℂ] H d n) :
    (oneQuery d n).run O =
      liftOp Unit O (EuclideanSpace.single (((0 : Fin d), (0 : Fin n)), ()) 1) := by
  simp [Algorithm.run, Algorithm.stateAt, oneQuery, Algorithm.query]

theorem oneQuery_run {d n : ℕ} [NeZero d] [NeZero n] (O : H d n →L[ℂ] H d n)
    (rw : (Fin d × Fin n) × Unit) : (oneQuery d n).run O rw = O (zeroBar d n) rw.1 := by
  have hs : ((WithLp.equiv 2 (Fin d × Fin n → ℂ)).symm fun r =>
      (EuclideanSpace.single (((0 : Fin d), (0 : Fin n)), ()) (1 : ℂ) :
        EuclideanSpace ℂ ((Fin d × Fin n) × Unit)) (r, rw.2)) = zeroBar d n := by
    ext r
    simp [zeroBar, PiLp.single_apply, Prod.ext_iff]
  rw [oneQuery_run_eq]
  show O ((WithLp.equiv 2 (Fin d × Fin n → ℂ)).symm fun r =>
      (EuclideanSpace.single (((0 : Fin d), (0 : Fin n)), ()) (1 : ℂ) :
        EuclideanSpace ℂ ((Fin d × Fin n) × Unit)) (r, rw.2)) rw.1 = _
  rw [hs]

theorem zeroQuery_run {d n : ℕ} [NeZero d] [NeZero n] (O : H d n →L[ℂ] H d n) :
    (zeroQuery d n).run O = EuclideanSpace.single (((0 : Fin d), (0 : Fin n)), false) 1 := by
  simp [Algorithm.run, Algorithm.stateAt, zeroQuery]

/-- `∑ᵢ conj(ξᵢ) ξᵢ = 1` for a unit vector `ξ`. -/
theorem sum_conj_mul_self {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) (hx : ‖x‖ = 1) :
    ∑ i, (starRingEnd ℂ) (x i) * x i = 1 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
  rw [hx] at h
  simp only [map_one, one_pow] at h
  rw [← h, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => (RCLike.inner_apply' _ _).symm

/-- A basis vector of `ℂ^W` is a unit vector. -/
theorem norm_single_one {W : Type} [Fintype W] [DecidableEq W] (w : W) :
    ‖(EuclideanSpace.single w (1 : ℂ) : EuclideanSpace ℂ W)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 w

/-- The one-query algorithm's overlap with the target is `σᵀπ`. -/
theorem oneQuery_inner {d n : ℕ} [NeZero d] [NeZero n] (π σ : Fin n → ℝ)
    (ξ : Fin n → EuclideanSpace ℂ (Fin d)) (hξ : ∀ k, ‖ξ k‖ = 1) (O : H d n →L[ℂ] H d n)
    (hO : O (zeroBar d n) = stateOf π ξ) :
    ⟪target (oneQuery d n).W σ ξ (oneQuery d n).std, (oneQuery d n).run O⟫_ℂ =
      (dotR σ π : ℂ) := by
  have hrun : ∀ rw : (Fin d × Fin n) × Unit,
      (oneQuery d n).run O rw = (π rw.1.2 : ℂ) * ξ rw.1.2 rw.1.1 := by
    intro rw; rw [oneQuery_run, hO]; rfl
  have htar : ∀ rw : (Fin d × Fin n) × Unit,
      target (oneQuery d n).W σ ξ (oneQuery d n).std rw = (σ rw.1.2 : ℂ) * ξ rw.1.2 rw.1.1 := by
    intro rw
    show (σ rw.1.2 : ℂ) * ξ rw.1.2 rw.1.1 *
      (EuclideanSpace.single () (1 : ℂ) : EuclideanSpace ℂ Unit) rw.2 = _
    simp
  have hk : ∀ k, ∑ i, (starRingEnd ℂ) (ξ k i) * ξ k i = 1 := fun k => sum_conj_mul_self _ (hξ k)
  calc ⟪target (oneQuery d n).W σ ξ (oneQuery d n).std, (oneQuery d n).run O⟫_ℂ
      = ∑ rw : (Fin d × Fin n) × Unit,
          (σ rw.1.2 : ℂ) * π rw.1.2 * ((starRingEnd ℂ) (ξ rw.1.2 rw.1.1) * ξ rw.1.2 rw.1.1) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun rw _ => ?_
        rw [hrun rw, htar rw, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
        ring
    _ = ∑ k, (σ k : ℂ) * π k * ∑ i, (starRingEnd ℂ) (ξ k i) * ξ k i := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.univ_unique, Finset.sum_singleton]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ = (dotR σ π : ℂ) := by
        simp only [hk, mul_one, dotR, Complex.ofReal_sum, Complex.ofReal_mul]

/-- One query solves the problem for every `p ≤ p_min`. -/
theorem oneQuery_solves {d n : ℕ} [NeZero d] [NeZero n] {π σ : Fin n → ℝ} {p : ℝ}
    (h : Admissible π σ) (hp : p ≤ pMin π σ) : (oneQuery d n).Solves π σ p := by
  refine ⟨norm_single_one _, fun ξ O hξ hO => ?_⟩
  rw [oneQuery_inner π σ ξ hξ O hO, Complex.ofReal_re]
  have h0 : 0 ≤ dotR σ π := Finset.sum_nonneg fun k _ => mul_nonneg (h.2.1 k).le (h.1 k)
  calc Real.sqrt p ≤ Real.sqrt (pMin π σ) := Real.sqrt_le_sqrt hp
    _ = dotR σ π := by rw [pMin, Real.sqrt_sq h0]

theorem oneQuery_T (d n : ℕ) : (oneQuery d n).T = 1 := rfl

/-- The algorithm without queries ends orthogonal to every target. -/
theorem zeroQuery_inner {d n : ℕ} [NeZero d] [NeZero n] (σ : Fin n → ℝ)
    (ξ : Fin n → EuclideanSpace ℂ (Fin d)) (O : H d n →L[ℂ] H d n) :
    ⟪target (zeroQuery d n).W σ ξ (zeroQuery d n).std, (zeroQuery d n).run O⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun rw _ => ?_
  obtain ⟨r, w⟩ := rw
  rw [zeroQuery_run]
  cases w
  · show ⟪stateOf σ ξ r * (EuclideanSpace.single true (1 : ℂ) : EuclideanSpace ℂ Bool) false, _⟫_ℂ = 0
    simp
  · show ⟪_, (EuclideanSpace.single (((0 : Fin d), (0 : Fin n)), false) (1 : ℂ) :
      EuclideanSpace ℂ ((Fin d × Fin n) × Bool)) (r, true)⟫_ℂ = 0
    simp

/-- The algorithm without queries solves the problem with `p = 0`, for every `π, σ`. -/
theorem zeroQuery_solves_zero {d n : ℕ} [NeZero d] [NeZero n] (π σ : Fin n → ℝ) :
    (zeroQuery d n).Solves π σ 0 := by
  refine ⟨norm_single_one _, fun ξ O _ _ => ?_⟩
  rw [zeroQuery_inner]
  simp

/-- **The printed claim "for `p ≤ p_min`, the query complexity is 1" is false at `p = 0`:** for
every admissible `π, σ` we have `0 ≤ p_min`, and an algorithm with no query solves the problem with
success probability `0`. -/
theorem printed_small_false {d n : ℕ} [NeZero d] [NeZero n] (π σ : Fin n → ℝ) :
    0 ≤ pMin π σ ∧ (zeroQuery d n).T = 0 ∧ (zeroQuery d n).Solves π σ 0 :=
  ⟨sq_nonneg _, rfl, zeroQuery_solves_zero π σ⟩

/-! ## `π = σ = (1)` -/

/-- `e₀ ∈ ℂ¹`. -/
abbrev e0 : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1

theorem admissible_one : Admissible (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun _ => zero_lt_one, ?_, ?_⟩ <;> simp [norm2]

theorem stateOf_one : stateOf (d := 1) (n := 1) (fun _ => 1) (fun _ => e0) = zeroBar 1 1 := by
  ext r
  have hr : r = (0, 0) := Subsingleton.elim _ _
  subst hr
  simp [stateOf, zeroBar]

/-- For `π = σ = (1)`: `p_min = p_max = 1`, `ε^1 = (1)` with `‖ε^1‖₂ = 1`, and one query solves the
problem with `p = 1`. -/
theorem pi_eq_sigma :
    pMin (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) = 1 ∧ pMax (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) = 1 ∧
      IsWaterFill (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) 1 (fun _ => 1) ∧
      norm2 (fun _ : Fin 1 => (1 : ℝ)) = 1 ∧
      (oneQuery 1 1).T = 1 ∧ (oneQuery 1 1).Solves (fun _ => 1) (fun _ => 1) 1 := by
  have hmin : pMin (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) = 1 := by simp [pMin, dotR]
  refine ⟨hmin, by simp [pMax], ⟨1, ?_, ?_, ?_, ?_⟩, by simp [norm2], rfl,
    oneQuery_solves admissible_one hmin.ge⟩
  · exact csInf_le (Set.toFinite _).bddBelow ⟨0, by simp, by simp⟩
  · exact le_csSup (Set.toFinite _).bddAbove ⟨0, by simp⟩
  · simp [pOf, epsVec, dotR, norm2]
  · ext k; simp [epsVec]

/-- The success condition is not trivial: with `π = σ = (1)` and the oracle `O = I` (valid for
`ξ = (e₀)`), the algorithm without queries does not reach `p = 1/4`. -/
theorem zeroQuery_fails :
    ¬ (zeroQuery 1 1).Solves (fun _ => 1) (fun _ => 1) (1 / 4) := by
  rintro ⟨-, h⟩
  have h1 := h (fun _ => e0) 1 (fun _ => norm_single_one _) (by simp [stateOf_one])
  rw [zeroQuery_inner, Complex.zero_re] at h1
  have h3 : 0 < Real.sqrt (1 / 4) := Real.sqrt_pos.2 (by norm_num)
  linarith

/-! ## `π = (3/5, 4/5)`, `σ = (4/5, 3/5)` -/

/-- `π` of the example. -/
def πex : Fin 2 → ℝ := ![3 / 5, 4 / 5]

/-- `σ` of the example. -/
def σex : Fin 2 → ℝ := ![4 / 5, 3 / 5]

theorem norm2_unit {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : norm2 ![a, b] = 1 := by
  simp [norm2, Fin.sum_univ_two, h]

theorem admissible_ex : Admissible πex σex := by
  refine ⟨?_, ?_, norm2_unit (by norm_num), norm2_unit (by norm_num)⟩ <;>
    intro k <;> fin_cases k <;> simp [πex, σex] <;> norm_num

theorem pMin_lt_pMax_ex : pMin πex σex < pMax πex σex := by
  simp only [pMin, pMax, dotR, Fin.sum_univ_two, πex, σex]
  norm_num

theorem mem_pos_ex : (0 : Fin 2) ∈ {k | 0 < πex k} := by
  show (0 : ℝ) < πex 0
  norm_num [πex]

/-- Definition 5 at `p = p_min`: `γ = 4/3` and `ε = π`. -/
theorem waterFill_pMin_ex : IsWaterFill πex σex (pMin πex σex) πex := by
  refine ⟨4 / 3, ?_, ?_, ?_, ?_⟩
  · exact (csInf_le (Set.toFinite _).bddBelow (Set.mem_image_of_mem _ mem_pos_ex)).trans
      (by simp [πex, σex]; norm_num)
  · exact le_trans (by simp [πex, σex]; norm_num)
      (le_csSup (Set.toFinite _).bddAbove (Set.mem_range_self (1 : Fin 2)))
  · have he : epsVec πex σex (4 / 3) = πex := by
      ext k; fin_cases k <;> simp [epsVec, πex, σex] <;> norm_num
    rw [pOf, he, admissible_ex.2.2.1, div_one, pMin]
  · ext k; fin_cases k <;> simp [epsVec, πex, σex] <;> norm_num

/-- Definition 5 at `p = p_max`: `γ = 3/4` and `ε = (3/5, 9/20)`. -/
theorem waterFill_pMax_ex : IsWaterFill πex σex (pMax πex σex) ![3 / 5, 9 / 20] := by
  have he : epsVec πex σex (3 / 4) = ![3 / 5, 9 / 20] := by
    ext k; fin_cases k <;> simp [epsVec, πex, σex] <;> norm_num
  refine ⟨3 / 4, ?_, ?_, ?_, he.symm⟩
  · exact (csInf_le (Set.toFinite _).bddBelow (Set.mem_image_of_mem _ mem_pos_ex)).trans
      (by simp [πex, σex]; norm_num)
  · exact le_trans (by simp [πex, σex]; norm_num)
      (le_csSup (Set.toFinite _).bddAbove (Set.mem_range_self (0 : Fin 2)))
  · have hn : norm2 (![3 / 5, 9 / 20] : Fin 2 → ℝ) = 3 / 4 := by
      rw [norm2, Fin.sum_univ_two]
      rw [show (![3 / 5, 9 / 20] : Fin 2 → ℝ) 0 ^ 2 + (![3 / 5, 9 / 20] : Fin 2 → ℝ) 1 ^ 2 =
        (3 / 4) ^ 2 by simp; norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [pOf, he, hn]
    simp only [pMax, dotR, Fin.sum_univ_two, πex, σex]
    norm_num

end

end QCertBench.QREJSAMP.Sanity
