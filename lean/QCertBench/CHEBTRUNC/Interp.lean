import QCertBench.CHEBTRUNC.Trunc

/-!
# CHEBTRUNC — aliasing and the interpolant bound of Theorem 8.2

* **Theorem 4.1** (ATAP p. 20, `chebT_alias`): for `n ≥ 1`, `T_k` and `T_{k'}` agree on the grid
  `x_j = cos(jπ/n)`, where `k'` (`aliasIdx n k`) is `k mod 2n` folded into `[0, n]`.
* **Theorem 4.2** (ATAP p. 21), in the form the proof of Theorem 8.2 uses (`hasSum_interp`): an
  interpolant `p` of degree at most `n` satisfies `p(x) = Σ_k a_k T_{k'}(x)`, so
  `f - p = Σ_{k>n} a_k (T_k - T_{k'})`. Uniqueness of the interpolant is Mathlib's
  `Lagrange.eq_interpolate`.
* **The interpolant bound of Theorem 8.2** (`interp_bound`, `n ≥ 1`): "each coefficient
  `a_{n+1}, a_{n+2}, …` contributes to `f - p_n` not once but twice", so `4Mρ^{-n}/(ρ - 1)`.
-/

namespace QCertBench.CHEBTRUNC

open Complex Polynomial Polynomial.Chebyshev Finset

local notation "π" => Real.pi

/-- The alias of the degree `k` on the `(n + 1)`-point grid: `k mod 2n`, folded into `[0, n]`. -/
def aliasIdx (n k : ℕ) : ℕ := if k % (2 * n) ≤ n then k % (2 * n) else 2 * n - k % (2 * n)

lemma aliasIdx_le (n k : ℕ) : aliasIdx n k ≤ n := by
  unfold aliasIdx
  set r := k % (2 * n)
  split_ifs with h
  · exact h
  · omega

lemma aliasIdx_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) : aliasIdx n k = k := by
  have : k % (2 * n) = k := Nat.mod_eq_of_lt (by omega)
  simp [aliasIdx, this, hk]

/-- **ATAP Theorem 4.1**: `T_k = T_{k'}` on the Chebyshev grid. -/
lemma chebT_alias {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) :
    chebT k (chebPt n j) = chebT (aliasIdx n k) (chebPt n j) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  set t := (j : ℝ) * π / n with ht
  have hk : (k : ℝ) = 2 * n * ((k / (2 * n) : ℕ) : ℝ) + ((k % (2 * n) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod k (2 * n)).symm
  have e : (k : ℝ) * t = ((k % (2 * n) : ℕ) : ℝ) * t + ((k / (2 * n) * j : ℕ) : ℝ) * (2 * π) := by
    rw [hk, ht]; push_cast; field_simp; ring
  rw [chebPt, ← ht, chebT_cos, chebT_cos, e, Real.cos_add_nat_mul_two_pi]
  unfold aliasIdx
  split_ifs with h
  · rfl
  · have hr : k % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
    have e2 : (((2 * n - k % (2 * n) : ℕ) : ℝ)) * t
        = (j : ℝ) * (2 * π) - ((k % (2 * n) : ℕ) : ℝ) * t := by
      rw [Nat.cast_sub hr.le, ht]; push_cast; field_simp
    rw [e2, Real.cos_nat_mul_two_pi_sub]

/-- The Chebyshev points `cos(jπ/n)`, `0 ≤ j ≤ n`, are distinct. -/
lemma chebPt_injOn (n : ℕ) :
    Set.InjOn (fun j => (chebPt n j : ℂ)) (range (n + 1) : Set ℕ) := by
  intro a ha b hb h
  have h' : chebPt n a = chebPt n b := Complex.ofReal_injective h
  exact (strictAntiOn_node n).injOn ha hb h'

lemma chebPt_mem (n j : ℕ) : chebPt n j ∈ Set.Icc (-1 : ℝ) 1 := node_mem_Icc

/-- The Lagrange basis of the grid, evaluated at `x`. -/
noncomputable def lag (n j : ℕ) (x : ℝ) : ℂ :=
  (Lagrange.basis (range (n + 1)) (fun j => (chebPt n j : ℂ)) j).eval (x : ℂ)

/-- A polynomial of degree at most `n` is determined by its values on the grid. -/
lemma eval_eq_sum_lag {n : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ n) (x : ℝ) :
    q.eval (x : ℂ) = ∑ j ∈ range (n + 1), q.eval (chebPt n j : ℂ) * lag n j x := by
  have hdeg : q.degree < (#(range (n + 1)) : WithBot ℕ) := by
    rw [card_range]
    exact (degree_le_of_natDegree_le hq).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  conv_lhs => rw [Lagrange.eq_interpolate (chebPt_injOn n) hdeg]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  simp only [eval_mul, eval_C, lag]

/-- For `m ≤ n`, interpolating `T_m` on the grid gives `T_m` back. -/
lemma chebT_eq_sum_lag {n m : ℕ} (hm : m ≤ n) (x : ℝ) :
    chebT m x = ∑ j ∈ range (n + 1), chebT m (chebPt n j) * lag n j x := by
  have hq : (T ℂ m).natDegree ≤ n := by rw [natDegree_T]; simpa using hm
  simp only [chebT, complex_ofReal_eval_T]
  exact eval_eq_sum_lag hq x

/-- **ATAP Theorem 4.2**, as used for Theorem 8.2: if `p` interpolates `f` on the grid, then
`p(x) = Σ_k a_k T_{k'}(x)`. -/
theorem hasSum_interp {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Set.Icc (-1) 1))
    (hs : Summable fun n => ‖chebCoeff φ n‖) {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : IsChebInterp φ n p) (x : ℝ) :
    HasSum (fun k => chebCoeff φ k * chebT (aliasIdx n k) x) (p.eval (x : ℂ)) := by
  have hj : ∀ j ∈ range (n + 1), HasSum (fun k => chebCoeff φ k * chebT k (chebPt n j) * lag n j x)
      (φ (chebPt n j) * lag n j x) := fun j _ =>
    (hasSum_chebSeries hφ hs (chebPt_mem n j)).mul_right _
  have hsum := hasSum_sum hj
  have hpx : p.eval (x : ℂ) = ∑ j ∈ range (n + 1), φ (chebPt n j) * lag n j x := by
    rw [eval_eq_sum_lag hp.1 x]
    exact sum_congr rfl fun j hj => by rw [hp.2 j (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  rw [hpx]
  convert hsum using 1
  funext k
  rw [chebT_eq_sum_lag (aliasIdx_le n k) x, mul_sum]
  exact sum_congr rfl fun j _ => by rw [← chebT_alias hn k j]; ring

/-- **The interpolant bound of ATAP Theorem 8.2**, for `n ≥ 1` (CHEBTRUNC-1). -/
theorem interp_bound {ρ M : ℝ} {f : ℂ → ℂ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : IsChebInterp (fun x : ℝ => f x) n p) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖f x - p.eval (x : ℂ)‖ ≤ 4 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
  set φ : ℝ → ℂ := fun x => f x
  have hφ := continuousOn_restrict hρ hf
  have hs := summable_norm_chebCoeff hρ hf hM
  have hdiff := (hasSum_chebSeries hφ hs hx).sub (hasSum_interp hφ hs hn hp x)
  set b : ℕ → ℂ := fun k => chebCoeff φ k * chebT k x - chebCoeff φ k * chebT (aliasIdx n k) x
  have hzero : ∑ i ∈ range (n + 1), b i = 0 :=
    sum_eq_zero fun i hi => by
      simp only [b, aliasIdx_of_le hn (Nat.lt_succ_iff.1 (mem_range.1 hi)), sub_self]
  have htail := (hasSum_nat_add_iff' (n + 1)).2 hdiff
  rw [hzero, sub_zero] at htail
  refine norm_tail_le hρ (C := 4 * M) (b := b) (fun k => ?_) n htail
  have hM0 : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM _ (ofReal_mem_bernsteinEllipse hρ (x := 0) ⟨by norm_num, by norm_num⟩))
  have h1 := norm_chebT_le (k := k) hx
  have h2 := norm_chebT_le (k := aliasIdx n k) hx
  have ha := norm_chebCoeff_le hρ hf hM k
  calc ‖b k‖ = ‖chebCoeff φ k‖ * ‖chebT k x - chebT (aliasIdx n k) x‖ := by
        simp only [b, ← mul_sub, norm_mul]
    _ ≤ ‖chebCoeff φ k‖ * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖chebT k x - chebT (aliasIdx n k) x‖ ≤ ‖chebT k x‖ + ‖chebT (aliasIdx n k) x‖ :=
              norm_sub_le _ _
          _ ≤ 2 := by linarith
    _ ≤ 2 * M * ρ⁻¹ ^ k * 2 := mul_le_mul_of_nonneg_right ha (by norm_num)
    _ = 4 * M * ρ⁻¹ ^ k := by ring

/-- **ATAP Theorem 8.2** (interpolants for `n ≥ 1`, CHEBTRUNC-1). -/
theorem theorem82 : Theorem82 := fun _ _ _ hρ hf hM =>
  ⟨fun n _ hx => trunc_bound hρ hf hM n hx, fun _ hn _ hp _ hx => interp_bound hρ hf hM hn hp hx⟩

end QCertBench.CHEBTRUNC
