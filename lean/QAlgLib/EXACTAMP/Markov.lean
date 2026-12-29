import Mathlib

/-!
# EXACTAMP: the real Markov inequality

For a real polynomial `p` of degree at most `n` with `|p| ≤ 1` on `[−1, 1]`, `|p'| ≤ n²` on
`[−1, 1]` (`markov`). YZZ26 uses this inequality before (87) without a citation.

The proof is the one of M. Riesz, *Eine trigonometrische Interpolationsformel und einige
Ungleichungen für Polynome*, Jahresbericht der Deutschen Mathematiker-Vereinigung 23 (1914),
354–368, §§1–3 (pp. 354–360). Equation and theorem numbers below are Riesz's.
* The nodes (1), the formula (9) for the derivative of a trigonometric polynomial, and (10).
* Bernstein's inequality (Theorem I).
* Lagrange interpolation at the zeros of `cos nφ`, (11)–(15).
* Markov's inequality (Theorem IV).

Riesz sums (3) over the nodes to get (2), and differentiates (2) at `0` to get (8). Here (3) is
differentiated first (`rieszWeight`) and summed afterwards (`riesz_cos`).
-/

namespace QAlgLib.EXACTAMP

open Polynomial Real Finset

/-! ## The nodes and the weights -/

/-- The nodes (1), counted from `r = 0`: `φ_r = (2r + 1)π/(2n)`. -/
noncomputable def rieszNode (n r : ℕ) : ℝ := (2 * r + 1) * π / (2 * n)

/-- The derivative of (3) at `0`, as a function of the node: `2 ∑_{k<n} k sin kφ + n sin nφ`. -/
noncomputable def rieszWeight (n : ℕ) (φ : ℝ) : ℝ :=
  2 * ∑ k ∈ range n, (k : ℝ) * sin (k * φ) + n * sin (n * φ)

theorem mul_rieszNode {n : ℕ} (hn : n ≠ 0) (r : ℕ) : n * rieszNode n r = r * π + π / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold rieszNode
  field_simp

theorem sin_mul_rieszNode {n : ℕ} (hn : n ≠ 0) (r : ℕ) : sin (n * rieszNode n r) = (-1) ^ r := by
  rw [mul_rieszNode hn, sin_add_pi_div_two, cos_nat_mul_pi]

theorem cos_mul_rieszNode {n : ℕ} (hn : n ≠ 0) (r : ℕ) : cos (n * rieszNode n r) = 0 := by
  rw [mul_rieszNode hn, cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]

/-- The closed form of the weight. At a node it is `(−1)^r/(1 − cos φ_r) = (−1)^r/(2 sin²(φ_r/2))`,
the coefficient in (8). -/
theorem one_sub_cos_mul_rieszWeight (n : ℕ) (φ : ℝ) :
    (1 - cos φ) * rieszWeight n φ = sin (n * φ) - n * cos (n * φ) * sin φ := by
  induction n with
  | zero => simp [rieszWeight]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * φ = n * φ + φ := by push_cast; ring
    have h : rieszWeight (n + 1) φ
        = rieszWeight n φ + n * sin (n * φ) + (n + 1) * sin (n * φ + φ) := by
      unfold rieszWeight
      rw [sum_range_succ, e]
      push_cast
      ring
    rw [h, mul_add, mul_add, ih, e, sin_add, cos_add]
    push_cast
    linear_combination (-(n + 1) * sin (n * φ)) * sin_sq_add_cos_sq φ

/-- The weight at a node has the sign of `sin nφ_r = (−1)^r`. -/
theorem abs_rieszWeight {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    |rieszWeight n (rieszNode n r)|
      = sin (n * rieszNode n r) * rieszWeight n (rieszNode n r) := by
  have h := one_sub_cos_mul_rieszWeight n (rieszNode n r)
  rw [cos_mul_rieszNode hn, mul_zero, zero_mul, sub_zero] at h
  have hs : |sin (n * rieszNode n r)| = 1 := by rw [sin_mul_rieszNode hn]; simp
  have hss : sin (n * rieszNode n r) * sin (n * rieszNode n r) = 1 := by
    rw [← abs_mul_abs_self, hs, one_mul]
  have h0 : 0 ≤ sin (n * rieszNode n r) * rieszWeight n (rieszNode n r) := by
    by_contra hneg
    have h1 := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (cos_le_one (rieszNode n r))) (not_le.mp hneg).le
    have h2 : (1 - cos (rieszNode n r))
        * (sin (n * rieszNode n r) * rieszWeight n (rieszNode n r)) = 1 := by
      rw [mul_left_comm, h, hss]
    linarith
  rw [← abs_of_nonneg h0, abs_mul, hs, one_mul]

/-! ## The formulas (9) and (10) -/

/-- The sums over the nodes, from the roots of unity: `∑ sin(α + jφ_r) = 0` unless `2n ∣ j`. -/
theorem sum_sin_rieszNode {n : ℕ} (hn : n ≠ 0) {j : ℤ} (hj : ¬ (2 * n : ℤ) ∣ j) (α : ℝ) :
    ∑ r ∈ range (2 * n), sin (α + j * rieszNode n r) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hs : sin (j * π / (2 * n)) ≠ 0 := by
    intro h
    obtain ⟨l, hl⟩ := sin_eq_zero_iff.mp h
    refine hj ⟨l, ?_⟩
    have h1 : (j : ℝ) = 2 * n * l := by
      field_simp at hl
      linarith
    exact_mod_cast h1
  have h : ∀ r : ℕ, sin (α + j * rieszNode n r) * (2 * sin (j * π / (2 * n)))
      = cos (α + j * π / n * r) - cos (α + j * π / n * (r + 1 : ℕ)) := by
    intro r
    have e1 : α + j * π / n * r = (α + j * rieszNode n r) - j * π / (2 * n) := by
      unfold rieszNode
      field_simp
      ring
    have e2 : α + j * π / n * (r + 1 : ℕ) = (α + j * rieszNode n r) + j * π / (2 * n) := by
      unfold rieszNode
      push_cast
      field_simp
      ring
    rw [e1, e2, cos_sub, cos_add (α + j * rieszNode n r)]
    ring
  have h2 : (∑ r ∈ range (2 * n), sin (α + j * rieszNode n r)) * (2 * sin (j * π / (2 * n)))
      = 0 := by
    rw [sum_mul, sum_congr rfl fun r _ => h r,
      sum_range_sub' (fun r : ℕ => cos (α + j * π / n * r))]
    have e : α + j * π / n * ((2 * n : ℕ) : ℝ) = α + j * (2 * π) := by
      push_cast
      field_simp
    rw [e, cos_add_int_mul_two_pi]
    simp
  exact (mul_eq_zero.mp h2).resolve_right (mul_ne_zero two_ne_zero hs)

theorem cos_mul_sin_eq (α θ : ℝ) (m k : ℕ) :
    cos (α + m * θ) * sin (k * θ)
      = (sin (α + ((m + k : ℤ) : ℝ) * θ) - sin (α + ((m - k : ℤ) : ℝ) * θ)) / 2 := by
  have e1 : α + ((m + k : ℤ) : ℝ) * θ = (α + m * θ) + k * θ := by push_cast; ring
  have e2 : α + ((m - k : ℤ) : ℝ) * θ = (α + m * θ) - k * θ := by push_cast; ring
  rw [e1, e2, sin_add, sin_sub]
  ring

/-- Orthogonality at the nodes, different frequencies. -/
theorem sum_cos_mul_sin_of_ne {n m k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hmn : m ≤ n) (hmk : m ≠ k)
    (α : ℝ) : ∑ r ∈ range (2 * n), cos (α + m * rieszNode n r) * sin (k * rieszNode n r) = 0 := by
  have hn : n ≠ 0 := by omega
  have h1 : ¬ (2 * n : ℤ) ∣ (m + k : ℤ) := fun h => by
    have := Int.le_of_dvd (by omega) h
    omega
  have h2 : ¬ (2 * n : ℤ) ∣ (m - k : ℤ) := fun h => by
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
    omega
  simp_rw [cos_mul_sin_eq]
  rw [← sum_div, sum_sub_distrib, sum_sin_rieszNode hn h1, sum_sin_rieszNode hn h2]
  simp

/-- Orthogonality at the nodes, the same frequency `m < n`. -/
theorem sum_cos_mul_sin_self {n m : ℕ} (hm : 0 < m) (hmn : m < n) (α : ℝ) :
    ∑ r ∈ range (2 * n), cos (α + m * rieszNode n r) * sin (m * rieszNode n r)
      = -(n * sin α) := by
  have hn : n ≠ 0 := by omega
  have h1 : ¬ (2 * n : ℤ) ∣ (m + m : ℤ) := fun h => by
    have := Int.le_of_dvd (by omega) h
    omega
  simp_rw [cos_mul_sin_eq]
  rw [← sum_div, sum_sub_distrib, sum_sin_rieszNode hn h1]
  simp
  ring

/-- Orthogonality at the nodes, the top frequency `n`. -/
theorem sum_cos_mul_sin_top {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    ∑ r ∈ range (2 * n), cos (α + n * rieszNode n r) * sin (n * rieszNode n r)
      = -(2 * n * sin α) := by
  have h : ∀ r ∈ range (2 * n), cos (α + n * rieszNode n r) * sin (n * rieszNode n r)
      = -sin α := by
    intro r _
    have hs : sin (n * rieszNode n r) * sin (n * rieszNode n r) = 1 := by
      rw [sin_mul_rieszNode hn, ← mul_pow]
      simp
    rw [cos_add, cos_mul_rieszNode hn]
    linear_combination (-sin α) * hs
  rw [sum_congr rfl h]
  simp

/-- (9) for `f(φ) = cos mφ`, `m ≤ n`. -/
theorem riesz_cos {n m : ℕ} (hn : n ≠ 0) (hmn : m ≤ n) (φ : ℝ) :
    ∑ r ∈ range (2 * n), cos (m * (φ + rieszNode n r)) * rieszWeight n (rieszNode n r)
      = -(2 * n * (m * sin (m * φ))) := by
  have h : ∑ r ∈ range (2 * n), cos (m * (φ + rieszNode n r)) * rieszWeight n (rieszNode n r)
      = 2 * ∑ k ∈ range n, (k : ℝ) * ∑ r ∈ range (2 * n),
          cos (m * φ + m * rieszNode n r) * sin (k * rieszNode n r)
        + n * ∑ r ∈ range (2 * n),
          cos (m * φ + m * rieszNode n r) * sin (n * rieszNode n r) := by
    simp_rw [mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [rieszWeight, mul_add, mul_add, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · ring
  rw [h]
  rcases hmn.lt_or_eq with hlt | rfl
  · rw [sum_cos_mul_sin_of_ne (by omega) le_rfl hmn (by omega), sum_eq_single m]
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [sum_cos_mul_sin_self hm hlt]
        ring
    · intro k hk hkm
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · rw [sum_cos_mul_sin_of_ne hk0 (mem_range.mp hk).le hmn (Ne.symm hkm), mul_zero]
    · intro hm
      exact absurd (mem_range.mpr hlt) hm
  · rw [sum_cos_mul_sin_top hn, sum_eq_zero]
    · ring
    · intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · rw [sum_cos_mul_sin_of_ne hk0 (mem_range.mp hk).le le_rfl (mem_range.mp hk).ne', mul_zero]

/-- (10): the absolute values of the weights add up to `2n · n`. -/
theorem sum_abs_rieszWeight {n : ℕ} (hn : n ≠ 0) :
    ∑ r ∈ range (2 * n), |rieszWeight n (rieszNode n r)| = 2 * n * n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := riesz_cos hn le_rfl (-(π / (2 * n)))
  have e : (n : ℝ) * -(π / (2 * n)) = -(π / 2) := by field_simp
  rw [e, sin_neg, sin_pi_div_two] at h
  rw [sum_congr rfl fun r _ => abs_rieszWeight hn r]
  calc ∑ r ∈ range (2 * n), sin (n * rieszNode n r) * rieszWeight n (rieszNode n r)
      = ∑ r ∈ range (2 * n), cos (n * (-(π / (2 * n)) + rieszNode n r))
          * rieszWeight n (rieszNode n r) := by
        refine sum_congr rfl fun r _ => ?_
        rw [mul_add, e, neg_add_eq_sub, cos_sub_pi_div_two]
    _ = 2 * n * n := by rw [h]; ring

/-- `T₀, T₁, …` as a sequence of polynomials with one of each degree. -/
noncomputable def chebSeq : Polynomial.Sequence ℝ :=
  ⟨fun i => Chebyshev.T ℝ i, fun i => by simp [Chebyshev.degree_T]⟩

theorem derivative_T_cos (m : ℕ) (φ : ℝ) :
    (derivative (Chebyshev.T ℝ m)).eval (cos φ) * sin φ = m * sin (m * φ) := by
  have h := Chebyshev.U_real_cos φ ((m : ℤ) - 1)
  rw [Chebyshev.T_derivative_eq_U, eval_mul, mul_assoc, h]
  simp

/-- (9) for `f(φ) = p(cos φ)` with a polynomial `p` of degree at most `n`. -/
theorem riesz_poly {n : ℕ} (hn : n ≠ 0) {p : ℝ[X]} (hp : p.natDegree ≤ n) (φ : ℝ) :
    ∑ r ∈ range (2 * n), p.eval (cos (φ + rieszNode n r)) * rieszWeight n (rieszNode n r)
      = -(2 * n * ((derivative p).eval (cos φ) * sin φ)) := by
  have hmem : p ∈ Submodule.span ℝ (chebSeq '' Set.Iic n) := by
    rw [chebSeq.span_degreeLE fun i _ =>
      (leadingCoeff_ne_zero.mpr (chebSeq.ne_zero i)).isUnit, mem_degreeLE]
    exact natDegree_le_iff_degree_le.mp hp
  clear hp
  induction hmem using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨m, hm, rfl⟩ := hq
    have h := riesz_cos hn (Set.mem_Iic.mp hm) φ
    rw [← derivative_T_cos] at h
    rw [show chebSeq m = Chebyshev.T ℝ m from rfl, ← h]
    refine sum_congr rfl fun r _ => ?_
    rw [Chebyshev.T_real_cos, Int.cast_natCast]
  | zero => simp
  | add q₁ q₂ _ _ h₁ h₂ =>
    simp only [eval_add, add_mul, sum_add_distrib, derivative_add, h₁, h₂]
    ring
  | smul c q _ h =>
    simp only [eval_smul, smul_eq_mul, mul_assoc, ← mul_sum, derivative_smul, h]
    ring

/-! ## Bernstein's inequality -/

/-- **Bernstein's inequality** (Theorem I) for `φ ↦ p(cos φ)`. -/
theorem bernstein {n : ℕ} (hn : n ≠ 0) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) (φ : ℝ) :
    |(derivative p).eval (cos φ) * sin φ| ≤ n := by
  have hn' : (0 : ℝ) < 2 * n := by positivity
  have h1 : 2 * n * |(derivative p).eval (cos φ) * sin φ| ≤ 2 * n * n := by
    calc 2 * n * |(derivative p).eval (cos φ) * sin φ|
        = |∑ r ∈ range (2 * n), p.eval (cos (φ + rieszNode n r))
            * rieszWeight n (rieszNode n r)| := by
          rw [riesz_poly hn hp, abs_neg, abs_mul (2 * (n : ℝ)), abs_of_pos hn']
      _ ≤ ∑ r ∈ range (2 * n), |rieszWeight n (rieszNode n r)| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (h _ (cos_mem_Icc _))
      _ = 2 * n * n := sum_abs_rieszWeight hn
  exact le_of_mul_le_mul_left h1 hn'

/-! ## Lagrange interpolation at the zeros of `cos nφ` -/

theorem rieszNode_pos {n : ℕ} (hn : n ≠ 0) (r : ℕ) : 0 < rieszNode n r := by
  have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold rieszNode
  positivity

theorem rieszNode_lt_pi {n r : ℕ} (hr : r < n) : rieszNode n r < π := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le r).trans_lt hr
  have h : (2 * r + 1 : ℝ) < 2 * n := by exact_mod_cast (by omega : 2 * r + 1 < 2 * n)
  unfold rieszNode
  rw [div_lt_iff₀ (by positivity), mul_comm π]
  exact mul_lt_mul_of_pos_right h pi_pos

/-- (12): `T_n` is a multiple of `∏ (X − cos φ_r)`. -/
theorem exists_T_eq (n : ℕ) : ∃ a : ℝ, a ≠ 0 ∧
    Chebyshev.T ℝ n = C a * Lagrange.nodal (range n) (fun r => cos (rieszNode n r)) := by
  have hinj : Set.InjOn (fun r => cos (rieszNode n r)) (range n : Set ℕ) :=
    (Finset.range n).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup n)
  refine ⟨(Chebyshev.T ℝ n).leadingCoeff,
    leadingCoeff_ne_zero.mpr (Chebyshev.T_ne_zero ℝ n), ?_⟩
  have hr : (Chebyshev.T ℝ n).roots = ((range n).image fun r => cos (rieszNode n r)).val :=
    Chebyshev.roots_T_real n
  have hc : Multiset.card (Chebyshev.T ℝ n).roots = (Chebyshev.T ℝ n).natDegree := by
    rw [hr, Finset.card_val, card_image_of_injOn hinj, card_range, Chebyshev.natDegree_T,
      Int.natAbs_natCast]
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hc, hr]
  rw [Lagrange.nodal_eq, ← prod_image (f := fun x => X - C x) hinj]
  rfl

/-- (11): Lagrange interpolation at the zeros of `T_n`. -/
theorem lagrange_T {n : ℕ} {q : ℝ[X]} (hq : q.degree < n) {x : ℝ}
    (hx : ∀ r ∈ range n, x ≠ cos (rieszNode n r)) :
    q.eval x = ∑ r ∈ range n, q.eval (cos (rieszNode n r))
      / (derivative (Chebyshev.T ℝ n)).eval (cos (rieszNode n r))
      * ((Chebyshev.T ℝ n).eval x / (x - cos (rieszNode n r))) := by
  have hinj : Set.InjOn (fun r => cos (rieszNode n r)) (range n : Set ℕ) :=
    (Finset.range n).nodup_map_iff_injOn.mp (Chebyshev.roots_T_real_nodup n)
  obtain ⟨a, ha, hT⟩ := exists_T_eq n
  have h := Lagrange.eq_interpolate hinj (by simpa using hq)
  conv_lhs => rw [h]
  rw [Lagrange.eval_interpolate_not_at_node _ hx, mul_sum, hT]
  refine sum_congr rfl fun r hr => ?_
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hr, derivative_C_mul, eval_C_mul, eval_C_mul,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  linear_combination (-(q.eval (cos (rieszNode n r))
    * ((derivative (Lagrange.nodal (range n) fun r => cos (rieszNode n r))).eval
        (cos (rieszNode n r)))⁻¹
    * (Lagrange.nodal (range n) fun r => cos (rieszNode n r)).eval x
    * (x - cos (rieszNode n r))⁻¹)) * inv_mul_cancel₀ ha

/-! ## Markov's inequality -/

/-- `T_n'(1) = n²`. -/
theorem derivative_T_one (n : ℕ) : (derivative (Chebyshev.T ℝ n)).eval 1 = (n : ℝ) ^ 2 := by
  rw [Chebyshev.T_derivative_eq_U, eval_mul, Chebyshev.U_eval_one]
  simp
  ring

/-- Theorem III with Bernstein's inequality, and the end of the proof of Theorem IV, for `x` beyond
the largest zero `cos(π/(2n))` of `T_n`. -/
theorem markov_right {n : ℕ} (hn : n ≠ 0) {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) {x : ℝ} (hx : cos (π / (2 * n)) < x)
    (hx1 : x ≤ 1) : |(derivative p).eval x| ≤ (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  -- the nodes lie to the left of `x`
  have hlt : ∀ r ∈ range n, cos (rieszNode n r) < x := fun r hr => by
    refine lt_of_le_of_lt (cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (rieszNode_lt_pi (mem_range.mp hr)).le ?_) hx
    unfold rieszNode
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [pi_pos, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hm1 : -1 ≤ x := (neg_one_le_cos _).trans hx.le
  -- `T_n(x) = cos nφ > 0`
  have hTpos : 0 < (Chebyshev.T ℝ n).eval x := by
    have hφ : arccos x < π / (2 * n) := by
      by_contra hcon
      have := cos_le_cos_of_nonneg_of_le_pi (by positivity) (arccos_le_pi x) (not_lt.mp hcon)
      rw [cos_arccos hm1 hx1] at this
      linarith
    rw [← cos_arccos hm1 hx1, Chebyshev.T_real_cos, Int.cast_natCast]
    refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have := mul_nonneg hn'.le (arccos_nonneg x)
      linarith [pi_pos]
    · rw [lt_div_iff₀ (by positivity)] at hφ
      linarith
  -- at a node, Bernstein's inequality is `|p'| ≤ |T_n'|`
  have hnode : ∀ r ∈ range n, |(derivative p).eval (cos (rieszNode n r))
      / (derivative (Chebyshev.T ℝ n)).eval (cos (rieszNode n r))| ≤ 1 ∧
      (derivative (Chebyshev.T ℝ n)).eval (cos (rieszNode n r)) ≠ 0 := fun r hr => by
    have hs : 0 < sin (rieszNode n r) :=
      sin_pos_of_pos_of_lt_pi (rieszNode_pos hn r) (rieszNode_lt_pi (mem_range.mp hr))
    have h1 := bernstein hn hp h (rieszNode n r)
    have h2 : |(derivative (Chebyshev.T ℝ n)).eval (cos (rieszNode n r)) * sin (rieszNode n r)|
        = n := by
      rw [derivative_T_cos, sin_mul_rieszNode hn, abs_mul]
      simp
    rw [← h2, abs_mul, abs_mul] at h1
    have h3 : (derivative (Chebyshev.T ℝ n)).eval (cos (rieszNode n r)) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, abs_zero] at h2
      exact hn'.ne h2
    refine ⟨?_, h3⟩
    rw [abs_div, div_le_one (abs_pos.mpr h3)]
    exact le_of_mul_le_mul_right h1 (abs_pos.mpr hs.ne')
  have hdeg : ∀ {q : ℝ[X]}, q.natDegree ≤ n → (derivative q).degree < n := fun {q} hq => by
    refine degree_lt_iff_coeff_zero _ _ |>.mpr fun m hm => ?_
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hne : ∀ r ∈ range n, x ≠ cos (rieszNode n r) := fun r hr => (hlt r hr).ne'
  -- (14) and (15)
  calc |(derivative p).eval x|
      ≤ ∑ r ∈ range n, (Chebyshev.T ℝ n).eval x / (x - cos (rieszNode n r)) := by
        rw [lagrange_T (hdeg hp) hne]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
        have h0 : 0 < (Chebyshev.T ℝ n).eval x / (x - cos (rieszNode n r)) :=
          div_pos hTpos (sub_pos.mpr (hlt r hr))
        rw [abs_mul, abs_of_pos h0]
        exact mul_le_of_le_one_left h0.le (hnode r hr).1
    _ = (derivative (Chebyshev.T ℝ n)).eval x := by
        rw [lagrange_T (hdeg (by simp [Chebyshev.natDegree_T])) hne]
        exact sum_congr rfl fun r hr => by rw [div_self (hnode r hr).2, one_mul]
    _ ≤ (n : ℝ) ^ 2 := by
        have := Chebyshev.abs_iterate_derivative_T_real_le n 1 (abs_le.mpr ⟨hm1, hx1⟩)
        simp only [Function.iterate_one, derivative_T_one] at this
        exact (le_abs_self _).trans this

/-- **Markov's inequality** (A. A. Markov 1889; Riesz 1914, Theorem IV): a real polynomial of degree
at most `n` with `|p| ≤ 1` on `[−1, 1]` has `|p'| ≤ n²` on `[−1, 1]`. -/
theorem markov (n : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ n)
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(derivative p).eval x| ≤ (n : ℝ) ^ 2 := by
  rintro x ⟨hm1, hx1⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [derivative_of_natDegree_zero (Nat.le_zero.mp hp)]
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rcases lt_or_ge (cos (π / (2 * n))) x with hx | hx
  · exact markov_right hn hp h hx hx1
  rcases lt_or_ge (cos (π / (2 * n))) (-x) with hx' | hx'
  · -- the left end, by `p(−x)`
    have h1 := markov_right hn (p := p.comp (-X)) (by simpa [natDegree_comp] using hp)
      (fun y hy => by
        rw [eval_comp, eval_neg, eval_X]
        exact h _ ⟨by linarith [hy.2], by linarith [hy.1]⟩) hx' (by linarith)
    simpa [derivative_comp, eval_comp] using h1
  · -- the middle: `sin φ ≥ sin(π/(2n)) ≥ 1/n`
    have hq : π / (2 * n) ≤ π / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [pi_pos]
    have h1 : 1 / (n : ℝ) ≤ sin (π / (2 * n)) := by
      refine le_trans (le_of_eq ?_) (mul_le_sin (by positivity) hq)
      field_simp
    have h2 : sin (π / (2 * n)) ≤ sin (arccos x) := by
      refine abs_le_of_sq_le_sq' ?_ (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg x)
        (arccos_le_pi x)) |>.2
      rw [sin_sq, sin_sq, cos_arccos hm1 hx1]
      have := sq_le_sq' (by linarith) hx
      linarith
    have h3 := bernstein hn hp h (arccos x)
    rw [cos_arccos hm1 hx1, abs_mul,
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg x) (arccos_le_pi x))] at h3
    have h4 := (mul_le_mul_of_nonneg_left (h1.trans h2)
      (abs_nonneg ((derivative p).eval x))).trans h3
    rw [mul_one_div, div_le_iff₀ hn'] at h4
    rw [sq]
    exact h4

end QAlgLib.EXACTAMP
