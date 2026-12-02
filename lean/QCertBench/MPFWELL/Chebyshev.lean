import QCertBench.MPFWELL.Statement

/-!
# MPFWELL: the Chebyshev solution (6)–(9)

With `φ_j = π(2j + 1)/(2m)` (twice the angle of (8)), the node is `x_j = sin²(φ_j/2) = (1 − cos φ_j)/2`
and, by the Dirichlet kernel, the coefficient (9) is `a″_j = (1/m)(1 + 2∑_{n=1}^{m−1} cos nφ_j)`.
The discrete orthogonality behind (6) is `∑_{j<m} cos(rφ_j) = 0` for `0 < |r| < 2m` (a telescoping
sum). Hence `∑_j a″_j cos(sφ_j) = 1` for `0 ≤ s < m`, and by induction on `l`,
`∑_j a″_j cos(sφ_j) x_j^l = 0^l` for `s + l < m`; at `s = 0` these are the order conditions (4).
-/

namespace QCertBench.MPFWELL

open Real Finset

/-- `φ_j = π(2j + 1)/(2m)`. -/
noncomputable def phi (m j : ℕ) : ℝ := π * (2 * j + 1) / (2 * m)

/-- (9) as a function of `j : ℕ`. -/
noncomputable def cc (m j : ℕ) : ℝ := (-1) ^ j / m * cot (chebAngle m j)

lemma chebAngle_pos {m j : ℕ} (hm : 0 < m) : 0 < chebAngle m j := by
  unfold chebAngle; have := pi_pos; positivity

lemma chebAngle_lt {m j : ℕ} (hj : j < m) : chebAngle m j < π / 2 := by
  unfold chebAngle
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  nlinarith [pi_pos]

lemma two_chebAngle (m j : ℕ) : 2 * chebAngle m j = phi m j := by
  unfold chebAngle phi; ring

lemma sin_chebAngle_pos {m j : ℕ} (hj : j < m) : 0 < sin (chebAngle m j) :=
  sin_pos_of_pos_of_lt_pi (chebAngle_pos (by omega)) (by linarith [chebAngle_lt hj, pi_pos])

/-! ## The cosine sums -/

/-- `∑_{j<m} cos(rφ_j) = 0` for `0 < r < 2m`. -/
lemma sum_cos_phi {m r : ℕ} (hr0 : 0 < r) (hr : r < 2 * m) :
    ∑ j ∈ range m, cos (r * phi m j) = 0 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set c : ℝ := r * π / (2 * m) with hc
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hcpos : 0 < c := by rw [hc]; positivity
  have hclt : c < π := by
    rw [hc, div_lt_iff₀ (by positivity)]
    have : (r : ℝ) < 2 * m := by exact_mod_cast hr
    nlinarith [pi_pos]
  have hs : sin c ≠ 0 := (sin_pos_of_pos_of_lt_pi hcpos hclt).ne'
  have hterm : ∀ j : ℕ, 2 * sin c * cos (r * phi m j) =
      sin (r * π * (j + 1) / m) - sin (r * π * j / m) := fun j => by
    rw [two_mul_sin_mul_cos]
    have e1 : c - r * phi m j = -(r * π * j / m) := by
      rw [hc]; unfold phi; field_simp; ring
    have e2 : c + r * phi m j = r * π * (j + 1) / m := by
      rw [hc]; unfold phi; field_simp; ring
    rw [e1, e2, sin_neg]; ring
  have htel : ∑ j ∈ range m, (sin (r * π * ((j + 1 : ℕ) : ℝ) / m) - sin (r * π * (j : ℝ) / m)) =
      sin (r * π * (m : ℝ) / m) - sin (r * π * ((0 : ℕ) : ℝ) / m) :=
    sum_range_sub (fun j : ℕ => sin (r * π * (j : ℝ) / m)) m
  have h2 : 2 * sin c * ∑ j ∈ range m, cos (r * phi m j) = 0 := by
    rw [mul_sum]
    simp_rw [hterm]
    push_cast at htel
    rw [htel, mul_div_assoc, div_self hm.ne', mul_one, sin_nat_mul_pi]
    simp
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h (mul_ne_zero two_ne_zero hs)
  · exact h

/-- The cosine sum at an integer frequency. -/
lemma sum_cos_phi_int {m : ℕ} (hm : 0 < m) (r : ℤ) (hr : |r| < 2 * m) :
    ∑ j ∈ range m, cos (r * phi m j) = if r = 0 then (m : ℝ) else 0 := by
  rcases eq_or_ne r 0 with rfl | h0
  · simp
  rw [ite_eq_right h0]
  have hn : (0 : ℕ) < r.natAbs := Int.natAbs_pos.2 h0
  have hlt : r.natAbs < 2 * m := by
    have := hr; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  rw [← sum_cos_phi (m := m) hn hlt]
  refine sum_congr rfl fun j _ => ?_
  have hphi : 0 ≤ phi m j := by unfold phi; positivity
  rw [← Real.cos_abs ((r : ℝ) * phi m j), abs_mul, abs_of_nonneg hphi, ← Int.cast_abs,
    Int.abs_eq_natAbs]
  simp

/-! ## The coefficients (9) by the Dirichlet kernel -/

/-- `a″_j = (1/m)(1 + 2∑_{n=1}^{m−1} cos nφ_j)`. -/
lemma cc_eq {m j : ℕ} (hj : j < m) :
    cc m j = (1 / m) * (1 + 2 * ∑ n ∈ range (m - 1), cos ((n + 1 : ℕ) * phi m j)) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set θ := chebAngle m j with hθ
  have hφ : phi m j = 2 * θ := by rw [hθ, two_chebAngle]
  have hsin : 0 < sin θ := sin_chebAngle_pos hj
  -- telescoping
  have hterm : ∀ n : ℕ, 2 * sin θ * cos ((n + 1 : ℕ) * phi m j) =
      sin ((n + 1 : ℕ) * phi m j + θ) - sin ((n : ℕ) * phi m j + θ) := fun n => by
    rw [two_mul_sin_mul_cos, hφ]
    have : θ - ((n + 1 : ℕ) : ℝ) * (2 * θ) = -((n : ℕ) * (2 * θ) + θ) := by push_cast; ring
    rw [this, sin_neg]
    have : θ + ((n + 1 : ℕ) : ℝ) * (2 * θ) = ((n + 1 : ℕ) : ℝ) * (2 * θ) + θ := by ring
    rw [this]; ring
  have htel := sum_range_sub (fun n : ℕ => sin ((n : ℕ) * phi m j + θ)) (m - 1)
  have hsum : ∑ n ∈ range (m - 1), 2 * sin θ * cos (((n + 1 : ℕ) : ℝ) * phi m j) =
      sin (((m - 1 : ℕ) : ℝ) * phi m j + θ) - sin θ := by
    rw [sum_congr rfl fun n _ => hterm n, htel]
    simp
  have hD : sin θ * (1 + 2 * ∑ n ∈ range (m - 1), cos ((n + 1 : ℕ) * phi m j)) =
      sin (((m - 1 : ℕ) : ℝ) * phi m j + θ) := by
    have e : sin θ * (1 + 2 * ∑ n ∈ range (m - 1), cos ((n + 1 : ℕ) * phi m j)) =
        sin θ + ∑ n ∈ range (m - 1), 2 * sin θ * cos (((n + 1 : ℕ) : ℝ) * phi m j) := by
      rw [mul_add, mul_one, mul_sum, mul_sum]
      congr 1
      exact sum_congr rfl fun n _ => by ring
    rw [e, hsum]
    ring
  -- the endpoint value `sin(mφ − θ) = (−1)^j cos θ`
  have hend : sin (((m - 1 : ℕ) : ℝ) * phi m j + θ) = (-1) ^ j * cos θ := by
    have e : ((m - 1 : ℕ) : ℝ) * phi m j + θ = (j : ℝ) * π + π / 2 - θ := by
      rw [Nat.cast_sub (by omega), hφ, hθ]
      unfold chebAngle
      field_simp
      ring
    rw [e, sin_sub, sin_add, cos_add, sin_nat_mul_pi, cos_nat_mul_pi, sin_pi_div_two,
      cos_pi_div_two]
    ring
  rw [hend] at hD
  rw [cc, ← hθ, cot_eq_cos_div_sin]
  field_simp
  linarith [hD]

/-- `∑_j a″_j cos(sφ_j) = 1` for `s < m`. -/
lemma sum_cc_cos {m s : ℕ} (hs : s < m) :
    ∑ j ∈ range m, cc m j * cos (s * phi m j) = 1 := by
  have hm0 : 0 < m := by omega
  have hm : (0 : ℝ) < m := by exact_mod_cast hm0
  have hS := sum_cos_phi_int (m := m) hm0
  -- expand the coefficients
  have hexp : ∀ j ∈ range m, cc m j * cos (s * phi m j) =
      (1 / m) * (cos (((s : ℤ) : ℝ) * phi m j) + ∑ n ∈ range (m - 1),
        (cos ((((n + 1 + s : ℕ) : ℤ) : ℝ) * phi m j) + cos ((((n + 1 : ℕ) - s : ℤ) : ℝ) * phi m j))) :=
    fun j hj => by
      rw [cc_eq (mem_range.1 hj)]
      have hprod : ∀ n : ℕ, 2 * cos (((n + 1 : ℕ) : ℝ) * phi m j) * cos (s * phi m j) =
          cos ((((n + 1 + s : ℕ) : ℤ) : ℝ) * phi m j) + cos ((((n + 1 : ℕ) - s : ℤ) : ℝ) * phi m j) :=
        fun n => by
          push_cast
          rw [show ((n : ℝ) + 1 + s) * phi m j = ((n + 1) * phi m j) + s * phi m j by ring,
            show ((n : ℝ) + 1 - s) * phi m j = ((n + 1) * phi m j) - s * phi m j by ring,
            cos_add, cos_sub]
          ring
      rw [show ((s : ℤ) : ℝ) = (s : ℝ) by push_cast; rfl]
      rw [mul_assoc, add_mul, one_mul, mul_sum, sum_mul]
      congr 2
      refine sum_congr rfl fun n _ => ?_
      rw [← hprod n]
  rw [sum_congr rfl hexp, ← mul_sum, sum_add_distrib, sum_comm, hS s (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show s < 2 * m by omega))]
  simp_rw [sum_add_distrib]
  have h1 : ∀ n ∈ range (m - 1), ∑ j ∈ range m, cos ((((n + 1 + s : ℕ) : ℤ) : ℝ) * phi m j) = 0 :=
    fun n hn => by
      rw [hS, ite_eq_right (by omega)]
      rw [abs_of_nonneg (by positivity)]
      have := mem_range.1 hn
      exact_mod_cast (show n + 1 + s < 2 * m by omega)
  have h2 : ∀ n ∈ range (m - 1), ∑ j ∈ range m, cos ((((n + 1 : ℕ) - s : ℤ) : ℝ) * phi m j) =
      if n + 1 = s then (m : ℝ) else 0 := fun n hn => by
    have hnm := mem_range.1 hn
    rw [hS]
    · by_cases h : n + 1 = s
      · rw [ite_eq_left (by omega), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    · rw [abs_lt]; constructor <;> push_cast <;> omega
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const_zero, zero_add]
  by_cases hs0 : s = 0
  · subst hs0
    rw [ite_eq_left (by simp), sum_eq_zero fun n _ => ite_eq_right (by omega), add_zero]
    field_simp
  · rw [ite_eq_right (by exact_mod_cast hs0), zero_add]
    rw [show (∑ n ∈ range (m - 1), if n + 1 = s then (m : ℝ) else 0) = m by
      rw [sum_eq_single (s - 1)]
      · exact ite_eq_left (by omega)
      · intro n _ hn; exact ite_eq_right (by omega)
      · intro h; exact absurd (mem_range.2 (by omega)) h]
    field_simp

/-- `∑_j a″_j cos(sφ_j) x_j^l = 0^l` for `s + l < m`, `x_j = (1 − cos φ_j)/2`. -/
lemma sum_cc_cos_pow {m : ℕ} (l : ℕ) : ∀ s : ℕ, s + l < m →
    ∑ j ∈ range m, cc m j * cos (s * phi m j) * ((1 - cos (phi m j)) / 2) ^ l = (0 : ℝ) ^ l := by
  induction l with
  | zero => intro s hs; simpa using sum_cc_cos (m := m) (s := s) (by omega)
  | succ l ih =>
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · have h0 := ih 0 (by omega)
      have h1 := ih 1 (by omega)
      have : ∀ j ∈ range m, cc m j * cos (((0 : ℕ) : ℝ) * phi m j) * ((1 - cos (phi m j)) / 2) ^ (l + 1) =
          cc m j * cos (((0 : ℕ) : ℝ) * phi m j) * ((1 - cos (phi m j)) / 2) ^ l / 2 -
          cc m j * cos (((1 : ℕ) : ℝ) * phi m j) * ((1 - cos (phi m j)) / 2) ^ l / 2 :=
        fun j _ => by push_cast; rw [zero_mul, cos_zero, one_mul]; ring
      rw [sum_congr rfl this, sum_sub_distrib, ← sum_div, ← sum_div, h0, h1]
      ring
    · have hA := ih s (by omega)
      have hB := ih (s + 1) (by omega)
      have hC := ih (s - 1) (by omega)
      have : ∀ j ∈ range m, cc m j * cos ((s : ℕ) * phi m j) * ((1 - cos (phi m j)) / 2) ^ (l + 1) =
          cc m j * cos ((s : ℕ) * phi m j) * ((1 - cos (phi m j)) / 2) ^ l / 2 -
          cc m j * cos (((s + 1 : ℕ) : ℝ) * phi m j) * ((1 - cos (phi m j)) / 2) ^ l / 4 -
          cc m j * cos (((s - 1 : ℕ) : ℝ) * phi m j) * ((1 - cos (phi m j)) / 2) ^ l / 4 :=
        fun j _ => by
          have e1 : ((s + 1 : ℕ) : ℝ) * phi m j = (s : ℝ) * phi m j + phi m j := by push_cast; ring
          have e2 : ((s - 1 : ℕ) : ℝ) * phi m j = (s : ℝ) * phi m j - phi m j := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [e1, e2, cos_add, cos_sub]
          ring
      rw [sum_congr rfl this, sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div, ← sum_div,
        hA, hB, hC]
      ring

/-- **LKW19 (6)–(9)**. -/
theorem eq9 : Eq9 := by
  intro m hm l hl
  have h := sum_cc_cos_pow (m := m) l 0 (by omega)
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [show (if l = 0 then (1 : ℝ) else 0) = (0 : ℝ) ^ l by
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · simp
    · rw [ite_eq_right hpos.ne', zero_pow hpos.ne'], ← h]
  refine sum_congr rfl fun j _ => ?_
  have hsin := sin_chebAngle_pos (m := m) j.isLt
  have hx : (chebExp m j)⁻¹ ^ 2 = (1 - cos (phi m j)) / 2 := by
    rw [chebExp, one_div, inv_inv, ← two_chebAngle, cos_two_mul]
    nlinarith [sin_sq_add_cos_sq (chebAngle m j)]
  rw [chebCoeff, pow_mul, hx]
  simp [cc]

end QCertBench.MPFWELL
