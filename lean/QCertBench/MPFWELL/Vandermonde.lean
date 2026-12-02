import QCertBench.MPFWELL.Statement

/-!
# MPFWELL: the square solution (5) of the order conditions (4)

With `x_j = k_j^{−2}` (distinct), the coefficients (5) are the Lagrange basis polynomials at `0`:
`a_j = L_j(0) = ∏_{q≠j} x_q/(x_q − x_j)`. Interpolating `X^l` (`l < m`) at the `m` points and
evaluating at `0` gives (4). Conversely, (4) says `∑_j a_j p(x_j) = p(0)` for every polynomial of
degree `< m`; applied to `L_i` it gives `a_i = L_i(0)`.
-/

namespace QCertBench.MPFWELL

open Polynomial Finset

variable {m : ℕ}

/-- The nodes `x_j = k_j^{−2}`. -/
noncomputable def nodes (k : Fin m → ℝ) (j : Fin m) : ℝ := (k j)⁻¹ ^ 2

lemma nodes_injective {k : Fin m → ℝ} (hk : ∀ j, 0 < k j) (hinj : Function.Injective k) :
    Function.Injective (nodes k) := by
  intro i j h
  apply hinj
  have hi := hk i
  have hj := hk j
  have h2 : (k i)⁻¹ = (k j)⁻¹ := by
    exact (pow_left_inj₀ (inv_nonneg.2 hi.le) (inv_nonneg.2 hj.le) two_ne_zero).1 h
  exact inv_injective h2

/-- `L_j(0) = a_j` of (5). -/
lemma eval_basis_zero {k : Fin m → ℝ} (hk : ∀ j, 0 < k j) (hinj : Function.Injective k)
    (j : Fin m) : (Lagrange.basis univ (nodes k) j).eval 0 = lagrangeCoeff k j := by
  rw [Lagrange.basis, eval_prod, lagrangeCoeff]
  refine prod_congr rfl fun q hq => ?_
  have hqj : q ≠ j := ne_of_mem_erase hq
  have hkq := hk q
  have hkj := hk j
  have hne : k q ≠ k j := fun h => hqj (hinj h)
  have hsq : (k q) ^ 2 ≠ (k j) ^ 2 := by
    intro h
    exact hne ((pow_left_inj₀ hkq.le hkj.le two_ne_zero).1 h)
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, nodes, nodes]
  have h1 : (k j)⁻¹ ^ 2 - (k q)⁻¹ ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    apply hsq
    have := congrArg (·⁻¹) h
    simp only [inv_pow, inv_inv] at this
    exact this.symm
  have h2 : 1 - (k q / k j) ^ 2 ≠ 0 := by
    rw [sub_ne_zero, div_pow, ne_eq, eq_div_iff (pow_ne_zero 2 hkj.ne'), one_mul]
    exact fun h => hsq h.symm
  field_simp
  ring

/-- For a solution of (4), `∑_j a_j p(x_j) = p(0)` when `deg p < m`. -/
lemma sum_eval_of_orderConditions {k a : Fin m → ℝ} (h : OrderConditions m k a) (p : ℝ[X])
    (hp : p.natDegree < m) : ∑ j, a j * p.eval (nodes k j) = p.eval 0 := by
  simp_rw [eval_eq_sum_range' hp, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l < m := mem_range.1 hl
  have key := h l hl'
  have : ∑ j, a j * (p.coeff l * nodes k j ^ l) = p.coeff l * ∑ j, a j * (k j)⁻¹ ^ (2 * l) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [nodes, ← pow_mul]
    ring
  rw [this, key]
  rcases Nat.eq_zero_or_pos l with rfl | hpos
  · simp
  · rw [ite_eq_right hpos.ne', zero_pow hpos.ne']

/-- **LKW19 (5)**. -/
theorem eq5 : Eq5 := by
  intro m k hk hinj
  have hxinj := nodes_injective hk hinj
  have hInjOn : Set.InjOn (nodes k) (univ : Finset (Fin m)) := hxinj.injOn
  refine ⟨fun l hl => ?_, fun a ha => ?_⟩
  · -- interpolate `X^l` and evaluate at `0`
    have hdeg : ((X : ℝ[X]) ^ l).degree < (univ : Finset (Fin m)).card := by
      rw [degree_X_pow, card_univ, Fintype.card_fin]
      exact_mod_cast hl
    have hint := Lagrange.eq_interpolate hInjOn hdeg
    have h0 := congrArg (eval 0) hint
    rw [Lagrange.interpolate_apply, eval_finsetSum] at h0
    simp only [eval_mul, eval_C, eval_pow, eval_X] at h0
    rw [eq_comm] at h0
    have h0' : ∑ j, nodes k j ^ l * lagrangeCoeff k j = (0 : ℝ) ^ l := by
      rw [← h0]
      refine sum_congr rfl fun j _ => ?_
      rw [eval_basis_zero hk hinj]
    rw [show (if l = 0 then (1 : ℝ) else 0) = (0 : ℝ) ^ l by
      rcases Nat.eq_zero_or_pos l with rfl | hpos
      · simp
      · rw [ite_eq_right hpos.ne', zero_pow hpos.ne'], ← h0']
    refine sum_congr rfl fun j _ => ?_
    rw [nodes, ← pow_mul]
    ring
  · -- uniqueness: apply the functional to the Lagrange basis
    funext i
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exact absurd i.isLt (by omega)
    have hdeg : (Lagrange.basis univ (nodes k) i).natDegree < m := by
      have hd := Lagrange.degree_basis hInjOn (mem_univ i)
      rw [card_univ, Fintype.card_fin] at hd
      rw [natDegree_eq_of_degree_eq_some hd]
      omega
    have hs := sum_eval_of_orderConditions ha _ hdeg
    rw [eval_basis_zero hk hinj] at hs
    rw [← hs, sum_eq_single i]
    · rw [Lagrange.eval_basis_self hInjOn (mem_univ i), mul_one]
    · intro j _ hji
      rw [Lagrange.eval_basis_of_ne (Ne.symm hji) (mem_univ j), mul_zero]
    · simp

end QCertBench.MPFWELL
