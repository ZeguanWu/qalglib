import QCertBench.FEJERRIESZ.Factor

/-!
# FEJERRIESZ: the four claims

* `fejerRiesz`: `trigPoly d h θ = e^{−idθ}R(e^{iθ})` with `R = ∑_k h_k x^{k+d}` (MW23 (34)), and
  `factor`;
* `complement`: for `H = 1 − |P|²` (MW23 (33)), `R = x^d − P · rev d P` with `d = deg P`, since
  `P(z)* = z^{−d}(rev d P)(z)` on `𝕋`;
* `complementExact`: `Q ≠ 0` when `|P|² < 1` somewhere, and `x^{d − deg Q}Q` has degree `d` and
  the same modulus on `𝕋`;
* `not_theorem4FwdAsPrinted`: for `P = x`, `|Q|² = 0` on `𝕋`, so `Q = 0` and `deg Q = ⊥ ≠ 1`.
-/

namespace QCertBench.FEJERRIESZ

open Complex Polynomial Finset

noncomputable section

/-! ## Fejér–Riesz -/

/-- `R(z) = ∑_{k ∈ [−d, d]} h_k z^{k+d}`, so that `H(θ) = e^{−idθ}R(e^{iθ})` (MW23 (34)). -/
def rOf (d : ℕ) (h : ℤ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.Icc (-(d : ℤ)) d, C (h k) * X ^ (k + d).toNat

lemma natDegree_rOf (d : ℕ) (h : ℤ → ℂ) : (rOf d h).natDegree ≤ 2 * d := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  have hk' := Finset.mem_Icc.1 hk
  apply Int.toNat_le.2
  push_cast
  omega

lemma trigPoly_eq (d : ℕ) (h : ℤ → ℂ) (θ : ℝ) :
    trigPoly d h θ = hv d (rOf d h) (cexp (θ * I)) := by
  rw [trigPoly, hv, rOf, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_Icc.1 hk
  have hm : (((k + d).toNat : ℕ) : ℂ) = (k : ℂ) + d := by
    have : (((k + d).toNat : ℕ) : ℤ) = k + d := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [eval_mul, eval_C, eval_pow, eval_X, ← Complex.exp_neg, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, hm, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

theorem fejerRiesz : FejerRiesz := by
  intro d h hH
  have hnn : ∀ z : ℂ, ‖z‖ = 1 → NN (hv d (rOf d h) z) := by
    intro z hz
    have hz' : cexp (arg z * I) = z := by
      have := norm_mul_exp_arg_mul_I z
      rwa [hz, ofReal_one, one_mul] at this
    rw [← hz', ← trigPoly_eq]
    exact hH (arg z)
  obtain ⟨Q, hQ, hQe⟩ := factor d (rOf d h) (natDegree_rOf d h) hnn
  exact ⟨Q, hQ, fun θ => by rw [trigPoly_eq]; exact hQe _ (Complex.norm_exp_ofReal_mul_I θ)⟩

/-! ## MW23 Theorem 4, "⟹" -/

/-- `R = x^d − P · rev d P` with `d = deg P`: on `𝕋`, `z^{−d}R(z) = 1 − |P(z)|²`. -/
def rOfP (P : ℂ[X]) : ℂ[X] := X ^ P.natDegree - P * rev P.natDegree P

lemma natDegree_rOfP (P : ℂ[X]) : (rOfP P).natDegree ≤ 2 * P.natDegree := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_X_pow]
    omega
  · refine natDegree_mul_le.trans ?_
    have := natDegree_rev_le P.natDegree P
    omega

lemma hv_rOfP (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    hv P.natDegree (rOfP P) z = ((1 - ‖P.eval z‖ ^ 2 : ℝ) : ℂ) := by
  have hz0 := ne_zero_of_norm_one hz
  rw [hv, rOfP, eval_sub, eval_pow, eval_X, eval_mul, eval_rev le_rfl hz0,
    inv_conj_of_norm_one hz]
  have hn : ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) = P.eval z * (starRingEnd ℂ) (P.eval z) := by
    rw [mul_comm, Complex.conj_mul']
    push_cast
    ring
  rw [Complex.ofReal_sub, Complex.ofReal_one, hn]
  have hzz : z⁻¹ ^ P.natDegree * z ^ P.natDegree = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hz0, one_pow]
  linear_combination (1 - P.eval z * (starRingEnd ℂ) (P.eval z)) * hzz

theorem complement : Complement := by
  intro P hP
  have hnn : ∀ z : ℂ, ‖z‖ = 1 → NN (hv P.natDegree (rOfP P) z) := fun z hz => by
    rw [hv_rOfP P hz]
    exact NN_iff.2 ⟨_, by linarith [hP z hz], rfl⟩
  obtain ⟨Q, hQ, hQe⟩ := factor _ _ (natDegree_rOfP P) hnn
  refine ⟨Q, hQ, fun z hz => ?_⟩
  have h1 := hQe z hz
  rw [hv_rOfP P hz] at h1
  have h2 := Complex.ofReal_injective h1
  linarith

theorem complementExact : ComplementExact := by
  intro P hP ⟨z₀, hz₀, hlt⟩
  obtain ⟨Q, hQ, hQe⟩ := complement P hP
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    have h1 := hQe z₀ hz₀
    simp only [eval_zero, norm_zero] at h1
    nlinarith
  refine ⟨X ^ (P.natDegree - Q.natDegree) * Q, ?_, fun z hz => ?_⟩
  · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hQ0, natDegree_X_pow]
    omega
  · rw [eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact hQe z hz

/-- **MW23 Theorem 4's "`deg(P) = deg(Q)`" is false**: `P = x`. -/
theorem not_theorem4FwdAsPrinted : ¬ Theorem4FwdAsPrinted := by
  intro h
  obtain ⟨Q, hdeg, hQ⟩ := h X fun z hz => by rw [eval_X, hz]; norm_num
  have hQ0 : Q = 0 := eq_zero_of_eval_circle fun z hz => by
    have h1 := hQ z hz
    rw [eval_X, hz] at h1
    have h2 : ‖Q.eval z‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
  rw [hQ0, degree_X, degree_zero] at hdeg
  exact WithBot.coe_ne_bot hdeg

end

end QCertBench.FEJERRIESZ
