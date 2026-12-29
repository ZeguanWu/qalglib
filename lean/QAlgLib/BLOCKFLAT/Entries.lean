import QAlgLib.BLOCKFLAT.Setup
import QAlgLib.DENSITY.Purify
import QAlgLib.MATCONC.Main
import QAlgLib.MATCONC.Sanity

/-!
# BLOCKFLAT: a choice of `D₂` with all entries small (YZZ26 Eqs. (16)–(25), pp. 3–4)

The first half of the proof of Lemma III.1. `D₂ = diag(ξ₁, …, ξ_d)` has independent Rademacher
entries: `signDiag ω` for independent fair coins `ω` (item `MATCONC`'s `coins`). Here `d = 2^n`.

* `coef`, `entry_eq` (16): `(U D₂ H_d)_{pq} = ∑_ℓ ξ_ℓ c_ℓ` with `c_ℓ = d^{−1/2} U_{pℓ} σ_{ℓq}`.
* `sum_norm_coef_sq` (17): `∑_ℓ |c_ℓ|² = 1/d`.
* `prob_re_entry_ge`, `prob_im_entry_ge` (18)–(21): Hoeffding's inequality for the real and the
  imaginary part. It is item `MATCONC`'s `rademacherHoeffding` with `s = 1/d`. That form is for
  Rademacher sums, whose mean is `0`, so the means in (18)–(19) need no separate step.
* `prob_entry_ge` (22), `prob_exists_entry_ge` (23)–(24), `exists_signs_entries` (25).
-/

namespace QAlgLib.BLOCKFLAT

open Matrix MeasureTheory QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-! ## Random phase oracles -/

/-- The diagonal matrix with the signs given by the coins `ω`. For independent fair coins it is
YZZ26's `diag(ξ₁, …, ξ_d)` with independent Rademacher variables `ξ_ℓ`. -/
def signDiag (ω : Qubits n → Bool) : Op n :=
  Matrix.diagonal fun ℓ => ((MATCONC.sgn (ω ℓ) : ℝ) : ℂ)

lemma isPhaseOracle_signDiag (ω : Qubits n → Bool) : IsPhaseOracle (signDiag ω) := by
  refine ⟨fun ℓ => ((MATCONC.sgn (ω ℓ) : ℝ) : ℂ), fun ℓ => ?_, rfl⟩
  cases h : ω ℓ <;> simp [MATCONC.sgn, h]

/-- `e^{−m ln x} = x^{−m}`, used for (24) and (38). -/
lemma exp_neg_mul_log {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.exp (-(m * Real.log x)) = (x ^ m)⁻¹ := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hx]

/-! ## One entry of `U D₂ H_d` -/

/-- YZZ26 p. 3: `c_ℓ = d^{−1/2} U_{pℓ} σ_{ℓq}`, with `σ_{ℓq} = (−1)^{ℓ·q} ∈ {1, −1}`. -/
def coef (U : Op n) (p q ℓ : Qubits n) : ℂ :=
  ((√((2 : ℝ) ^ n) : ℝ) : ℂ)⁻¹ * U p ℓ * (-1) ^ ∑ i, (ℓ i : ℕ) * (q i : ℕ)

/-- **Eq. (16)**: `(U D₂ H_d)_{pq} = d^{−1/2} ∑_ℓ U_{pℓ} ξ_ℓ σ_{ℓq} = ∑_ℓ ξ_ℓ c_ℓ`. -/
lemma entry_eq (U : Op n) (ω : Qubits n → Bool) (p q : Qubits n) :
    (U * signDiag ω * COUNT.walsh n) p q =
      ∑ ℓ, ((MATCONC.sgn (ω ℓ) : ℝ) : ℂ) * coef U p q ℓ := by
  rw [mul_apply]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [signDiag, mul_diagonal, walsh_apply, coef]
  ring

/-- **Eq. (17)**: unitarity of `U` gives `∑_ℓ |c_ℓ|² = (1/d) ∑_ℓ |U_{pℓ}|² = 1/d`. -/
lemma sum_norm_coef_sq {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (p q : Qubits n) :
    ∑ ℓ, ‖coef U p q ℓ‖ ^ 2 = 1 / 2 ^ n := by
  have h1 : ∀ ℓ, ‖coef U p q ℓ‖ ^ 2 = 1 / 2 ^ n * ‖U p ℓ‖ ^ 2 := by
    intro ℓ
    rw [coef, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, norm_neg, norm_one, one_pow, mul_one,
      mul_pow, inv_pow, Real.sq_sqrt (by positivity), one_div]
  have h2 : ∑ ℓ, ‖U p ℓ‖ ^ 2 = 1 := by
    have h := congrFun (congrFun ((mem_unitaryGroup_iff).1 hU) p) p
    rw [star_eq_conjTranspose, mul_apply, one_apply_eq] at h
    simp only [conjTranspose_apply, Complex.star_def, Complex.mul_conj'] at h
    exact_mod_cast h
  rw [Finset.sum_congr rfl fun ℓ _ => h1 ℓ, ← Finset.mul_sum, h2, mul_one]

/-- **Eqs. (18) and (20)**: `Re (U D₂ H_d)_{pq} = ∑_ℓ ξ_ℓ u_ℓ` with `u_ℓ = Re c_ℓ`, and
`Pr{|Re (U D₂ H_d)_{pq}| ≥ t} ≤ 2 exp(−dt²/2)` for every `t ≥ 0`. -/
lemma prob_re_entry_ge {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (p q : Qubits n) {t : ℝ}
    (ht : 0 ≤ t) :
    (MATCONC.coins (Qubits n)).real {ω | t ≤ |((U * signDiag ω * COUNT.walsh n) p q).re|} ≤
      2 * Real.exp (-(2 ^ n * t ^ 2 / 2)) := by
  have h1 : ∑ ℓ, (coef U p q ℓ).re ^ 2 ≤ 1 / 2 ^ n := by
    rw [← sum_norm_coef_sq hU p q]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have h2 := MATCONC.rademacherHoeffding _ (MATCONC.coins (Qubits n)) _ _
    (MATCONC.isRademacherFamily_coins (Qubits n)) (fun ℓ => (coef U p q ℓ).re) _ h1 t ht
  rw [MATCONC.hoeffding_rhs] at h2
  have h3 : ∀ ω : Qubits n → Bool, ((U * signDiag ω * COUNT.walsh n) p q).re =
      ∑ ℓ, MATCONC.sgn (ω ℓ) * (coef U p q ℓ).re := by
    intro ω
    rw [entry_eq, Complex.re_sum]
    exact Finset.sum_congr rfl fun ℓ _ => Complex.re_ofReal_mul _ _
  simpa only [h3] using h2

/-- **Eqs. (19) and (21)**: `Im (U D₂ H_d)_{pq} = ∑_ℓ ξ_ℓ v_ℓ` with `v_ℓ = Im c_ℓ`, and
`Pr{|Im (U D₂ H_d)_{pq}| ≥ t} ≤ 2 exp(−dt²/2)` for every `t ≥ 0`. -/
lemma prob_im_entry_ge {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (p q : Qubits n) {t : ℝ}
    (ht : 0 ≤ t) :
    (MATCONC.coins (Qubits n)).real {ω | t ≤ |((U * signDiag ω * COUNT.walsh n) p q).im|} ≤
      2 * Real.exp (-(2 ^ n * t ^ 2 / 2)) := by
  have h1 : ∑ ℓ, (coef U p q ℓ).im ^ 2 ≤ 1 / 2 ^ n := by
    rw [← sum_norm_coef_sq hU p q]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have h2 := MATCONC.rademacherHoeffding _ (MATCONC.coins (Qubits n)) _ _
    (MATCONC.isRademacherFamily_coins (Qubits n)) (fun ℓ => (coef U p q ℓ).im) _ h1 t ht
  rw [MATCONC.hoeffding_rhs] at h2
  have h3 : ∀ ω : Qubits n → Bool, ((U * signDiag ω * COUNT.walsh n) p q).im =
      ∑ ℓ, MATCONC.sgn (ω ℓ) * (coef U p q ℓ).im := by
    intro ω
    rw [entry_eq, Complex.im_sum]
    exact Finset.sum_congr rfl fun ℓ _ => Complex.im_ofReal_mul _ _
  simpa only [h3] using h2

/-- YZZ26 p. 4: if `|z| ≥ α`, then `|Re z|` or `|Im z|` is at least `α/√2`. -/
lemma le_abs_re_or_le_abs_im {z : ℂ} {α : ℝ} (h : α ≤ ‖z‖) :
    α / √2 ≤ |z.re| ∨ α / √2 ≤ |z.im| := by
  rw [← le_max_iff, div_le_iff₀' (by positivity)]
  exact h.trans (Complex.norm_le_sqrt_two_mul_max z)

/-- **Eq. (22)**: `Pr{|(U D₂ H_d)_{pq}| ≥ α} ≤ 4 exp(−dα²/4)` for every `α ≥ 0`. -/
lemma prob_entry_ge {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (p q : Qubits n) {α : ℝ}
    (hα : 0 ≤ α) :
    (MATCONC.coins (Qubits n)).real {ω | α ≤ ‖(U * signDiag ω * COUNT.walsh n) p q‖} ≤
      4 * Real.exp (-(2 ^ n * α ^ 2 / 4)) := by
  have h0 : 0 ≤ α / √2 := by positivity
  have h1 : {ω : Qubits n → Bool | α ≤ ‖(U * signDiag ω * COUNT.walsh n) p q‖} ⊆
      {ω : Qubits n → Bool | α / √2 ≤ |((U * signDiag ω * COUNT.walsh n) p q).re|} ∪
        {ω : Qubits n → Bool | α / √2 ≤ |((U * signDiag ω * COUNT.walsh n) p q).im|} :=
    fun ω hω => le_abs_re_or_le_abs_im hω
  have h2 : (2 : ℝ) ^ n * (α / √2) ^ 2 / 2 = 2 ^ n * α ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    ring
  have h3 := add_le_add (prob_re_entry_ge hU p q h0) (prob_im_entry_ge hU p q h0)
  rw [h2] at h3
  refine ((measureReal_mono h1).trans (measureReal_union_le _ _)).trans (h3.trans_eq ?_)
  ring

/-! ## All entries of `U D₂ H_d` -/

/-- YZZ26 p. 4: `α = 4 √(ln(2d)/d)`, with `d = 2^n`. -/
def alpha (n : ℕ) : ℝ :=
  4 * √(Real.log (2 * 2 ^ n) / 2 ^ n)

/-- `2d ≥ 2`. -/
lemma two_le_two_mul_pow (n : ℕ) : (2 : ℝ) ≤ 2 * 2 ^ n := by
  have := one_le_pow₀ (n := n) (one_le_two : (1 : ℝ) ≤ 2)
  linarith

lemma log_two_mul_pow_pos (n : ℕ) : 0 < Real.log (2 * 2 ^ n) :=
  Real.log_pos (one_lt_two.trans_le (two_le_two_mul_pow n))

lemma alpha_nonneg (n : ℕ) : 0 ≤ alpha n := by
  rw [alpha]
  positivity

/-- `α² = 16 ln(2d)/d`. -/
lemma alpha_sq (n : ℕ) : alpha n ^ 2 = 16 * (Real.log (2 * 2 ^ n) / 2 ^ n) := by
  rw [alpha, mul_pow, Real.sq_sqrt (div_nonneg (log_two_mul_pow_pos n).le (by positivity))]
  norm_num

/-- **Eqs. (23)–(24)**: the union bound over the `d²` entries gives
`Pr{max_{p,q} |(U D₂ H_d)_{pq}| ≥ α} ≤ 4d² exp(−dα²/4) = 4d² (2d)^{−4} = 1/(4d²) ≤ 1/4`. -/
lemma prob_exists_entry_ge {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    (MATCONC.coins (Qubits n)).real
        {ω | ∃ p q, alpha n ≤ ‖(U * signDiag ω * COUNT.walsh n) p q‖} ≤ 1 / 4 := by
  have hd : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have h1 : {ω : Qubits n → Bool | ∃ p q, alpha n ≤ ‖(U * signDiag ω * COUNT.walsh n) p q‖} =
      ⋃ pq : Qubits n × Qubits n,
        {ω : Qubits n → Bool | alpha n ≤ ‖(U * signDiag ω * COUNT.walsh n) pq.1 pq.2‖} := by
    ext ω
    simp
  have h2 : Real.exp (-(2 ^ n * alpha n ^ 2 / 4)) = ((2 * 2 ^ n) ^ 4)⁻¹ := by
    rw [← exp_neg_mul_log (by positivity) 4, alpha_sq]
    congr 2
    push_cast
    field_simp
    ring
  calc (MATCONC.coins (Qubits n)).real
        {ω | ∃ p q, alpha n ≤ ‖(U * signDiag ω * COUNT.walsh n) p q‖}
      ≤ ∑ pq : Qubits n × Qubits n, (MATCONC.coins (Qubits n)).real
          {ω | alpha n ≤ ‖(U * signDiag ω * COUNT.walsh n) pq.1 pq.2‖} := by
        rw [h1]
        exact measureReal_iUnion_fintype_le _
    _ ≤ ∑ _pq : Qubits n × Qubits n, 4 * ((2 * 2 ^ n) ^ 4)⁻¹ := by
        refine Finset.sum_le_sum fun pq _ => ?_
        rw [← h2]
        exact prob_entry_ge hU pq.1 pq.2 (alpha_nonneg n)
    _ = 1 / (4 * (2 ^ n) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, DENSITY.card_qubits,
          nsmul_eq_mul]
        push_cast
        field_simp
        norm_num
    _ ≤ 1 / 4 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have := one_le_pow₀ (n := 2) hd
        linarith

/-- **Eq. (25)**: some choice of `D₂` satisfies `max_{p,q} |(U D₂ H_d)_{pq}| < α`. -/
theorem exists_signs_entries {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    ∃ ω : Qubits n → Bool, ∀ p q, ‖(U * signDiag ω * COUNT.walsh n) p q‖ < alpha n := by
  by_contra! h
  have h1 : {ω : Qubits n → Bool | ∃ p q, alpha n ≤ ‖(U * signDiag ω * COUNT.walsh n) p q‖} =
      Set.univ := Set.eq_univ_of_forall h
  have h2 := prob_exists_entry_ge hU
  rw [h1, probReal_univ] at h2
  norm_num at h2

end

end QAlgLib.BLOCKFLAT
