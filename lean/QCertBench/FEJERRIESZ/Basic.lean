import QCertBench.FEJERRIESZ.Statement

/-!
# FEJERRIESZ: the unit circle, the conjugate reversal and `e^{−inθ}R(e^{iθ})`

* `circle_infinite`, `eq_zero_of_eval_circle`: a polynomial vanishing on `𝕋` is zero (the identity
  theorem MW23 use after (35), for polynomials);
* `rev N R = ∑_{j ≤ N} R_j* x^{N−j}` and `eval_rev`: `rev N R (u) = u^N · R((ū)⁻¹)*`;
* `hv n R z = z^{−n}R(z)`, MW23's `e^{−inθ}R(e^{iθ})` (34) at `z = e^{iθ}`;
* `self_inversive`: if `hv n R` is real on `𝕋` and `deg R ≤ 2n` then `R = rev (2n) R` (35), so
  `R(1/w̄) = 0` when `R(w) = 0`, and `R_{2n} = R_0*`;
* `NN z`: `z` is real and `≥ 0`; the set is closed.
-/

namespace QCertBench.FEJERRIESZ

open Complex Polynomial Finset

noncomputable section

/-! ## The unit circle -/

lemma circle_infinite : {z : ℂ | ‖z‖ = 1}.Infinite := by
  have hs : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
  refine Set.infinite_of_injOn_mapsTo (f := fun t : ℝ => (t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℝ) * I)
    ?_ ?_ hs
  · intro a _ b _ hab
    have := congrArg Complex.re hab
    simpa using this
  · intro t ht
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    simp only [Set.mem_setOf_eq]
    have h2 : ‖(t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℝ) * I‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      nlinarith [Real.sq_sqrt h1]
    nlinarith [norm_nonneg ((t : ℂ) + (Real.sqrt (1 - t ^ 2) : ℝ) * I)]

lemma eq_zero_of_eval_circle {p : ℂ[X]} (h : ∀ z : ℂ, ‖z‖ = 1 → p.eval z = 0) : p = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot p (circle_infinite.mono fun z hz => h z hz)

lemma ne_zero_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  rintro rfl
  simp at hz

lemma conj_eq_inv_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : (starRingEnd ℂ) z = z⁻¹ := by
  have h : (starRingEnd ℂ) z * z = 1 := by
    rw [Complex.conj_mul', hz]
    norm_num
  exact eq_inv_of_mul_eq_one_left h

lemma inv_conj_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : ((starRingEnd ℂ) z)⁻¹ = z := by
  rw [conj_eq_inv_of_norm_one hz, inv_inv]

/-! ## Nonnegative reals in `ℂ` -/

/-- `z` is real and `≥ 0`. -/
def NN (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re

lemma isClosed_NN : IsClosed {z : ℂ | NN z} :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)

lemma NN_iff {z : ℂ} : NN z ↔ ∃ r : ℝ, 0 ≤ r ∧ z = r := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨z.re, h2, Complex.ext (by simp) (by simp [h1])⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨by simp, by simpa using hr⟩

lemma NN_div {z : ℂ} {r : ℝ} (hz : NN z) (hr : 0 < r) : NN (z / r) := by
  obtain ⟨s, hs, rfl⟩ := NN_iff.1 hz
  exact NN_iff.2 ⟨s / r, div_nonneg hs hr.le, by push_cast; ring⟩

/-! ## The conjugate reversal -/

/-- `rev N R = ∑_{j ≤ N} R_j* x^{N−j}`. -/
def rev (N : ℕ) (R : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ range (N + 1), C ((starRingEnd ℂ) (R.coeff j)) * X ^ (N - j)

lemma natDegree_rev_le (N : ℕ) (R : ℂ[X]) : (rev N R).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  omega

lemma eval_rev {N : ℕ} {R : ℂ[X]} (hR : R.natDegree ≤ N) {u : ℂ} (hu : u ≠ 0) :
    (rev N R).eval u = u ^ N * (starRingEnd ℂ) (R.eval ((starRingEnd ℂ) u)⁻¹) := by
  rw [rev, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hR), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, map_inv₀, Complex.conj_conj,
    inv_pow]
  have e : u ^ N = u ^ (N - j) * u ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
  rw [e]
  field_simp

lemma coeff_rev_top (N : ℕ) (R : ℂ[X]) : (rev N R).coeff N = (starRingEnd ℂ) (R.coeff 0) := by
  rw [rev, finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [coeff_C_mul_X_pow, if_neg]
    have := Finset.mem_range.1 hj
    omega
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos N)) h

/-! ## `e^{−inθ}R(e^{iθ})` -/

/-- `z^{−n}R(z)`: at `z = e^{iθ}` this is MW23's `e^{−inθ}R(e^{iθ})` (34). -/
def hv (n : ℕ) (R : ℂ[X]) (z : ℂ) : ℂ := z⁻¹ ^ n * R.eval z

/-- **(35), self-inversive.** If `z^{−n}R(z)` is real on `𝕋` and `deg R ≤ 2n`, then
`R = rev (2n) R`. -/
lemma self_inversive {n : ℕ} {R : ℂ[X]} (hR : R.natDegree ≤ 2 * n)
    (hreal : ∀ z : ℂ, ‖z‖ = 1 → (hv n R z).im = 0) : R = rev (2 * n) R := by
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_circle
  intro z hz
  have h0 := ne_zero_of_norm_one hz
  rw [eval_sub, eval_rev hR h0, inv_conj_of_norm_one hz, sub_eq_zero]
  have hc : (starRingEnd ℂ) (hv n R z) = hv n R z := Complex.conj_eq_iff_im.2 (hreal z hz)
  rw [hv, map_mul, map_pow, map_inv₀, conj_eq_inv_of_norm_one hz, inv_inv] at hc
  have hzn : z ^ n ≠ 0 := pow_ne_zero _ h0
  have key : R.eval z = z ^ n * (z ^ n * (starRingEnd ℂ) (R.eval z)) := by
    rw [hc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
  calc R.eval z = z ^ n * (z ^ n * (starRingEnd ℂ) (R.eval z)) := key
    _ = z ^ (2 * n) * (starRingEnd ℂ) (R.eval z) := by rw [two_mul, pow_add]; ring

lemma root_pair {n : ℕ} {R : ℂ[X]} (hR : R.natDegree ≤ 2 * n)
    (hreal : ∀ z : ℂ, ‖z‖ = 1 → (hv n R z).im = 0) {w : ℂ} (hw : w ≠ 0) (hroot : R.eval w = 0) :
    R.eval ((starRingEnd ℂ) w)⁻¹ = 0 := by
  have hu : ((starRingEnd ℂ) w)⁻¹ ≠ 0 := inv_ne_zero ((_root_.map_ne_zero _).2 hw)
  rw [self_inversive hR hreal, eval_rev hR hu, map_inv₀, Complex.conj_conj, inv_inv, hroot,
    map_zero, mul_zero]

lemma coeff_top_eq {n : ℕ} {R : ℂ[X]} (hR : R.natDegree ≤ 2 * n)
    (hreal : ∀ z : ℂ, ‖z‖ = 1 → (hv n R z).im = 0) :
    R.coeff (2 * n) = (starRingEnd ℂ) (R.coeff 0) := by
  conv_lhs => rw [self_inversive hR hreal]
  exact coeff_rev_top _ _

end

end QCertBench.FEJERRIESZ
