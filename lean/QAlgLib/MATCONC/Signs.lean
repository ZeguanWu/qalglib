import QAlgLib.MATCONC.Lieb
import QAlgLib.MATCONC.Rademacher

/-!
# MATCONC: the matrix Laplace transform of a Rademacher series

`Tro12` (arXiv:1004.4389v7), for self-adjoint `A_k` and independent signs `ε_k`:

* Lemma 4.3 (p. 15) with (2.4) (p. 8): `E e^{εA} = cosh A ≼ e^{A²/2}`. It is used in the form of (3.8)
  (p. 12), `log E e^{εA} ≼ A²/2`. Both sides are functions of `A`, so the transfer rule (2.2) (p. 7)
  gives it from `log cosh x ≤ x²/2` (`exp_logCosh`, `psd_logCosh`); Tropp's general (3.8) uses that the
  logarithm is operator monotone (2.8).
* Lemma 3.4 (p. 11), the subadditivity of the matrix cumulant generating function: Lieb's theorem and
  Jensen's inequality (Corollary 3.3, pp. 10–11), one variable at a time. For signs, the expectation
  over one `ε_k` is the average of two values, and the induction is over the index set
  (`sum_trExp_le`).
* The proof of Corollary 3.7 (p. 12): `E tr e^{θ∑ε_kA_k} ≤ d · e^{θ²v/2}` when `∑A_k² ≼ vI`
  (`sum_trExp_series_le`), because the trace of a positive definite matrix is at most `d` times its
  largest eigenvalue (`trExp_le`). Tropp inserts (3.8) under the trace by the monotonicity (2.5) of the
  trace exponential, cited there to Petz. Here the order is used before the trace is taken:
  `∑_k log E e^{θε_kA_k} ≼ (θ²/2) ∑_k A_k² ≼ (θ²v/2) I`, so (2.5) is not needed.

Expectations over the signs are written as sums over all `σ : ι → Bool`, with the sign
`pm (σ k) = ±1`.
-/

namespace QAlgLib.MATCONC

open Matrix QAlgLib.MMW
open scoped ComplexOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `tr e^Z ≤ d e^c` when `Z ≼ cI`: the trace of a positive definite matrix is at most `d` times its
largest eigenvalue (`Tro12`, proof of Corollary 3.7). -/
lemma trExp_le {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) {c : ℝ}
    (h : ((c : ℂ) • (1 : Matrix n n ℂ) - Z).PosSemidef) :
    trExp Z ≤ Fintype.card n * Real.exp c := by
  have e : (c : ℂ) • (1 : Matrix n n ℂ) - Z = specFun hZ (fun x => c - x) := by
    rw [specFun_sub, specFun_id, specFun_const]
  rw [e] at h
  have h1 : ∀ i, Real.exp (hZ.eigenvalues i) ≤ Real.exp c := fun i =>
    Real.exp_le_exp.2 (sub_nonneg.1 (nonneg_of_specFun_psd hZ _ h i))
  rw [trExp, exp_eq_specFun hZ, trace_specFun, Complex.re_sum]
  simp only [Complex.ofReal_re]
  calc ∑ i, Real.exp (hZ.eigenvalues i) ≤ ∑ _i : n, Real.exp c := Finset.sum_le_sum fun i _ => h1 i
    _ = Fintype.card n * Real.exp c := by simp

/-! ## One sign -/

/-- `log cosh A`, the matrix cumulant generating function `log E e^{εA}` of one sign. -/
def logCosh {A : Matrix n n ℂ} (hA : A.IsHermitian) : Matrix n n ℂ :=
  specFun hA (fun x => Real.log (Real.cosh x))

lemma isHermitian_logCosh {A : Matrix n n ℂ} (hA : A.IsHermitian) : (logCosh hA).IsHermitian :=
  isHermitian_specFun hA _

/-- `E e^{εA} = (e^A + e^{−A})/2 = cosh A` (`Tro12`, proof of Lemma 4.3). -/
lemma exp_logCosh {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    NormedSpace.exp (logCosh hA) =
      ((1 / 2 : ℝ) : ℂ) • NormedSpace.exp A + ((1 / 2 : ℝ) : ℂ) • NormedSpace.exp (-A) := by
  have h : NormedSpace.exp (-A) = specFun hA (fun x => Real.exp (-x)) := by
    simpa using exp_smul_eq_specFun hA (-1)
  rw [logCosh, exp_specFun, exp_eq_specFun hA, h, ← specFun_smul, ← specFun_smul, ← specFun_add]
  exact specFun_congr hA fun i => by rw [Real.exp_log (Real.cosh_pos _), Real.cosh_eq]; ring

/-- **`Tro12` Lemma 4.3 with (2.4)**, in logarithmic form: `log E e^{εA} ≼ A²/2`. -/
lemma psd_logCosh {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (((1 / 2 : ℝ) : ℂ) • A ^ 2 - logCosh hA).PosSemidef := by
  rw [← specFun_sq hA, ← specFun_smul, logCosh, ← specFun_sub]
  refine specFun_psd hA _ fun i => ?_
  have h := (Real.log_le_iff_le_exp (Real.cosh_pos _)).2
    (Real.cosh_le_exp_half_sq (hA.eigenvalues i))
  linarith

/-! ## All signs -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Flip the sign with index `k`. -/
def flipAt (k : ι) (σ : ι → Bool) : ι → Bool := Function.update σ k (!σ k)

omit [Fintype ι] in
lemma involutive_flipAt (k : ι) : Function.Involutive (flipAt k) := by
  intro σ
  simp [flipAt]

lemma sum_flipAt (k : ι) (F : (ι → Bool) → ℝ) : ∑ σ, F (flipAt k σ) = ∑ σ, F σ :=
  Equiv.sum_comp (involutive_flipAt k).toPerm F

/-- **`Tro12` Lemma 3.4 for signs**: `E tr exp(H + ∑ ε_k A_k) ≤ tr exp(H + ∑ log E e^{ε_k A_k})`, with
`M_k = log E e^{ε_k A_k}` given by its exponential. -/
theorem sum_trExp_le {A M : ι → Matrix n n ℂ} (hA : ∀ k, (A k).IsHermitian)
    (hM : ∀ k, (M k).IsHermitian)
    (h : ∀ k, NormedSpace.exp (M k) =
      ((1 / 2 : ℝ) : ℂ) • NormedSpace.exp (A k) + ((1 / 2 : ℝ) : ℂ) • NormedSpace.exp (-A k))
    (s : Finset ι) : ∀ H : Matrix n n ℂ, H.IsHermitian →
      ∑ σ : ι → Bool, trExp (H + ∑ k ∈ s, ((pm (σ k) : ℝ) : ℂ) • A k) ≤
        (Fintype.card (ι → Bool) : ℝ) * trExp (H + ∑ k ∈ s, M k) := by
  induction s using Finset.induction_on with
  | empty =>
    intro H _
    simp
  | insert k s hk ih =>
    intro H hH
    set F : (ι → Bool) → ℝ :=
      fun σ => trExp (H + ∑ j ∈ insert k s, ((pm (σ j) : ℝ) : ℂ) • A j) with hF
    set K : (ι → Bool) → Matrix n n ℂ := fun σ => H + ∑ j ∈ s, ((pm (σ j) : ℝ) : ℂ) • A j with hKdef
    have hK : ∀ σ, (K σ).IsHermitian := fun σ =>
      hH.add (isSelfAdjoint_sum _ fun j _ => IsSelfAdjoint.smul (Complex.conj_ofReal _) (hA j))
    have hsum : ∀ σ, F σ = trExp (K σ + ((pm (σ k) : ℝ) : ℂ) • A k) := by
      intro σ
      simp only [hF, hKdef]
      rw [Finset.sum_insert hk]
      congr 1
      abel
    have hflip : ∀ σ, F (flipAt k σ) = trExp (K σ + ((pm (!σ k) : ℝ) : ℂ) • A k) := by
      intro σ
      rw [hsum]
      have h1 : K (flipAt k σ) = K σ := by
        simp only [hKdef]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≠ k := fun e => hk (e ▸ hj)
        simp [flipAt, hjk]
      rw [h1]
      simp [flipAt]
    have hstep : ∀ σ, F σ + F (flipAt k σ) ≤ 2 * trExp (K σ + M k) := by
      intro σ
      have hL := lieb_exp (hK σ) (hM k) (hA k) (hA k).neg (by norm_num) (by norm_num) (by norm_num)
        (h k)
      rw [hflip, hsum]
      cases σ k
      · simp only [pm, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_neg,
          Complex.ofReal_one, neg_smul, one_smul]
        linarith
      · simp only [pm, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_neg,
          Complex.ofReal_one, neg_smul, one_smul]
        linarith
    have hih := ih (H + M k) (hH.add (hM k))
    have e1 : ∀ σ, K σ + M k = H + M k + ∑ j ∈ s, ((pm (σ j) : ℝ) : ℂ) • A j := by
      intro σ
      simp only [hKdef]
      abel
    have e2 : H + ∑ j ∈ insert k s, M j = H + M k + ∑ j ∈ s, M j := by
      rw [Finset.sum_insert hk, add_assoc]
    have h2 : ∑ σ, (F σ + F (flipAt k σ)) ≤ 2 * ∑ σ, trExp (K σ + M k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun σ _ => hstep σ
    have h3 : ∑ σ, (F σ + F (flipAt k σ)) = 2 * ∑ σ, F σ := by
      rw [Finset.sum_add_distrib, sum_flipAt]
      ring
    rw [h3, Finset.sum_congr rfl fun σ _ => congrArg trExp (e1 σ)] at h2
    rw [e2]
    exact le_trans (by linarith) hih

/-- **The trace bound in the proof of `Tro12` Corollary 3.7**, for a Rademacher series
(`g(θ) = θ²/2`): if `∑_k A_k² ≼ vI`, then `E tr exp(θ ∑_k ε_k A_k) ≤ d · e^{θ²v/2}`. -/
theorem sum_trExp_series_le {A : ι → Matrix n n ℂ} (hA : ∀ k, (A k).IsHermitian) {v : ℝ}
    (hv : ((v : ℂ) • (1 : Matrix n n ℂ) - ∑ k, A k ^ 2).PosSemidef) (θ : ℝ) :
    ∑ σ : ι → Bool, trExp ((θ : ℂ) • ∑ k, ((pm (σ k) : ℝ) : ℂ) • A k) ≤
      (Fintype.card (ι → Bool) : ℝ) * (Fintype.card n * Real.exp (θ ^ 2 * v / 2)) := by
  have hB : ∀ k, ((θ : ℂ) • A k).IsHermitian := fun k =>
    IsSelfAdjoint.smul (Complex.conj_ofReal _) (hA k)
  have h1 := sum_trExp_le hB (fun k => isHermitian_logCosh (hB k)) (fun k => exp_logCosh (hB k))
    Finset.univ 0 isHermitian_zero
  have e1 : ∀ σ : ι → Bool, (0 : Matrix n n ℂ) + ∑ k, ((pm (σ k) : ℝ) : ℂ) • ((θ : ℂ) • A k) =
      (θ : ℂ) • ∑ k, ((pm (σ k) : ℝ) : ℂ) • A k := by
    intro σ
    rw [zero_add, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  simp only [e1] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [zero_add]
  refine trExp_le (isSelfAdjoint_sum _ fun k _ => isHermitian_logCosh (hB k)) ?_
  have e2 : ((θ ^ 2 * v / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - ∑ k, logCosh (hB k) =
      ((θ ^ 2 / 2 : ℝ) : ℂ) • ((v : ℂ) • (1 : Matrix n n ℂ) - ∑ k, A k ^ 2) +
        ∑ k, (((1 / 2 : ℝ) : ℂ) • ((θ : ℂ) • A k) ^ 2 - logCosh (hB k)) := by
    have e3 : ∑ k, ((1 / 2 : ℝ) : ℂ) • ((θ : ℂ) • A k) ^ 2 =
        ((θ ^ 2 / 2 : ℝ) : ℂ) • ∑ k, A k ^ 2 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_pow, smul_smul]
      congr 1
      push_cast
      ring
    rw [Finset.sum_sub_distrib, e3, smul_sub, smul_smul]
    have e4 : ((θ ^ 2 / 2 : ℝ) : ℂ) * (v : ℂ) = ((θ ^ 2 * v / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e4]
    abel
  rw [e2]
  exact (hv.smul (Complex.zero_le_real.2 (by positivity))).add
    (posSemidef_sum _ fun k _ => psd_logCosh (hB k))

end

end QAlgLib.MATCONC
