import QAlgLib.LIUQDRIFT.Statement
import QAlgLib.LIUQDRIFT.ExpBounds
import QAlgLib.KPTOMO.Chernoff
import QAlgLib.DISCADIAB.Kato

/-!
# LIUQDRIFT: the qDRIFT segments and the bias bound (Chen–Huang–Kueng–Tropp, Proposition 3.2)

`CHKT20`: Chen, Huang, Kueng and Tropp, arXiv:2008.11751, App. B.1.b, cited by `Liu26`
(arXiv:2610.18589v1, App. A1, p. 13) for the first half of the proof of Lemma 4.

* A segment is `V_k = e^{iX_k}` with `X_k = τ_k A_k`, `‖X_k‖ = λ/N` (`norm_X`).
* `E = ∑_k q_k V_k` with `q_k = ‖A_k‖/λ`; the mean of the product of `N` independent segments is
  `E^N` (`sum_weight_smul_orderedProd`).
* `‖E − e^{iA/N}‖ ≤ λ²/N²` from the two bounds of Fact 3.4 (`norm_mean_sub_le`), and the telescoping
  bound for powers of contractions (item DISCADIAB's `norm_pow_sub_pow_le`) gives
  `‖E^N − e^{iA}‖ ≤ λ²/N` (`norm_mean_pow_sub_le`, Proposition 3.2).
* For the martingale of Proposition 3.3: `‖E‖ ≤ 1`, `‖V_k − E‖ ≤ 2λ/N`, and products of segments
  have norm at most `1`.
-/

namespace QAlgLib.LIUQDRIFT

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι]

/-! ## The mean of a product of independent draws -/

/-- The mean of the ordered product of `N` independent draws is the `N`-th power of the mean of one
draw. -/
lemma sum_weight_smul_orderedProd (q : ι → ℝ) (V : ι → Matrix n n ℂ) :
    ∀ N : ℕ, ∑ K : Fin N → ι, (∏ j, q (K j)) • orderedProd V K = (∑ i, q i • V i) ^ N
  | 0 => by simp [orderedProd]
  | N + 1 => by
    rw [pow_succ', ← sum_weight_smul_orderedProd q V N, Finset.sum_mul_sum,
      ← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun K _ => ?_
    have hK : Fin.init ((Fin.snocEquiv fun _ => ι) (i, K)) = K := by
      funext j
      simp [Fin.init]
    simp only [orderedProd, hK]
    simp only [Fin.snocEquiv_apply, Fin.snoc_last, Fin.prod_univ_castSucc, Fin.snoc_castSucc]
    rw [smul_mul_smul_comm, mul_comm (∏ j, q (K j))]

/-! ## Segments -/

omit [Fintype n] [DecidableEq n] in
/-- A sum of Hermitian matrices is Hermitian. -/
lemma isHermitian_sum_univ {f : ι → Matrix n n ℂ} (h : ∀ k, (f k).IsHermitian) :
    (∑ k, f k).IsHermitian :=
  isSelfAdjoint_sum _ fun k _ => h k

section Segments

variable {A : ι → Matrix n n ℂ}

/-- `0 < λ` forces `N = |n| ≥ 1`. -/
lemma nonempty_of_lam_pos (h : 0 < lam A) : Nonempty n := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  have : ∀ k, A k = 0 := fun k => Matrix.ext fun i => isEmptyElim i
  simp [lam, this] at h

lemma prob_nonneg (k : ι) : 0 ≤ prob A k :=
  div_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

lemma sum_prob (h : 0 < lam A) : ∑ k, prob A k = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self h.ne'

/-- The Hermitian generator `X_k = τ_k A_k` of the segment `V_k = e^{iX_k}`. -/
def gen (A : ι → Matrix n n ℂ) (N : ℕ) (k : ι) : Matrix n n ℂ := time A N k • A k

lemma segment_eq (N : ℕ) (k : ι) :
    segment A N k = NormedSpace.exp (Complex.I • gen A N k) :=
  expI_eq_exp_I_smul _ _

lemma isHermitian_gen (hH : ∀ k, (A k).IsHermitian) (N : ℕ) (k : ι) : (gen A N k).IsHermitian :=
  isHermitian_real_smul (hH k) _

lemma norm_gen (hA : ∀ k, A k ≠ 0) (h : 0 < lam A) {N : ℕ} (hN : 0 < N) (k : ι) :
    ‖gen A N k‖ = lam A / N := by
  have hk : 0 < ‖A k‖ := norm_pos_iff.2 (hA k)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [gen, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold time; positivity), time]
  field_simp

/-- `∑_k q_k X_k = A/N`. -/
lemma sum_prob_smul_gen (hA : ∀ k, A k ≠ 0) (h : 0 < lam A) (N : ℕ) :
    ∑ k, prob A k • gen A N k = (1 / (N : ℝ)) • ∑ k, A k := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : 0 < ‖A k‖ := norm_pos_iff.2 (hA k)
  rw [gen, smul_smul, prob, time]
  congr 1
  rcases Nat.eq_zero_or_pos N with hN | hN
  · simp [hN]
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    field_simp

/-- `‖V_k‖ ≤ 1`. -/
lemma norm_segment_le (hH : ∀ k, (A k).IsHermitian) (N : ℕ) (k : ι) : ‖segment A N k‖ ≤ 1 :=
  norm_expI_le_one (hH k) _

/-- `‖V_k − I‖ ≤ λ/N` (Fact 3.4, first bound). -/
lemma norm_segment_sub_one_le [Nonempty n] (hH : ∀ k, (A k).IsHermitian) (hA : ∀ k, A k ≠ 0)
    (h : 0 < lam A) {N : ℕ} (hN : 0 < N) (k : ι) : ‖segment A N k - 1‖ ≤ lam A / N := by
  rw [segment_eq, ← norm_gen hA h hN k]
  exact norm_exp_I_smul_sub_one_le (isHermitian_gen hH N k)

/-- The mean segment `E = ∑_k q_k V_k`. -/
def meanSeg (A : ι → Matrix n n ℂ) (N : ℕ) : Matrix n n ℂ := ∑ k, prob A k • segment A N k

/-- `‖E‖ ≤ 1`. -/
lemma norm_meanSeg_le (hH : ∀ k, (A k).IsHermitian) (h : 0 < lam A) (N : ℕ) :
    ‖meanSeg A N‖ ≤ 1 := by
  calc ‖meanSeg A N‖ ≤ ∑ k, ‖prob A k • segment A N k‖ := norm_sum_le _ _
    _ ≤ ∑ k, prob A k := by
        refine sum_le_sum fun k _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (prob_nonneg k)]
        exact mul_le_of_le_one_right (prob_nonneg k) (norm_segment_le hH N k)
    _ = 1 := sum_prob h

/-- `‖V_k − E‖ ≤ 2λ/N` (`CHKT20`, proof of Proposition 3.3). -/
lemma norm_segment_sub_meanSeg_le [Nonempty n] (hH : ∀ k, (A k).IsHermitian) (hA : ∀ k, A k ≠ 0)
    (h : 0 < lam A) {N : ℕ} (hN : 0 < N) (k : ι) :
    ‖segment A N k - meanSeg A N‖ ≤ 2 * lam A / N := by
  have e : segment A N k - meanSeg A N = ∑ j, prob A j • (segment A N k - segment A N j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_prob h, one_smul, meanSeg]
  rw [e]
  calc ‖∑ j, prob A j • (segment A N k - segment A N j)‖
      ≤ ∑ j, ‖prob A j • (segment A N k - segment A N j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, prob A j * (2 * lam A / N) := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (prob_nonneg j)]
        refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg j)
        have e2 : segment A N k - segment A N j = (segment A N k - 1) - (segment A N j - 1) := by
          abel
        rw [e2]
        have h1 := norm_segment_sub_one_le hH hA h hN k
        have h2 := norm_segment_sub_one_le hH hA h hN j
        exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans (le_of_eq (by ring))
    _ = 2 * lam A / N := by rw [← Finset.sum_mul, sum_prob h, one_mul]

omit [Fintype ι] in
/-- Products of segments have norm at most `1`. -/
lemma norm_orderedProd_le [Nonempty n] {V : ι → Matrix n n ℂ} (hV : ∀ k, ‖V k‖ ≤ 1) :
    ∀ {N : ℕ} (K : Fin N → ι), ‖orderedProd V K‖ ≤ 1
  | 0, _ => by simp [orderedProd]
  | N + 1, K => by
    rw [orderedProd]
    refine (norm_mul_le _ _).trans ?_
    have := norm_orderedProd_le hV (Fin.init K)
    have h0 := norm_nonneg (orderedProd V (Fin.init K))
    nlinarith [hV (K (Fin.last N))]

/-- `‖E^j‖ ≤ 1`. -/
lemma norm_meanSeg_pow_le [Nonempty n] (hH : ∀ k, (A k).IsHermitian) (h : 0 < lam A) (N j : ℕ) :
    ‖meanSeg A N ^ j‖ ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    refine (norm_mul_le _ _).trans ?_
    have := norm_meanSeg_le hH h N
    nlinarith [norm_nonneg (meanSeg A N ^ j), norm_nonneg (meanSeg A N)]

/-! ## Proposition 3.2 -/

/-- `‖E − e^{iA/N}‖ ≤ λ²/N²`. -/
lemma norm_mean_sub_le [Nonempty n] (hH : ∀ k, (A k).IsHermitian) (hA : ∀ k, A k ≠ 0)
    (h : 0 < lam A) {N : ℕ} (hN : 0 < N) :
    ‖meanSeg A N - QDRIFT.expI (∑ k, A k) (1 / (N : ℝ))‖ ≤ lam A ^ 2 / (N : ℝ) ^ 2 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set Y : Matrix n n ℂ := (1 / (N : ℝ)) • ∑ k, A k with hY
  have hYH : Y.IsHermitian := isHermitian_real_smul (isHermitian_sum_univ hH) _
  have hYn : ‖Y‖ ≤ lam A / N := by
    rw [hY, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul]
    gcongr
    exact norm_sum_le _ _
  set S : Matrix n n ℂ := ∑ k, prob A k •
    (NormedSpace.exp (Complex.I • gen A N k) - 1 - Complex.I • gen A N k) with hS
  set T : Matrix n n ℂ := NormedSpace.exp (Complex.I • Y) - 1 - Complex.I • Y with hT
  have hSe : S = meanSeg A N - 1 - Complex.I • Y := by
    rw [hS, hY, ← sum_prob_smul_gen hA h N]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_prob h, one_smul, meanSeg,
      segment_eq, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_comm]
  have hW : QDRIFT.expI (∑ k, A k) (1 / (N : ℝ)) = NormedSpace.exp (Complex.I • Y) :=
    expI_eq_exp_I_smul _ _
  have e : meanSeg A N - QDRIFT.expI (∑ k, A k) (1 / (N : ℝ)) = S - T := by
    rw [hSe, hT, hW]
    abel
  rw [e]
  have hSn : ‖S‖ ≤ (lam A / N) ^ 2 / 2 := by
    calc ‖S‖ ≤ ∑ k, ‖prob A k •
          (NormedSpace.exp (Complex.I • gen A N k) - 1 - Complex.I • gen A N k)‖ := norm_sum_le _ _
      _ ≤ ∑ k, prob A k * ((lam A / N) ^ 2 / 2) := by
          refine sum_le_sum fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (prob_nonneg k)]
          refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg k)
          have := norm_exp_I_smul_sub_one_sub_le (isHermitian_gen hH N k)
          rwa [norm_gen hA h hN k] at this
      _ = (lam A / N) ^ 2 / 2 := by rw [← Finset.sum_mul, sum_prob h, one_mul]
  have hTn : ‖T‖ ≤ (lam A / N) ^ 2 / 2 := by
    refine (norm_exp_I_smul_sub_one_sub_le hYH).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg Y) hYn 2
    linarith
  calc ‖S - T‖ ≤ ‖S‖ + ‖T‖ := norm_sub_le _ _
    _ ≤ (lam A / N) ^ 2 / 2 + (lam A / N) ^ 2 / 2 := add_le_add hSn hTn
    _ = lam A ^ 2 / (N : ℝ) ^ 2 := by ring

/-- **`CHKT20` Proposition 3.2** (bias): `‖E^N − e^{iA}‖ ≤ λ²/N`. -/
theorem norm_mean_pow_sub_le [Nonempty n] (hH : ∀ k, (A k).IsHermitian) (hA : ∀ k, A k ≠ 0)
    (h : 0 < lam A) {N : ℕ} (hN : 0 < N) :
    ‖meanSeg A N ^ N - QDRIFT.expI (∑ k, A k) 1‖ ≤ lam A ^ 2 / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hW : QDRIFT.expI (∑ k, A k) 1 = QDRIFT.expI (∑ k, A k) (1 / (N : ℝ)) ^ N := by
    rw [← QDRIFT.expI_nat_mul, mul_one_div_cancel hN'.ne']
  rw [hW]
  have hWn := norm_expI_le_one (isHermitian_sum_univ hH) (1 / (N : ℝ))
  refine (DISCADIAB.norm_pow_sub_pow_le (norm_meanSeg_le hH h N) hWn N).trans ?_
  rw [one_pow, mul_one]
  calc (N : ℝ) * ‖meanSeg A N - QDRIFT.expI (∑ k, A k) (1 / (N : ℝ))‖
      ≤ N * (lam A ^ 2 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (norm_mean_sub_le hH hA h hN) hN'.le
    _ = lam A ^ 2 / N := by field_simp

end Segments

end

end QAlgLib.LIUQDRIFT
