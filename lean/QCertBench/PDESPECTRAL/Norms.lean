import QCertBench.PDESPECTRAL.Statement

/-!
# PDESPECTRAL: singular-value bounds through sums of squares

`SigmaMaxLe M s` and `SigmaMinGe M s` reduce to inequalities between `∑_i ‖(Mv)_i‖²` and
`s² ∑_i ‖v_i‖²` for plain vectors `v`. The bound by the maximum column sum, used in Lemma 7's proof
(B.4): `‖Mv‖₂ ≤ ‖Mv‖₁ ≤ (max column sum) ‖v‖₁ ≤ (max column sum) √N ‖v‖₂`.
-/

namespace QCertBench.PDESPECTRAL

open Matrix Finset

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma euclid_norm_sq (x : EuclideanSpace ℂ ι) : ‖x‖ ^ 2 = ∑ i, ‖x.ofLp i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

lemma toEuclideanLin_norm_sq (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin M x‖ ^ 2 = ∑ i, ‖(M *ᵥ x.ofLp) i‖ ^ 2 := by
  rw [euclid_norm_sq, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

lemma sigmaMaxLe_of_sq {M : Matrix ι ι ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ v : ι → ℂ, ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ s ^ 2 * ∑ i, ‖v i‖ ^ 2) : SigmaMaxLe M s := by
  intro x
  have h1 := h x.ofLp
  rw [← toEuclideanLin_norm_sq, ← euclid_norm_sq, ← mul_pow] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hs (norm_nonneg _)) two_ne_zero).1 h1

lemma sigmaMinGe_of_sq {M : Matrix ι ι ℂ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ v : ι → ℂ, s ^ 2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, ‖(M *ᵥ v) i‖ ^ 2) : SigmaMinGe M s := by
  intro x
  have h1 := h x.ofLp
  rw [← toEuclideanLin_norm_sq, ← euclid_norm_sq, ← mul_pow] at h1
  exact (pow_le_pow_iff_left₀ (mul_nonneg hs (norm_nonneg _)) (norm_nonneg _) two_ne_zero).1 h1

lemma sigmaMaxLe_mono {M : Matrix ι ι ℂ} {s t : ℝ} (h : SigmaMaxLe M s) (hst : s ≤ t) :
    SigmaMaxLe M t :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hst (norm_nonneg _))

omit [Fintype ι] [DecidableEq ι] in
/-- `∑ a_i² ≤ (∑ a_i)²` for nonnegative `a`. -/
lemma sum_sq_le_sq_sum {s : Finset ι} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => ha j) hi) (ha i)

/-- **The column-sum bound** (Lemma 7's proof, (B.4)): if every column of `M` has absolute sum at
most `C`, then `σ_max(M) ≤ √N · C`. -/
lemma sigmaMaxLe_of_colSum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k, ∑ i, ‖M i k‖ ≤ C) : SigmaMaxLe M (Real.sqrt N * C) := by
  refine sigmaMaxLe_of_sq (mul_nonneg (Real.sqrt_nonneg _) hC0) fun v => ?_
  have h1 : ∑ i, ‖(M *ᵥ v) i‖ ≤ C * ∑ k, ‖v k‖ := by
    calc ∑ i, ‖(M *ᵥ v) i‖ ≤ ∑ i, ∑ k, ‖M i k‖ * ‖v k‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [mulVec, dotProduct]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp
      _ = ∑ k, (∑ i, ‖M i k‖) * ‖v k‖ := by
          rw [Finset.sum_comm]
          simp [Finset.sum_mul]
      _ ≤ ∑ k, C * ‖v k‖ :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
      _ = C * ∑ k, ‖v k‖ := by rw [Finset.mul_sum]
  have h2 : (∑ k, ‖v k‖) ^ 2 ≤ N * ∑ k, ‖v k‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun k => ‖v k‖)
    simpa using this
  calc ∑ i, ‖(M *ᵥ v) i‖ ^ 2 ≤ (∑ i, ‖(M *ᵥ v) i‖) ^ 2 := sum_sq_le_sq_sum fun _ => norm_nonneg _
    _ ≤ (C * ∑ k, ‖v k‖) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) h1 2
    _ = C ^ 2 * (∑ k, ‖v k‖) ^ 2 := by ring
    _ ≤ C ^ 2 * (N * ∑ k, ‖v k‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (Real.sqrt N * C) ^ 2 * ∑ k, ‖v k‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
        ring

end

end QCertBench.PDESPECTRAL
