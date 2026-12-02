import QCertBench.WALKCHEB.Lemma15

/-!
# WALKCHEB: `‖H‖ ≤ 1`

CKS p. 17: "since `‖A‖_max ≤ 1` and `A` is `d`-sparse, we have that `‖H‖ ≤ 1`". The local
derivation (R10): every row and, `A` being Hermitian, every column has `∑ |A_{ik}| ≤ d`
(`row_sum_le`), so by Cauchy–Schwarz on each row
`|(Ax)_i|² ≤ (∑_k |A_{ik}|)(∑_k |A_{ik}||x_k|²)` and `‖Ax‖² ≤ d² ‖x‖²` (`norm_mv_le`, the Schur
test). Then `‖A/d‖ ≤ 1` in the spectral norm.
-/

namespace QCertBench.WALKCHEB

open Matrix
open QCertBench.QUBITIZATION (mv mv_apply)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A row of a `d`-sparse matrix with `‖A‖_max ≤ 1` has `∑_k |A_{ik}| ≤ d`. -/
lemma row_sum_le {d : ℕ} {A : Matrix ι ι ℂ} (hmax : ∀ j k, ‖A j k‖ ≤ 1)
    (hs : Sparse.IsRowSparse d A) (i : ι) : ∑ k, ‖A i k‖ ≤ d := by
  rw [← Finset.sum_filter_of_ne (p := fun k => A i k ≠ 0) fun k _ h => norm_ne_zero_iff.1 h]
  calc ∑ k ∈ Finset.univ.filter (fun k => A i k ≠ 0), ‖A i k‖
      ≤ ∑ k ∈ Finset.univ.filter (fun k => A i k ≠ 0), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => hmax i k
    _ = ((Finset.univ.filter (fun k => A i k ≠ 0)).card : ℝ) := by simp
    _ ≤ d := by exact_mod_cast hs i

/-- **The Schur test**: `‖Ax‖ ≤ d‖x‖` for a `d`-sparse Hermitian `A` with `‖A‖_max ≤ 1`. -/
lemma norm_mv_le {d : ℕ} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hmax : ∀ j k, ‖A j k‖ ≤ 1)
    (hs : Sparse.IsRowSparse d A) (x : EuclideanSpace ℂ ι) : ‖mv A x‖ ≤ d * ‖x‖ := by
  have hrow := row_sum_le hmax hs
  have hcol : ∀ k, ∑ i, ‖A i k‖ ≤ d := fun k => by
    have e : ∀ i, ‖A i k‖ = ‖A k i‖ := fun i => by rw [← hA.apply i k, norm_star]
    simp only [e]
    exact hrow k
  have hent : ∀ i, ‖mv A x i‖ ^ 2 ≤ d * ∑ k, ‖A i k‖ * ‖x k‖ ^ 2 := by
    intro i
    have h1 : ‖mv A x i‖ ≤ ∑ k, ‖A i k‖ * ‖x k‖ := by
      rw [mv_apply]
      exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
    have h2 : (∑ k, ‖A i k‖ * ‖x k‖) ^ 2 ≤ (∑ k, ‖A i k‖) * ∑ k, ‖A i k‖ * ‖x k‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt ‖A i k‖)
        (fun k => Real.sqrt ‖A i k‖ * ‖x k‖)
      have e1 : ∀ k, Real.sqrt ‖A i k‖ * (Real.sqrt ‖A i k‖ * ‖x k‖) = ‖A i k‖ * ‖x k‖ :=
        fun k => by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have e2 : ∀ k, Real.sqrt ‖A i k‖ ^ 2 = ‖A i k‖ := fun k => Real.sq_sqrt (norm_nonneg _)
      have e3 : ∀ k, (Real.sqrt ‖A i k‖ * ‖x k‖) ^ 2 = ‖A i k‖ * ‖x k‖ ^ 2 := fun k => by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      simpa only [e1, e2, e3] using this
    calc ‖mv A x i‖ ^ 2 ≤ (∑ k, ‖A i k‖ * ‖x k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ k, ‖A i k‖) * ∑ k, ‖A i k‖ * ‖x k‖ ^ 2 := h2
      _ ≤ d * ∑ k, ‖A i k‖ * ‖x k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun k _ => by positivity)
  have htot : ‖mv A x‖ ^ 2 ≤ (d * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    calc ∑ i, ‖mv A x i‖ ^ 2 ≤ ∑ i, (d : ℝ) * ∑ k, ‖A i k‖ * ‖x k‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hent i
      _ = d * ∑ k, (∑ i, ‖A i k‖) * ‖x k‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ d * ∑ k, (d : ℝ) * ‖x k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hcol k) (by positivity))
            (by positivity)
      _ = (d : ℝ) ^ 2 * ∑ k, ‖x k‖ ^ 2 := by rw [← Finset.mul_sum]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 htot

/-- **CKS p. 17: `‖H‖ ≤ 1`.** -/
theorem normBound_proof : NormBound := by
  intro ι _ _ d A hd hA hmax hs
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖mv (hamH d A) x‖ ≤ 1 * ‖x‖
  rw [hamH, mv_smul_mat, norm_smul, norm_inv, Complex.norm_natCast, one_mul,
    inv_mul_le_iff₀ hd']
  exact norm_mv_le hA hmax hs x

end

end QCertBench.WALKCHEB
