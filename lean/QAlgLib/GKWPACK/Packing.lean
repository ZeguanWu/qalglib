import QAlgLib.GKWPACK.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# GKWPACK: well-separated skew-Hermitian matrices

The last paragraph of the proof of Fact 4.16 (GKW24 p. 28): "we just need to obtain skew Hermitian
matrices `A_1, …, A_M` of norm `‖A_j‖_HS ≤ 1/2` and pairwise distance `‖A_j − A_k‖_HS ≥ 3√2ε`. The
desired bound on `M` follows from standard sphere packing in `ℓ₂` norm, by viewing the upper
triangular part of a `2^n × 2^n` skew Hermitian matrix as a vector of length `2^n(2^n + 1)/2`."

* `exists_separated`: the packing bound, by Barthel–Lu's argument (arXiv:1802.04378, Eq. (B1) and
  the proof of Eq. (D1), which the paper cites for "well-separated skew Hermitian matrices"): while
  fewer than `(R/δ)^D` points are chosen, the open balls of radius `δ` around them have less volume
  than the closed ball of radius `R`, so another point of that ball is at distance at least `δ` from
  all of them.
* `skewOf`: a real-linear map from `ℝ^{d×d}` onto the skew-Hermitian `d × d` matrices that
  multiplies the Frobenius norm by `2`. It replaces the paper's "upper triangular part" as the
  coordinates (the same `d²` real parameters).
* `norm_act_le_frob`: the operator norm is at most the Frobenius norm, so the Frobenius ball of
  radius `1/2` lies in the operator-norm ball of radius `1/2` that the corrected (80) needs
  (`ITEM.md`, R2 and R3).
-/

namespace QAlgLib.GKWPACK

open Matrix QAlgLib.CIRCUIT MeasureTheory Metric Module

noncomputable section

/-- **Packing by volume** (Barthel–Lu, arXiv:1802.04378, Eq. (B1) and the proof of Eq. (D1)): in a
real normed space of dimension `D`, the closed ball of radius `R` contains `M` points at pairwise
distance at least `δ` whenever `M ≤ (R/δ)^D`. -/
theorem exists_separated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) (M : ℕ) (hM : (M : ℝ) ≤ (R / δ) ^ finrank ℝ E) :
    ∃ v : Fin M → E, (∀ j, v j ∈ closedBall (0 : E) R) ∧ ∀ j k, j ≠ k → δ ≤ dist (v j) (v k) := by
  have hc0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hctop : μ (ball (0 : E) 1) ≠ ⊤ := (measure_ball_lt_top (μ := μ)).ne
  -- one more point, while fewer than `(R/δ)^D` are chosen
  have step : ∀ m : ℕ, (m : ℝ) < (R / δ) ^ finrank ℝ E → ∀ v : Fin m → E,
      ∃ y ∈ closedBall (0 : E) R, ∀ j, δ ≤ dist y (v j) := by
    intro m hm v
    by_contra hcon
    simp only [not_exists, not_and, not_forall, not_le] at hcon
    have hsub : closedBall (0 : E) R ⊆ ⋃ j, ball (v j) δ := by
      intro y hy
      obtain ⟨j, hj⟩ := hcon y hy
      exact Set.mem_iUnion.2 ⟨j, mem_ball.2 hj⟩
    have hvol : μ (closedBall (0 : E) R) ≤ ∑ j, μ (ball (v j) δ) :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le μ _)
    have hball : ∀ j, μ (ball (v j) δ) = ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) :=
      fun j => Measure.addHaar_ball_of_pos μ (v j) hδ
    rw [Measure.addHaar_closedBall μ 0 hR] at hvol
    simp only [hball, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvol
    rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hc0 hctop, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
    rw [div_pow, lt_div_iff₀ (by positivity)] at hm
    linarith
  -- induction on the number of points
  have key : ∀ m : ℕ, m ≤ M → ∃ v : Fin m → E, (∀ j, v j ∈ closedBall (0 : E) R) ∧
      ∀ j k, j ≠ k → δ ≤ dist (v j) (v k) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨v, hv, hsep⟩ := ih (Nat.le_of_succ_le hm)
      have hlt : (m : ℝ) < (R / δ) ^ finrank ℝ E :=
        lt_of_lt_of_le (by exact_mod_cast Nat.lt_of_succ_le hm) hM
      obtain ⟨y, hy, hyv⟩ := step m hlt v
      refine ⟨Fin.cons y v, fun j => ?_, fun j k hjk => ?_⟩
      · induction j using Fin.cases with
        | zero => simpa using hy
        | succ i => simpa using hv i
      · induction j using Fin.cases with
        | zero =>
          induction k using Fin.cases with
          | zero => exact absurd rfl hjk
          | succ k => simpa using hyv k
        | succ j =>
          induction k using Fin.cases with
          | zero => simpa [dist_comm] using hyv j
          | succ k =>
            simp only [Fin.cons_succ]
            exact hsep j k (fun h => hjk (by rw [h]))
  exact key M le_rfl

variable {n : ℕ}

/-- Real coordinates for skew-Hermitian matrices:
`(skewOf w)_{ij} = (w_{ij} − w_{ji}) + i(w_{ij} + w_{ji})` for `w ∈ ℝ^{d×d}`. -/
def skewOf (w : EuclideanSpace ℝ (Qubits n × Qubits n)) : Op n :=
  Matrix.of fun i j =>
    ((w (i, j) - w (j, i) : ℝ) : ℂ) + ((w (i, j) + w (j, i) : ℝ) : ℂ) * Complex.I

lemma skewOf_apply (w : EuclideanSpace ℝ (Qubits n × Qubits n)) (i j : Qubits n) :
    skewOf w i j = ((w (i, j) - w (j, i) : ℝ) : ℂ) + ((w (i, j) + w (j, i) : ℝ) : ℂ) * Complex.I :=
  rfl

/-- `skewOf w` is skew-Hermitian. -/
lemma skewOf_skew (w : EuclideanSpace ℝ (Qubits n × Qubits n)) :
    skewOf w + (skewOf w)ᴴ = 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.conjTranspose_apply, skewOf_apply, Matrix.zero_apply,
    star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma skewOf_sub (v w : EuclideanSpace ℝ (Qubits n × Qubits n)) :
    skewOf v - skewOf w = skewOf (v - w) := by
  ext i j
  simp only [Matrix.sub_apply, skewOf_apply, PiLp.sub_apply]
  push_cast
  ring

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- `skewOf` multiplies the Frobenius norm by `2`. -/
lemma frob_skewOf (w : EuclideanSpace ℝ (Qubits n × Qubits n)) : ‖skewOf w‖ = 2 * ‖w‖ := by
  have h : ‖skewOf w‖ ^ 2 = (2 * ‖w‖) ^ 2 := by
    rw [frob_sq, mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [skewOf_apply, Complex.sq_norm, Complex.normSq_add_mul_I, Real.norm_eq_abs, sq_abs]
    have e : ∀ i j : Qubits n, (w (i, j) - w (j, i)) ^ 2 + (w (i, j) + w (j, i)) ^ 2 =
        2 * w (i, j) ^ 2 + 2 * w (j, i) ^ 2 := fun i j => by ring
    have hc : ∑ i : Qubits n, ∑ j : Qubits n, w (j, i) ^ 2 =
        ∑ i : Qubits n, ∑ j : Qubits n, w (i, j) ^ 2 := Finset.sum_comm
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hc]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (skewOf w)), h, Real.sqrt_sq (by positivity)]

/-- The operator norm is at most the Frobenius norm (Cauchy–Schwarz row by row). -/
lemma norm_act_le_frob (A : Op n) : ‖act A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have h : ‖act A v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frob_sq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [act_apply]
    calc ‖∑ j, A i j * v j‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp only [norm_mul]
      _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

lemma norm_act_skewOf_le (w : EuclideanSpace ℝ (Qubits n × Qubits n)) :
    ‖act (skewOf w)‖ ≤ 2 * ‖w‖ :=
  (norm_act_le_frob _).trans (frob_skewOf w).le

/-- The normalized Hilbert–Schmidt norm of `skewOf w` is `2‖w‖/√(2^n)`. -/
lemma hsNorm_skewOf (w : EuclideanSpace ℝ (Qubits n × Qubits n)) :
    hsNorm (skewOf w) = 2 * ‖w‖ / √((2 : ℝ) ^ n) := by
  rw [hsNorm_eq_frob, frob_skewOf, card_qubits_real]

end Frobenius

end

end QAlgLib.GKWPACK
