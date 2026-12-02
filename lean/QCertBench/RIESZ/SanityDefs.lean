import QCertBench.RIESZ.Statement
import QCertBench.CAUCHY.SanityDefs

/-!
# RIESZ: checks of the definitions, written before the freeze

These show that the hypotheses of `Statement.lean` can hold together, with no result of the proof:
* `windingNumber_circle_outside`: a circle does not wind around a point outside its closed disc;
* `encircles_circle`: the hypotheses of `CircleEncircles` give `Encircles`;
* `encircles_part`: a loop that circles part of the spectrum of `diag(0, 1)` and not all of it;
* `encircles_empty`: a loop that circles no spectrum, for every Hermitian `H`;
* `encircles_all`: a loop that circles the whole spectrum, for every Hermitian `H`;
* `spectralSubspace_empty`: the spectral subspace of the empty part is `⊥`;
* `offDiagonal_hypotheses`: a nonconstant family of orthogonal projections that is differentiable,
  with a nonzero derivative, in `2 × 2` matrices for the `L²` operator norm.

`QCertBench.RIESZ.Sanity` has the checks that need the proof.
-/

namespace QCertBench.RIESZ

open QCertBench.CAUCHY Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- A circle does not wind around a point outside its closed disc. -/
theorem windingNumber_circle_outside {c w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hw : w ∉ Metric.closedBall c R) :
    windingNumber (circleMap c R) 0 (2 * Real.pi) w = 0 := by
  rw [windingNumber, pathIntegral_circle]
  have hne : ∀ z ∈ Metric.closedBall c R, z - w ≠ 0 := fun z hz h =>
    hw (by rwa [← sub_eq_zero.1 h])
  have hd : DifferentiableOn ℂ (fun z => (z - w)⁻¹) (Metric.closedBall c R) := fun z hz =>
    ((differentiableAt_id.sub_const w).inv (hne z hz)).differentiableWithinAt
  rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR countable_empty
    hd.continuousOn (fun z hz => (hd z (Metric.ball_subset_closedBall hz.1)).differentiableAt
      (Metric.closedBall_mem_nhds_of_mem hz.1)), mul_zero]

/-- The hypotheses of `CircleEncircles` give `Encircles`. This is also the proof of that claim, and
it uses nothing about `H` but its eigenvalues. -/
theorem encircles_circle (hH : H.IsHermitian) {S : Set ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hin : ∀ j, hH.eigenvalues j ∈ S → (hH.eigenvalues j : ℂ) ∈ Metric.ball c R)
    (hout : ∀ j, hH.eigenvalues j ∉ S → (hH.eigenvalues j : ℂ) ∉ Metric.closedBall c R) :
    Encircles hH (circleMap c R) 0 (2 * Real.pi) S where
  contour := isPiecewiseC1_circle c R
  closed := by simpa using (periodic_circleMap c R 0).symm
  avoids t _ j h := by
    have hon : circleMap c R t ∈ Metric.sphere c R := circleMap_mem_sphere c hR.le t
    by_cases hS : hH.eigenvalues j ∈ S
    · have := hin j hS
      rw [← h, Metric.mem_ball] at this
      rw [Metric.mem_sphere] at hon
      exact lt_irrefl _ (hon ▸ this)
    · exact hout j hS (h ▸ Metric.sphere_subset_closedBall hon)
  inside j hj := windingNumber_circle (hin j hj)
  outside j hj := windingNumber_circle_outside hR.le (hout j hj)

/-- `diag(0, 1)`. -/
def diag01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]

theorem diag01_hermitian : diag01.IsHermitian := by
  unfold diag01
  rw [Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

/-- The eigenvalues of `diag(0, 1)` are `0` and `1`. -/
theorem diag01_eigenvalues (j : Fin 2) :
    diag01_hermitian.eigenvalues j = 0 ∨ diag01_hermitian.eigenvalues j = 1 := by
  by_contra hne
  rw [not_or] at hne
  have hv := diag01_hermitian.mulVec_eigenvectorBasis j
  have hu := diag01_hermitian.eigenvectorBasis.orthonormal.ne_zero j
  generalize diag01_hermitian.eigenvectorBasis j = u at hv hu
  generalize diag01_hermitian.eigenvalues j = μ at hv hne
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hne.1
  have hμ1 : (μ : ℂ) ≠ 1 := by exact_mod_cast hne.2
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp only [diag01, Matrix.mulVec_diagonal, Pi.smul_apply, Complex.real_smul] at h0 h1
  simp only [Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul] at h0 h1
  apply hu
  ext i
  fin_cases i
  · simpa [hμ0] using h0.symm
  · have : ((μ : ℂ) - 1) * u 1 = 0 := by
      linear_combination -h1
    simpa [sub_eq_zero, hμ1] using this

/-- A loop that circles part of the spectrum of `diag(0, 1)` and not all of it: the circle of radius
`1/2` around `0` circles the eigenvalue `0` and leaves out the eigenvalue `1`. -/
theorem encircles_part :
    Encircles diag01_hermitian (circleMap 0 (1 / 2)) 0 (2 * Real.pi) {0} := by
  refine encircles_circle diag01_hermitian (by norm_num) (fun j hj => ?_) (fun j hj => ?_)
  · rw [mem_singleton_iff] at hj
    simp [hj]
  · rcases diag01_eigenvalues j with h | h
    · exact absurd h hj
    · rw [h]
      norm_num [Metric.mem_closedBall]

/-- A loop that circles no spectrum, for every Hermitian `H`: a circle beyond every eigenvalue. -/
theorem encircles_empty (hH : H.IsHermitian) :
    ∃ c R, 0 < R ∧ Encircles hH (circleMap c R) 0 (2 * Real.pi) ∅ := by
  set r : ℝ := ∑ j, |hH.eigenvalues j| with hr
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨((r + 2 : ℝ) : ℂ), 1, one_pos, encircles_circle hH one_pos (fun j hj => hj.elim) ?_⟩
  intro j _ hmem
  have hle : |hH.eigenvalues j| ≤ r :=
    Finset.single_le_sum (f := fun j => |hH.eigenvalues j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hmem
  have h1 := (abs_le.1 hle).2
  have h2 := (abs_le.1 hmem).1
  linarith

/-- A loop that circles the whole spectrum, for every Hermitian `H`. -/
theorem encircles_all (hH : H.IsHermitian) :
    ∃ R, 0 < R ∧ Encircles hH (circleMap 0 R) 0 (2 * Real.pi) univ := by
  obtain ⟨R, hR, hball, -⟩ := resolvent_hypotheses_hold hH
  exact ⟨R, hR, encircles_circle hH hR (fun j _ => hball j) (fun j hj => (hj (mem_univ _)).elim)⟩

/-- The spectral subspace of the empty part is `⊥`. -/
theorem spectralSubspace_empty : spectralSubspace H ∅ = ⊥ := by
  simp [spectralSubspace]

open scoped Matrix.Norms.L2Operator in
/-- A nonconstant family of orthogonal projections on `ℂ²`, the projection onto `(cos t, sin t)`,
written as `(1 + cos 2t Z + sin 2t X) / 2`. It is differentiable with a nonzero derivative. -/
theorem offDiagonal_hypotheses :
    ∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (P' : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ t, P t * P t = P t) ∧ (∀ t, (P t).IsHermitian) ∧ HasDerivAt P P' 0 ∧ P' ≠ 0 := by
  let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let c : ℝ → ℝ := fun t => Real.cos (2 * t)
  let d : ℝ → ℝ := fun t => Real.sin (2 * t)
  have hcd : ∀ t, c t * c t + d t * d t = 1 := fun t => by
    have := Real.cos_sq_add_sin_sq (2 * t)
    simp only [c, d]
    nlinarith
  refine ⟨fun t => (1 / 2 : ℝ) • ((1 : Matrix _ _ ℂ) + c t • Z + d t • X), (1 / 2 : ℝ) • ((2 : ℝ) • X),
    ?_, ?_, ?_, ?_⟩
  · intro t
    have h := hcd t
    have h' : ((c t : ℂ) * c t + d t * d t) = 1 := by exact_mod_cast h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, X, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      linear_combination (1 / 4 : ℂ) * h'
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z, X, Matrix.conjTranspose_apply]
  · have hc : HasDerivAt c 0 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).cos
      simpa [c] using this
    have hd : HasDerivAt d 2 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).sin
      simpa [d] using this
    have h1 := ((hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin 2) (Fin 2) ℂ)).fun_add
      (hc.smul_const Z)).fun_add (hd.smul_const X)
    exact (h1.const_smul (1 / 2 : ℝ)).congr_deriv (by simp)
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [X] at this

end QCertBench.RIESZ
