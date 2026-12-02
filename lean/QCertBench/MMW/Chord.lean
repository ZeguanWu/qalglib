import QCertBench.MMW.Statement

/-!
# MMW: Kale07 Corollary 2 (proof of `ExpBounds`)

The thesis's proof (p. 22): Lemma 1 (an inequality of real functions on the eigenvalues lifts to
the matrices) applied to the chords of the convex function `x ↦ e^{−εx}`:
`e^{−εx} ≤ 1 − ε₁x` on `[0, 1]` and `e^{−εx} ≤ 1 − ε₂x` on `[−1, 0]`.

Here Lemma 1 is the spectral theorem: `A = U diag(λ) U*` with `U` unitary, so
`I − cA − exp(−εA) = U diag(1 − cλ_i − e^{−ελ_i}) U*`, positive semidefinite when every diagonal
entry is non-negative (`psd_of_spectral`). The chord inequalities come from Mathlib's convexity of
`exp` (`exp_chord_unit`, `exp_chord_neg`).
-/

namespace QCertBench.MMW

open Matrix
open scoped ComplexOrder

/-! ## The chords of the exponential -/

/-- `e^{−εx} ≤ 1 − (1 − e^{−ε})x` on `[0, 1]`. -/
lemma exp_chord_unit (ε x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-ε * x) ≤ 1 - (1 - Real.exp (-ε)) * x := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-ε)) (sub_nonneg.2 hx.2) hx.1
    (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  calc Real.exp (-ε * x) = Real.exp (x * -ε) := by ring_nf
    _ ≤ (1 - x) + x * Real.exp (-ε) := h
    _ = 1 - (1 - Real.exp (-ε)) * x := by ring

/-- `e^{−εx} ≤ 1 − (e^{ε} − 1)x` on `[−1, 0]`. -/
lemma exp_chord_neg (ε x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    Real.exp (-ε * x) ≤ 1 - (Real.exp ε - 1) * x := by
  have hy0 : 0 ≤ -x := by linarith [hx.2]
  have hy1 : 1 - -x ≥ 0 := by linarith [hx.1]
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ ε) hy1 hy0 (by ring : (1 - -x) + -x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  calc Real.exp (-ε * x) = Real.exp (-x * ε) := by ring_nf
    _ ≤ (1 - -x) + -x * Real.exp ε := h
    _ = 1 - (Real.exp ε - 1) * x := by ring

/-! ## Lemma 1 through the spectral theorem -/

lemma smul_diagonal' {ι : Type*} [DecidableEq ι] (c : ℂ) (d : ι → ℂ) :
    c • diagonal d = diagonal (fun i => c * d i) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- **Kale07 Lemma 1 for `I − cA − exp(−εA)`**: if `e^{−ελ_i} ≤ 1 − cλ_i` for every eigenvalue,
the matrix is positive semidefinite. -/
lemma psd_of_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (ε c : ℝ) (h : ∀ i, Real.exp (-ε * hA.eigenvalues i) ≤ 1 - c * hA.eigenvalues i) :
    ((1 - (c : ℂ) • A) - NormedSpace.exp ((-(ε : ℂ)) • A)).PosSemidef := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  set lam := hA.eigenvalues
  have hspec : A = U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U := by
    have := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using this
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2
  have hUU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.2
  let u : (Matrix ι ι ℂ)ˣ := ⟨U, star U, hUU, hUU'⟩
  have hconj : ∀ d : ι → ℂ, NormedSpace.exp (U * diagonal d * star U) =
      U * diagonal (fun i => NormedSpace.exp (d i)) * star U := by
    intro d
    have := Matrix.exp_units_conj u (diagonal d)
    simp only [u, Units.inv_mk, Units.val_mk] at this
    rw [this, Matrix.exp_diagonal, Pi.exp_def]
  have h1 : (1 : Matrix ι ι ℂ) = U * diagonal (fun _ => (1 : ℂ)) * star U := by
    rw [diagonal_one, mul_one, hUU]
  have h2 : (c : ℂ) • A = U * diagonal (fun i => ((c * lam i : ℝ) : ℂ)) * star U := by
    rw [hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal']
    congr 3
    funext i
    push_cast
    ring
  have h3 : NormedSpace.exp ((-(ε : ℂ)) • A) =
      U * diagonal (fun i => ((Real.exp (-ε * lam i) : ℝ) : ℂ)) * star U := by
    rw [hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal', hconj]
    congr 3
    funext i
    rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hsum : (1 - (c : ℂ) • A) - NormedSpace.exp ((-(ε : ℂ)) • A) =
      U * diagonal (fun i => ((1 - c * lam i - Real.exp (-ε * lam i) : ℝ) : ℂ)) * star U := by
    rw [h2, h3]
    conv_lhs => rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub,
      diagonal_sub]
    congr 3
    funext i
    push_cast
    ring
  rw [hsum]
  have hd : (diagonal (fun i => ((1 - c * lam i - Real.exp (-ε * lam i) : ℝ) : ℂ))).PosSemidef := by
    refine posSemidef_diagonal_iff.2 fun i => ?_
    exact Complex.zero_le_real.2 (by linarith [h i])
  simpa [Matrix.star_eq_conjTranspose] using hd.mul_mul_conjTranspose_same U

/-- **Kale07 Corollary 2.** -/
theorem expBounds : ExpBounds.{u} := by
  intro ι _ _ A hA ε _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact psd_of_spectral hA ε _ fun i => exp_chord_unit ε _ (h i)
  · exact psd_of_spectral hA ε _ fun i => exp_chord_neg ε _ (h i)

end QCertBench.MMW
