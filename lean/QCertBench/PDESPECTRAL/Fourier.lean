import QCertBench.PDESPECTRAL.Statement

/-!
# PDESPECTRAL: the Fourier differentiation matrix (periodic conditions)

* `eq447`: `(d/dx) e^{i(k−m)πx} = i(k − m)π e^{i(k−m)πx}` with `m = ⌊n/2⌋` ((4.43), (4.47)), summed
  over a series `u = ∑_k c_k φ_k` ((4.41), (4.45)).
* `eq459`: `D_n² = diag(−((k − m)π)²)` (its row `m` is zero) and `G_n` is the row of ones at `m`
  (4.59).
-/

namespace QCertBench.PDESPECTRAL

open Matrix Complex Finset

noncomputable section

/-- The derivative of one basis function: `φ_k′(x) = i(k − ⌊n/2⌋)π φ_k(x)`. -/
lemma hasDerivAt_fourierBasis (n : ℕ) (k : Fin (n + 1)) (x : ℝ) :
    HasDerivAt (fourierBasis n k)
      (Complex.I * (((k : ℕ) : ℂ) - ((n / 2 : ℕ) : ℂ)) * Real.pi * fourierBasis n k x) x := by
  have h : HasDerivAt (fun y : ℝ => ((y : ℝ) : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have := (h.const_mul (Complex.I * (((k : ℕ) : ℂ) - ((n / 2 : ℕ) : ℂ)) * Real.pi)).cexp
  unfold fourierBasis
  convert this using 1
  ring

theorem eq447 : Eq447 := by
  intro n c x
  have hsum : HasDerivAt (fun y : ℝ => ∑ k, c k * fourierBasis n k y)
      (∑ k, c k * (Complex.I * (((k : ℕ) : ℂ) - ((n / 2 : ℕ) : ℂ)) * Real.pi *
        fourierBasis n k x)) x := by
    have := HasDerivAt.sum (u := Finset.univ) (x := x)
      (A := fun k y => c k * fourierBasis n k y)
      (fun k _ => (hasDerivAt_fourierBasis n k x).const_mul (c k))
    convert this using 1
    funext y
    simp
  convert hsum using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourierD, mulVec_diagonal]
  ring

theorem eq459 : Eq459 := by
  intro n k r
  rw [dbarPer, fourierD, diagonal_pow, Matrix.add_apply, diagonal_apply]
  simp only [fourierG, of_apply, Pi.pow_apply]
  by_cases hk : (k : ℕ) = n / 2
  · have h0 : ((k : ℕ) : ℂ) - ((n / 2 : ℕ) : ℂ) = 0 := by rw [hk, sub_self]
    rw [ite_eq_left hk, ite_eq_left hk]
    split_ifs with hkr
    · rw [h0]; ring
    · ring
  · rw [ite_eq_right hk, ite_eq_right hk, add_zero]
    split_ifs with hkr
    · push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · rfl

end

end QCertBench.PDESPECTRAL
