import QCertBench.CTQWSEARCH.Statement
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# CTQWSEARCH: sanity checks

Non-vacuity and definition checks for `Statement.lean`; nothing here is used by the proof.
* `N = 2` on the complete graph: the hypothesis `2 ≤ N` of `CriticalSpectrum` holds, and the
  Laplacian and the critical Hamiltonian are the expected `2 × 2` matrices
  (`H = [[−1/2, −1/2], [−1/2, 1/2]]`, eigenvalues `±1/√2`).
* `γ = 0`: the Hamiltonian is the oracle alone, and the success amplitude is `e^{it}/√N` for every
  graph and time, so the success probability stays `1/N`: the coupling `γ` matters.
* `|s⟩` is a unit vector.
-/

namespace QCertBench.CTQWSEARCH.Sanity

open Matrix QCertBench.CTQWSEARCH

/-- `N = 2` satisfies the hypothesis of `CriticalSpectrum`. -/
theorem two_le_card_fin_two : 2 ≤ Fintype.card (Fin 2) := by
  simp

/-- The Laplacian `A − D` of the complete graph on two vertices. -/
theorem laplacian_top_fin_two :
    laplacian (⊤ : SimpleGraph (Fin 2)) = !![-1, 1; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacian, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_top]

/-- The critical Hamiltonian on two vertices with `w = 0`. -/
theorem searchH_top_fin_two :
    searchH (⊤ : SimpleGraph (Fin 2)) (gammaC (Fin 2)) 0 = !![-1/2, -1/2; -1/2, 1/2] := by
  rw [searchH, laplacian_top_fin_two, oracleH, gammaC]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.single]

/-- `|s⟩` is a unit vector. -/
theorem uniform_normalized {V : Type*} [Fintype V] [Nonempty V] :
    star (uniform V) ⬝ᵥ uniform V = 1 := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  simp only [dotProduct, uniform, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  norm_cast
  rw [← mul_inv, Real.mul_self_sqrt hN.le, mul_inv_cancel₀ hN.ne']

/-- At `γ = 0` the Hamiltonian (7) is the oracle Hamiltonian alone. -/
theorem searchH_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) : searchH G 0 w = oracleH w := by
  simp [searchH]

/-- At `γ = 0`, the success amplitude is `e^{it}/√N` for every graph and time. -/
theorem amplitude_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) (t : ℝ) :
    amplitude G 0 w t = Complex.exp (Complex.I * t) * (((Real.sqrt (Fintype.card V))⁻¹ : ℝ) : ℂ) := by
  have hdiag : (-(Complex.I * (t : ℂ))) • oracleH w =
      diagonal (fun j => if j = w then Complex.I * (t : ℂ) else 0) := by
    ext i j
    rw [Matrix.smul_apply, oracleH, Matrix.neg_apply, Matrix.single_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = w
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    · have h : ¬(w = i ∧ w = j) := fun h => hij (h.1.symm.trans h.2)
      simp [hij, h]
  rw [amplitude, evol, searchH_zero, hdiag, Matrix.exp_diagonal, mulVec_diagonal]
  simp [uniform, Complex.exp_eq_exp_ℂ]

/-- At `γ = 0`, the success probability stays `1/N` at every time. -/
theorem normSq_amplitude_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) (t : ℝ) :
    Complex.normSq (amplitude G 0 w t) = 1 / Fintype.card V := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨w⟩
  rw [amplitude_zero, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul, ← mul_inv,
    Real.mul_self_sqrt hN.le, one_div]

end QCertBench.CTQWSEARCH.Sanity
