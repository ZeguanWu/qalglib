import QCertBench.PDESPECTRAL.Statement

/-!
# PDESPECTRAL: sanity checks

The hypotheses of `Lemma7` and `Lemma8` hold for every `n` in their ranges. The singular-value
predicates are not trivial: the zero matrix has no positive lower bound, the identity has upper bound
`1` and no smaller one. Small cases of the definitions match the source's pictures:
* `P_n` (4.24) is the cyclic shift;
* `D_2` (4.48) has the entries `1` and `4` of `T₁′ = T₀` and `T₂′ = 4T₁`;
* `D̄^{(2)}_1` and `D̄^{(2)}_2` (4.60);
* `F^s_0 = 1`.
-/

namespace QCertBench.PDESPECTRAL

open Matrix Complex

/-- The hypotheses of `Lemma7` hold for every `n ≥ 4`, and those of `Lemma8` for every `n ≥ 2`. -/
theorem hyps (n : ℕ) : 4 ≤ n + 4 ∧ 2 ≤ n + 2 ∧ 1 ≤ n + 1 := by omega

/-- The zero matrix has no positive lower singular-value bound. -/
theorem not_sigmaMinGe_zero : ¬ SigmaMinGe (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  intro h
  have := h (EuclideanSpace.single 0 1)
  simp at this
  linarith

/-- The identity has the upper bound `1`. -/
theorem sigmaMaxLe_one : SigmaMaxLe (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
  intro x
  simp

/-- The identity has no upper bound below `1`. -/
theorem not_sigmaMaxLe_one_half : ¬ SigmaMaxLe (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 / 2) := by
  intro h
  have := h (EuclideanSpace.single 0 1)
  simp at this
  norm_num at this

/-- `P_n` (4.24) maps `|k⟩` to `|k + 1 mod (n+1)⟩`. -/
theorem cyc_mulVec_single (n : ℕ) (k : Fin (n + 1)) :
    cyc n *ᵥ Pi.single k 1 = Pi.single (k + 1) 1 := by
  ext l
  simp only [cyc, mulVec, dotProduct, of_apply]
  rw [Finset.sum_eq_single k]
  · by_cases h : l = k + 1
    · subst h; simp
    · simp [h]
  · intro b _ hb; simp [hb]
  · simp

/-- `D_2` (4.48): `[[0, 1, 0], [0, 0, 4], [0, 0, 0]]`, the coefficients of `T₁′ = T₀` and
`T₂′ = 4T₁`. -/
theorem chebD_two : chebD 2 = !![0, 1, 0; 0, 0, 4; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [chebD, sigmaC]

/-- `D̄^{(2)}_1 = [[1, −1], [1, 1]]` (4.60): only the two boundary rows. -/
theorem dbarCheb_one : dbarCheb 1 = !![1, -1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dbarCheb, chebD, chebG, sigmaC, sq, Matrix.mul_apply, Fin.sum_univ_succ]

/-- `D̄^{(2)}_2 = [[0, 0, 4], [1, −1, 1], [1, 1, 1]]` (4.60). -/
theorem dbarCheb_two : dbarCheb 2 = !![0, 0, 4; 1, -1, 1; 1, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dbarCheb, chebD, chebG, sigmaC, sq, Matrix.mul_apply, Fin.sum_univ_succ]

/-- `F^s_0 = 1`. -/
theorem qsft_zero : qsft 0 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [qsft]

end QCertBench.PDESPECTRAL
