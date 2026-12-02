import QCertBench.ODETAYLORLS.Statement

/-!
# ODETAYLORLS: sanity checks

Not part of the proof. They check the definitions and show that the hypotheses of each claim can
hold together:

* **Eq. (8)** (`cBlock_example`): the blocks of `C_{2,3,2}(M)` at a few positions are those of the
  displayed matrix: `−M` and `−M/2` below the diagonal in the first step, `−I` in the row `4` that
  sums the first step, `−I` in the idle rows, `I` on the diagonal, `0` elsewhere.
* **Eq. (26)** (`phiInt_eq_of_isUnit`): for an invertible `A`, the series `phiInt A t` is
  `(exp(At) − I)A⁻¹`, so `odeSol` is the printed `x(t)` whenever the printed formula is defined.
* **The hypotheses hold together** (`example_hyps`): for `N = 1`, `A = 0`, `V = 1`, `λ = 0`, `h = 1`,
  `x_in = e₀`, `b = 0`, `m = p = 1`, `k = 5`, every hypothesis of `Lemma3`, `Lemma4`, `Theorem5`,
  `Theorem6` and `Theorem7` holds (`x(h) = x_in`, so `‖x(h)‖ = 1` and `70 ≤ 6!`).
  For Lemmas 2 and 10–12, `z = −1` and the same parameters (`lemma_hyps`).
* **Lemma 12 as printed** (`lemma12_printed_false`): without `Re z ≤ 0`, `|S_1(1) − (e − 1)| =
  e − 2 > 1/2!`, so the printed bound fails at `z = 1`, `k = 1` (`ITEM.md`, source issues).
-/

namespace QCertBench.ODETAYLORLS.Sanity

open Matrix QCertBench.ODETAYLORLS
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

/-! ## Eq. (8) -/

lemma cBlock_example (M : Matrix (Fin 2) (Fin 2) ℂ) :
    cBlock 2 3 2 M 1 0 = -M ∧ cBlock 2 3 2 M 2 1 = -((2 : ℂ)⁻¹ • M) ∧
      cBlock 2 3 2 M 4 2 = -1 ∧ cBlock 2 3 2 M 4 0 = -1 ∧ cBlock 2 3 2 M 8 4 = -1 ∧
      cBlock 2 3 2 M 10 9 = -1 ∧ cBlock 2 3 2 M 5 5 = 1 ∧ cBlock 2 3 2 M 5 3 = 0 := by
  have h13 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have h910 : Finset.Icc 9 10 = {9, 10} := by decide
  have h4 : Finset.range 4 = {0, 1, 2, 3} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [cBlock, h13, h910, Finset.sum_range_succ, h4, Finset.filter_insert,
      Finset.filter_singleton]

/-! ## Eq. (26) -/

/-- For an invertible `A`, `phiInt A t = (exp(At) − I)A⁻¹`. -/
lemma phiInt_eq_of_isUnit {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A) (t : ℝ) :
    phiInt A t = (NormedSpace.exp ((t : ℂ) • A) - 1) * A⁻¹ := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul] at hs
  have hterm : (fun n : ℕ => ((n + 1)! : ℂ)⁻¹ • ((t : ℂ) • A) ^ (n + 1)) =
      fun n => (((t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ)) • A ^ n) * A := by
    funext n
    rw [smul_pow, smul_smul, Matrix.smul_mul, ← pow_succ, div_eq_inv_mul]
  rw [hterm] at hs
  have hA' : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hA)
  have hs' := hs.mul_right A⁻¹
  simp only [Matrix.mul_assoc, hA', Matrix.mul_one] at hs'
  exact hs'.tsum_eq

/-! ## The hypotheses hold together -/

/-- `x_in = e₀` in `ℂ¹`. -/
def e0 : EuclideanSpace ℂ (Fin 1) :=
  EuclideanSpace.single 0 1

lemma phiInt_zero (t : ℝ) : phiInt (0 : Matrix (Fin 1) (Fin 1) ℂ) t = (t : ℂ) • 1 := by
  rw [phiInt, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

lemma odeSol_example : odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) e0 0 1 = e0 := by
  simp [odeSol, phiInt_zero]

/-- **The hypotheses of the claims hold together** for `N = 1`, `A = 0`, `V = 1`, `λ = 0`, `h = 1`,
`x_in = e₀`, `b = 0`, `m = p = 1`, `k = 5`. -/
theorem example_hyps :
    IsUnit (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      (0 : Matrix (Fin 1) (Fin 1) ℂ) = 1 * diagonal (fun _ => (0 : ℂ)) * (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ ∧
      (∀ i : Fin 1, ‖(fun _ => (0 : ℂ)) i‖ ≤ 1) ∧ (∀ i : Fin 1, ((fun _ => (0 : ℂ)) i).re ≤ 0) ∧
      ‖(0 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ 1 ∧ ‖((1 : ℝ) : ℂ) • (0 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ 1 ∧
      0 < (1 : ℕ) ∧ 5 ≤ 5 ∧ 2 * 1 ≤ (5 + 1)! ∧
      0 < ‖odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) e0 0 ((1 : ℕ) * 1)‖ ∧
      70 * (‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ * ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹‖) * (1 : ℕ) *
          (‖e0‖ + (1 : ℕ) * 1 * ‖(0 : EuclideanSpace ℂ (Fin 1))‖) /
          ‖odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) e0 0 ((1 : ℕ) * 1)‖ ≤ ((5 + 1)! : ℕ) := by
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hsol : odeSol (0 : Matrix (Fin 1) (Fin 1) ℂ) e0 0 ((1 : ℕ) * 1) = e0 := by
    simpa using odeSol_example
  refine ⟨isUnit_one, by simp, fun _ => by simp, fun _ => by simp, by simp, by simp,
    Nat.one_pos, le_rfl, by decide, ?_, ?_⟩
  · rw [hsol, he0]
    exact one_pos
  · rw [hsol, he0, inv_one, norm_one]
    norm_num [Nat.factorial]

/-- **The hypotheses of Lemmas 2 and 10–12 hold together**: `z = −1` satisfies `z ≠ 0`, `|z| ≤ 1`,
`Re(z) ≤ 0`, and `k = 5`, `b = 3`, `m = p = 1` satisfy the conditions on the parameters. -/
lemma lemma_hyps : (-1 : ℂ) ≠ 0 ∧ ‖(-1 : ℂ)‖ ≤ 1 ∧ (-1 : ℂ).re ≤ 0 ∧ 3 ≤ 5 ∧ 2 * 1 ≤ (5 + 1)! := by
  refine ⟨by norm_num, by simp, by simp, by norm_num, by decide⟩

/-! ## Lemma 12 as printed -/

/-- **Lemma 12 needs `Re z ≤ 0`**: at `z = 1`, `k = 1`, `S_1(1) = 1` and `|S_1(1) − (e − 1)/1| = e − 2 >
1/2!`. -/
theorem lemma12_printed_false :
    ¬ (‖taylorS 1 1 - (Complex.exp 1 - 1) * (1 : ℂ)⁻¹‖ ≤ 1 / ((1 + 1)! : ℝ)) := by
  have hS : taylorS 1 1 = 1 := by simp [taylorS]
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hc : taylorS 1 1 - (Complex.exp 1 - 1) * (1 : ℂ)⁻¹ = ((2 - Real.exp 1 : ℝ) : ℂ) := by
    rw [hS]
    rw [show Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) by rw [Complex.ofReal_exp, Complex.ofReal_one]]
    push_cast
    ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  norm_num [Nat.factorial]
  linarith

end

end QCertBench.ODETAYLORLS.Sanity
