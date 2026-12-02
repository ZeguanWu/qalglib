import QCertBench.MMW.Statement

/-!
# MMW: the iterates are density matrices (proof of `IterateDensity`)

`S = −η Σ_{τ<t} M_τ` is Hermitian, so `W = exp S = exp(S/2)ᴴ exp(S/2)` is positive semidefinite,
and `W` is invertible (`exp S · exp(−S) = I`), so its trace is positive. Then `ρ = W / Tr W` is
positive semidefinite with trace `1`.
-/

namespace QCertBench.MMW

open Matrix QCertBench.DENSITY
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_accLoss (M : ℕ → Matrix ι ι ℂ) (hM : ∀ τ, (M τ).IsHermitian) (t : ℕ) :
    (accLoss M t).IsHermitian := by
  unfold accLoss
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (hM t)

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_real_smul {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (r : ℝ) :
    ((r : ℂ) • B).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hB.eq]
  congr 1
  simp

/-- An exponential of a Hermitian matrix is positive semidefinite. -/
lemma posSemidef_exp {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : (NormedSpace.exp S).PosSemidef := by
  have hhalf : ((1 / 2 : ℝ) : ℂ) • S + ((1 / 2 : ℝ) : ℂ) • S = S := by
    rw [← add_smul]
    norm_num
  have hB : (NormedSpace.exp (((1 / 2 : ℝ) : ℂ) • S)).IsHermitian :=
    (isHermitian_real_smul hS _).exp
  have h : NormedSpace.exp S =
      (NormedSpace.exp (((1 / 2 : ℝ) : ℂ) • S))ᴴ * NormedSpace.exp (((1 / 2 : ℝ) : ℂ) • S) := by
    rw [hB.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), hhalf]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- An exponential is not zero (on a non-empty index set). -/
lemma exp_ne_zero [Nonempty ι] (S : Matrix ι ι ℂ) : NormedSpace.exp S ≠ 0 := by
  intro h
  have h1 : NormedSpace.exp S * NormedSpace.exp (-S) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl S)), add_neg_cancel,
      NormedSpace.exp_zero]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_weightExponent (η : ℝ) (M : ℕ → Matrix ι ι ℂ) (hM : ∀ τ, (M τ).IsHermitian)
    (t : ℕ) : ((-(η : ℂ)) • accLoss M t).IsHermitian := by
  have := isHermitian_real_smul (isHermitian_accLoss M hM t) (-η)
  simpa using this

/-- **The iterates are density matrices.** -/
theorem iterateDensity : IterateDensity.{u} := by
  intro ι _ _ _ M η hM t
  have hS := isHermitian_weightExponent η M hM t
  have hW : (mmwWeight η M t).PosSemidef := posSemidef_exp hS
  have hne : (mmwWeight η M t).trace ≠ 0 := fun h0 =>
    exp_ne_zero _ ((hW.trace_eq_zero_iff).1 h0)
  have hnn : 0 ≤ (mmwWeight η M t).trace := hW.trace_nonneg
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hnn
  set r := (mmwWeight η M t).trace.re
  have htr : (mmwWeight η M t).trace = (r : ℂ) := Complex.ext rfl (by simpa using him.symm)
  have hr : r ≠ 0 := fun h => hne (by rw [htr, h, Complex.ofReal_zero])
  refine ⟨?_, ?_⟩
  · unfold mmwIterate
    rw [htr, ← Complex.ofReal_inv]
    exact hW.smul (Complex.zero_le_real.2 (inv_nonneg.2 hre))
  · unfold mmwIterate
    rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ hne]

end QCertBench.MMW
