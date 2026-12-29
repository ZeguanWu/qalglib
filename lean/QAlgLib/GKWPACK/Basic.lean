import QAlgLib.GKWPACK.Statement
import QAlgLib.CTADAPTIVE.Identity

/-!
# GKWPACK: basic facts about the normalized Hilbert–Schmidt norm

`Re Tr(A†A) = ∑_{i,j} |A_ij|²`, so `‖A‖_HS = √(∑_{i,j} |A_ij|² / d)`; a unitary has `‖U‖_HS = 1`.
The Choi state is linear in the operator.
-/

namespace QAlgLib.GKWPACK

open Matrix QAlgLib.CIRCUIT QAlgLib.CTADAPTIVE

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- `Re Tr(A†A) = ∑_{i,j} |A_ij|²`. -/
lemma re_trace_conjTranspose_mul_self (A : Matrix ι ι ℂ) :
    (trace (Aᴴ * A)).re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma hsNorm_eq (A : Matrix ι ι ℂ) :
    hsNorm A = Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) / Fintype.card ι) := by
  rw [hsNorm, re_trace_conjTranspose_mul_self]

lemma hsNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

lemma hsNorm_sq (A : Matrix ι ι ℂ) :
    hsNorm A ^ 2 = (∑ i, ∑ j, ‖A i j‖ ^ 2) / Fintype.card ι := by
  rw [hsNorm_eq, Real.sq_sqrt (by positivity)]

/-- A unitary has normalized Hilbert–Schmidt norm `1`. -/
lemma hsNorm_of_mem_unitaryGroup [DecidableEq ι] [Nonempty ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) : hsNorm U = 1 := by
  have h : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff' (A := U)).1 hU
  rw [hsNorm, h, trace_one, Complex.natCast_re, div_self (by exact_mod_cast Fintype.card_ne_zero),
    Real.sqrt_one]

/-- The norm of a diagonal matrix. -/
lemma hsNorm_diagonal [DecidableEq ι] (w : ι → ℂ) :
    hsNorm (diagonal w) = Real.sqrt ((∑ i, ‖w i‖ ^ 2) / Fintype.card ι) := by
  rw [hsNorm_eq]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diagonal_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), norm_zero,
    zero_pow two_ne_zero]) (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl]

lemma hsNorm_zero : hsNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [hsNorm]

/-- The Choi state is linear: `|ι_{U − cV}⟩ = |ι_U⟩ − c|ι_V⟩`. -/
lemma choiState_sub_smul {n : ℕ} (U V : Op n) (c : ℂ) :
    choiState (U - c • V) = choiState U - c • choiState V := by
  ext z
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = Fin.append x y := ⟨_, _, (DENSITY.append_split z).symm⟩
  simp only [PiLp.sub_apply, PiLp.smul_apply, choiState_append, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

lemma choiState_smul {n : ℕ} (c : ℂ) (U : Op n) : choiState (c • U) = c • choiState U := by
  have h := choiState_sub_smul (0 : Op n) U (-c)
  rw [neg_smul, sub_neg_eq_add, zero_add, neg_smul, sub_neg_eq_add] at h
  rw [h]
  have h0 : choiState (0 : Op n) = 0 := by
    have := choiState_sub_smul (0 : Op n) 0 1
    rw [one_smul, sub_self, one_smul, sub_self] at this
    exact this
  rw [h0, zero_add]

end

end QAlgLib.GKWPACK
