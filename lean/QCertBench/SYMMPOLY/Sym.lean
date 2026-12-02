import QCertBench.SYMMPOLY.Statement
import QCertBench.QUERYPOLY.Multilin

/-!
# SYMMPOLY: the symmetrization

`SymValue`, `SymDegree` and `SymSymmetric`, and that `p^{sym}` is multilinear when `p` is.

* The value: `eval X (rename π p) = eval (X ∘ π) p` (Mathlib's `eval_rename`), and `eval` is linear.
* The degree: `rename` along any map does not raise the total degree, nor do sums and scalars.
* Symmetry: `rename σ (rename π p) = rename (σ * π) p`, and `π ↦ σ * π` permutes `S_N`.
* Multilinear: `rename π` moves the exponents of a monomial to other variables
  (`Finsupp.mapDomain`), so they stay at most `1`.
-/

namespace QCertBench.SYMMPOLY

open MvPolynomial QCertBench.QUERYPOLY

noncomputable section

variable {N : ℕ}

/-- **`SymValue`**: `p^{sym}(X) = (∑_π p(π(X)))/N!`. -/
theorem symValue : SymValue := by
  intro N p X
  rw [sym, smul_eval, map_sum]
  simp only [eval_rename]
  rw [inv_mul_eq_div]

/-- **`SymDegree`**: `deg p^{sym} ≤ deg p`. -/
theorem symDegree : SymDegree := by
  intro N p
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetSum _ _).trans ?_)
  exact Finset.sup_le fun π _ => totalDegree_rename_le _ _

/-- **`SymSymmetric`**: `p^{sym}` is fixed by every permutation of the variables. -/
theorem symSymmetric : SymSymmetric := by
  intro N p σ
  rw [sym, map_smul, map_sum]
  congr 1
  simp only [rename_rename, ← Equiv.Perm.coe_mul]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π : Equiv.Perm (Fin N) => rename (⇑π) p)

/-- Renaming the variables by a permutation keeps a polynomial multilinear. -/
lemma isMultilinear_rename (π : Equiv.Perm (Fin N)) {p : MvPolynomial (Fin N) ℝ} (hp : IsMultilinear p) :
    IsMultilinear (rename π p) := by
  intro m hm i
  rw [support_rename_of_injective π.injective] at hm
  obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
  rw [Finsupp.mapDomain_equiv_apply]
  exact hp m' hm' _

/-- **`p^{sym}` is multilinear when `p` is.** -/
theorem isMultilinear_sym {p : MvPolynomial (Fin N) ℝ} (hp : IsMultilinear p) :
    IsMultilinear (sym p) := by
  have hsum : IsMultilinear (∑ π : Equiv.Perm (Fin N), rename π p) :=
    isMultilinear_sum _ _ fun π _ => isMultilinear_rename π hp
  intro m hm i
  exact hsum m (support_smul hm) i

end

end QCertBench.SYMMPOLY
