import QCertBench.ENTWIDTH.Cut
import QCertBench.ENTWIDTH.Statement
import QCertBench.UNIVRESOURCE.Bridge

/-!
# ENTWIDTH: the entropy across a cut does not increase under deterministic LOCC (the step (19))

VDMB07 uses this step without statement (issue MBR-2). It is proved here from item LOCC and item UNIVRESOURCE:
* `entropy_le_of_majorized` (Schur concavity): `λ(H) ≺ λ(K)` gives `S(K) ≤ S(H)`. By Proposition 12.11 (item LOCC),
  `λ(H) = Σ_j p_j P_j λ(K)`; Jensen's inequality for the concave `η(x) = −x ln x` at each entry, and the invariance of
  `Σ_i η(λ_i)` under permutations, give `Σ_i η(λ(H)_i) ≥ Σ_i η(λ(K)_i)`.
* `entropy_reducedA_le`: item LOCC's Theorem 12.15 (`λ_ψ ≺ λ_φ` when `|ψ⟩ → |φ⟩` by LOCC) and Schur concavity.
* `step19`: item UNIVRESOURCE's `bridge` turns a protocol among single-qubit parties into one of item LOCC's bipartite
  model across `(A, V ∖ A)`.
-/

namespace QCertBench.ENTWIDTH

open Matrix QCertBench.CIRCUIT QCertBench.VREG
open scoped ComplexOrder

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sum_eigenvalues_eq₀ {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hH.eigenvalues i) = ∑ j, f (hH.eigenvalues₀ j) := by
  rw [LOCC.eigenvalues_eq_comp hH]
  exact Equiv.sum_comp (LOCC.eqv ι) (fun j => f (hH.eigenvalues₀ j))

lemma eigenvalues₀_nonneg {K : Matrix ι ι ℂ} (hK : K.PosSemidef) (j : Fin (Fintype.card ι)) :
    0 ≤ hK.isHermitian.eigenvalues₀ j := by
  have := hK.eigenvalues_nonneg ((LOCC.eqv ι).symm j)
  rwa [LOCC.eigenvalues_eq_comp, Function.comp_apply, Equiv.apply_symm_apply] at this

/-- **Schur concavity of the entropy**: if `λ(H) ≺ λ(K)` (item LOCC's `Majorized`), with `K ≥ 0`, then
`S(K) ≤ S(H)`. -/
theorem entropy_le_of_majorized {H K : Matrix ι ι ℂ} (hH : H.IsHermitian) (hK : K.PosSemidef)
    (h : LOCC.Majorized hH.eigenvalues₀ hK.isHermitian.eigenvalues₀) : entropy K ≤ entropy H := by
  set x := hH.eigenvalues₀
  set y := hK.isHermitian.eigenvalues₀
  obtain ⟨k, p, σ, hp, hp1, hx⟩ := LOCC.exists_sum_of_mem_permHull (LOCC.mem_permHull_of_majorized h)
  have hxi : ∀ i, x i = ∑ j, p j * y (σ j i) := fun i => by
    rw [hx]
    simp [Finset.sum_apply, permMatrix_mulVec]
  have hy : ∀ i, 0 ≤ y i := eigenvalues₀_nonneg hK
  have key : ∑ i, Real.negMulLog (y i) ≤ ∑ i, Real.negMulLog (x i) := by
    calc ∑ i, Real.negMulLog (y i)
        = ∑ j, p j * ∑ i, Real.negMulLog (y i) := by rw [← Finset.sum_mul, hp1, one_mul]
      _ = ∑ j, p j * ∑ i, Real.negMulLog (y (σ j i)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Equiv.sum_comp (σ j) (fun i => Real.negMulLog (y i))]
      _ = ∑ i, ∑ j, p j * Real.negMulLog (y (σ j i)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ ≤ ∑ i, Real.negMulLog (x i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hxi i]
          have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := p) (p := fun j => y (σ j i))
            (fun j _ => hp j) hp1 (fun j _ => Set.mem_Ici.2 (hy _))
          simpa [smul_eq_mul] using this
  rw [entropy_eq_sum_negMulLog hK.isHermitian, entropy_eq_sum_negMulLog hH, sum_eigenvalues_eq₀,
    sum_eigenvalues_eq₀]
  exact div_le_div_of_nonneg_right key (Real.log_nonneg one_le_two)

/-- **The entropy of entanglement does not increase under deterministic bipartite LOCC** (item LOCC's model). -/
theorem entropy_reducedA_le {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    {ψ φ : ιA × ιB → ℂ} (hψ : LOCC.IsState ψ) (hφ : LOCC.IsState φ) (h : LOCC.LOCCTransforms ψ φ) :
    entropy (LOCC.reducedA φ) ≤ entropy (LOCC.reducedA ψ) := by
  obtain ⟨hH, hK, hmaj⟩ := LOCC.theorem15 ιA ιB ψ φ hψ hφ h
  exact entropy_le_of_majorized hH (LOCC.reducedA_posSemidef φ) hmaj

/-- **The step (19)**, from item UNIVRESOURCE's bridge. -/
theorem step19 : Step19 := by
  intro V _ _ A φ φ' hφ hφ' h
  unfold cutEntropy
  rw [cutState_eq, cutState_eq]
  exact entropy_reducedA_le (isState_bisplit A hφ) (isState_bisplit A hφ') (UNIVRESOURCE.bridge V A φ φ' h)

end

end QCertBench.ENTWIDTH
