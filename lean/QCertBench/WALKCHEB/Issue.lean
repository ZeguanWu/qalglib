import QCertBench.WALKCHEB.Lemma15

/-!
# WALKCHEB: issue WALKCHEB-1, negative diagonal entries

* A consistent root forces `A_{jj} = |r_{jj}|² ≥ 0`: CKS's condition on the diagonal is
  `r_{jj} r̄_{jj} = A*_{jj}`.
* For `A = (−1/2)`, `d = 1`, the position list `ν(0, 0) = 0`, and any roots `r` with
  `r² = A* = −1/2`: `T†T = 𝟙` (`Basic.isometry` needs no consistency), and
  `(T†ST)_{00} = |r_{00}|² = 1/2` (`Basic.swap_entry`), not `H_{00} = −1/2`. Since `WT = ST`,
  `⟨T|0⟩, WT|0⟩⟩ = (T†ST)_{00} = 1/2`, not the eigenvalue `−1/2` that Lemma 15's top-left entry
  claims.
-/

namespace QCertBench.WALKCHEB

open Matrix
open QCertBench.QUBITIZATION (mv mv_apply mv_mul inner_mv)
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-- **Issue WALKCHEB-1.** -/
theorem negativeDiagonal_proof : NegativeDiagonal := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ _ A r hr j
    have h := (hr j j).2
    rw [Complex.mul_conj] at h
    have hA : A j j = ((Complex.normSq (r j j) : ℝ) : ℂ) := by
      rw [← Complex.conj_conj (A j j), ← h, Complex.conj_ofReal]
    rw [hA, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, Complex.normSq_nonneg _⟩
  · refine ⟨?_, ?_, ⟨fun j => ?_, fun j k _ => ⟨0, ?_⟩⟩, ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      simp [negA]
    · intro j k
      fin_cases j; fin_cases k
      norm_num [negA]
    · intro ℓ ℓ' _
      exact Subsingleton.elim ℓ ℓ'
    · exact Subsingleton.elim _ _
    · ext i
      fin_cases i
      simp [mv_apply, hamH, negA]
  · intro r hsq
    have hinj : ∀ j, Function.Injective (negNu j) := fun j ℓ ℓ' _ => Subsingleton.elim ℓ ℓ'
    have hcov : ∀ j k, negA j k ≠ 0 → ∃ ℓ, negNu j ℓ = k :=
      fun j k _ => ⟨0, Subsingleton.elim _ _⟩
    have hmax : ∀ j k, ‖negA j k‖ ≤ 1 := by
      intro j k
      fin_cases j; fin_cases k
      norm_num [negA]
    have hT := isometry Nat.one_pos hmax hinj hcov hsq
    have h00 : ((isoT 1 negA negNu r)ᴴ * swapOp (Fin 1) * isoT 1 negA negNu r) 0 0 = 1 / 2 := by
      rw [swap_entry hinj hcov hsq, norm_root_sq hsq]
      norm_num [negA]
    refine ⟨fun h => ?_, ?_⟩
    · have h' := congrFun (congrFun h 0) 0
      rw [h00] at h'
      norm_num [hamH, negA] at h'
    · rw [← mv_mul, walk_mul_isoT hT, mv_mul, inner_mv, ← mv_mul, ← mv_mul,
        EuclideanSpace.inner_single_left, mv_apply, Fin.sum_univ_one, h00]
      norm_num

end

end QCertBench.WALKCHEB
