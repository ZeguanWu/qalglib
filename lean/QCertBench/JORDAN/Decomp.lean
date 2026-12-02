import QCertBench.JORDAN.Step

/-!
# JORDAN: the decomposition, block by block

Every subspace `W` invariant under `P` and `Q` is the orthogonal sum of blocks: take one block
`S ≤ W` (`exists_block`), then decompose `Sᗮ ⊓ W`, which is invariant because `P` and `Q` are
self-adjoint and has smaller dimension. This recursion replaces GSLW's one-step construction
(Definition 12 and Table 2); it also avoids the partition step of Regev's notes (issue JOR-2),
since each later block lies in the orthogonal complement of the earlier ones.
-/

namespace QCertBench.JORDAN

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The span of `S, V 0, …, V (n−1)` is `S ⊔ ⨆ V`. -/
theorem iSup_cons {n : ℕ} (S : Submodule ℂ E) (V : Fin n → Submodule ℂ E) :
    (⨆ i, (Fin.cons S V : Fin (n + 1) → Submodule ℂ E) i) = S ⊔ ⨆ i, V i := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact le_sup_left
    · simp only [Fin.cons_succ]
      exact le_sup_of_le_right (le_iSup V j)
  · refine sup_le ?_ (iSup_le fun j => ?_)
    · have h := le_iSup (fun i => (Fin.cons S V : Fin (n + 1) → Submodule ℂ E) i) 0
      simpa only [Fin.cons_zero] using h
    · have h := le_iSup (fun i => (Fin.cons S V : Fin (n + 1) → Submodule ℂ E) i) j.succ
      simpa only [Fin.cons_succ] using h

variable [FiniteDimensional ℂ E] {P Q : E →L[ℂ] E}

/-- **Every invariant subspace is an orthogonal sum of blocks**, by induction on its
dimension. -/
theorem exists_blocks (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ∀ (k : ℕ) (W : Submodule ℂ E), Module.finrank ℂ W = k → Invariant P W → Invariant Q W →
      ∃ (n : ℕ) (V : Fin n → Submodule ℂ E),
        (∀ i j, i ≠ j → V i ⟂ V j) ∧ (⨆ i, V i) = W ∧ ∀ i, IsBlock P Q (V i) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W hk hPW hQW
  by_cases hW : W = ⊥
  · refine ⟨0, Fin.elim0, fun i => i.elim0, ?_, fun i => i.elim0⟩
    rw [hW]
    exact iSup_of_empty _
  obtain ⟨S, hSW, hS0, hSb⟩ := exists_block hP hQ W hW hPW hQW
  have hPW' : Invariant P (Sᗮ ⊓ W) := invariant_inf (invariant_orthogonal hP hSb.1) hPW
  have hQW' : Invariant Q (Sᗮ ⊓ W) := invariant_inf (invariant_orthogonal hQ hSb.2.1) hQW
  have hdim : Module.finrank ℂ (Sᗮ ⊓ W : Submodule ℂ E) < k := by
    have h := Submodule.finrank_add_inf_finrank_orthogonal hSW
    have hpos : Module.finrank ℂ S ≠ 0 := fun h0 => hS0 (Submodule.finrank_eq_zero.mp h0)
    omega
  obtain ⟨n, V, hortho, hsup, hblock⟩ := ih _ hdim (Sᗮ ⊓ W) rfl hPW' hQW'
  have hVle : ∀ i, V i ≤ Sᗮ := fun i => (le_iSup V i).trans (hsup.le.trans inf_le_left)
  refine ⟨n + 1, Fin.cons S V, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
    · exact absurd rfl hij
    · simp only [Fin.cons_zero, Fin.cons_succ]
      exact (Submodule.isOrtho_iff_le.mpr (hVle j')).symm
    · simp only [Fin.cons_zero, Fin.cons_succ]
      exact Submodule.isOrtho_iff_le.mpr (hVle i')
    · simp only [Fin.cons_succ]
      exact hortho i' j' (fun h => hij (by rw [h]))
  · rw [iSup_cons, hsup]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hSW
  · intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simpa only [Fin.cons_zero] using hSb
    · simpa only [Fin.cons_succ] using hblock i'

end QCertBench.JORDAN
