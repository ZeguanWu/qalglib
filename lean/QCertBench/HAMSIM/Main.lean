import QCertBench.HAMSIM.Theorem2

/-!
# HAMSIM: main theorem

`statement` is the theorem of item `HAMSIM`: BACS Lemma 1 (`lemma1`), the trace-distance display
(`traceDistanceBound`), Theorem 1 (`theorem1`) and (2) (`eq2`) in `QCertBench.HAMSIM.Lemma1`; Lemma 2
(`lemma2`) in `QCertBench.HAMSIM.Decomp`; Theorem 2 (`theorem2`) in `QCertBench.HAMSIM.Theorem2`; the
block `sparse`'s row and column claim and DHM's colouring below.
-/

namespace QCertBench.HAMSIM

open Matrix QCertBench.Sparse

/-- **The block `sparse`**: for Hermitian `A` row access also gives column access. -/
theorem rowGivesColumn : RowGivesColumn := by
  intro ι _ s A hA
  have hsym : ∀ x y, A y x = star (A x y) := fun x y => by
    have := congrFun (congrFun hA y) x
    simpa [conjTranspose_apply] using this.symm
  refine ⟨⟨colSparse_of_rowSparse hA, ?_⟩, fun x y => ⟨?_, hsym x y⟩⟩
  · intro h j
    refine le_trans (le_of_eq ?_) (h j)
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsym j k]
    simp
  · rw [hsym x y]
    simp

/-- **DHM Lemma 1**: the colouring by index pairs. -/
theorem dhmColouring : DHMColouring := by
  intro L R d adj ia ib hL hR
  refine ⟨by simp; ring, fun a b b' h1 h2 h3 => ?_, fun a a' b h1 h2 h3 => ?_⟩
  · exact hL a b b' h1 h2 (Prod.mk.inj h3).1
  · exact hR b a a' h1 h2 (Prod.mk.inj h3).2

/-- **The main theorem of item `HAMSIM`.** -/
theorem statement : Statement :=
  ⟨lemma1, traceDistanceBound, theorem1, eq2, lemma2, theorem2, rowGivesColumn, dhmColouring⟩

end QCertBench.HAMSIM
