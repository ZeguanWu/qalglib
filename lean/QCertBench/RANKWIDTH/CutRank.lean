import QCertBench.RANKWIDTH.Statement

/-!
# RANKWIDTH: the cut matrix and the cut-rank

* `cutMatrix` (VDVB07 Eq. (6)): the entries of `Γ(A, B)` are `Γ_ab`.
* `cutRankSymm`: `Γ(B, A)` is `Γ(A, B)ᵀ` reindexed (the adjacency matrix is symmetric), so the two ranks agree.
* `cutRankRelabel`: along a graph isomorphism `φ`, `Γ'(φA, φB)` reindexed by `φ` is `Γ(A, B)`.
-/

namespace QCertBench.RANKWIDTH

open Matrix QCertBench.ENTWIDTH QCertBench.SCHMIDTGRAPH

noncomputable section

/-- **VDVB07 Eq. (6)**: `Γ(A, B)_{ab} = Γ_ab`. -/
theorem cutMatrix : CutMatrix := by
  intro V _ _ G _ A a b
  simp only [cutMat, submatrix_apply, SimpleGraph.adjMatrix_apply]

/-- **`rank Γ(B, A) = rank Γ(A, B)`.** -/
theorem cutRankSymm : CutRankSymm := by
  intro V _ _ G _ A
  unfold cutRank
  have h : cutMat G Aᶜ = (cutMat G A)ᵀ.submatrix
      (Equiv.subtypeEquivRight fun x => Finset.mem_compl)
      (Equiv.subtypeEquivRight fun x => by rw [Finset.mem_compl, not_not]) := by
    ext a b
    simp only [cutMat, submatrix_apply, transpose_apply, Equiv.subtypeEquivRight_apply_coe,
      SimpleGraph.adjMatrix_apply]
    exact if_congr (G.adj_comm _ _) rfl rfl
  rw [h, rank_submatrix, rank_transpose]

/-- **The cut-rank under a graph isomorphism.** -/
theorem cutRankRelabel : CutRankRelabel := by
  intro V W _ _ _ _ G G' _ _ φ A
  unfold cutRank
  have h : (cutMat G' (A.map φ.toEquiv.toEmbedding)).submatrix
      (φ.toEquiv.subtypeEquiv fun a => (Finset.mem_map' φ.toEquiv.toEmbedding).symm)
      (φ.toEquiv.subtypeEquiv fun b => not_congr (Finset.mem_map' φ.toEquiv.toEmbedding).symm) =
      cutMat G A := by
    ext a b
    simp only [cutMat, submatrix_apply, Equiv.subtypeEquiv_apply, SimpleGraph.adjMatrix_apply]
    exact if_congr φ.map_adj_iff rfl rfl
  rw [← h, rank_submatrix]

end

end QCertBench.RANKWIDTH
