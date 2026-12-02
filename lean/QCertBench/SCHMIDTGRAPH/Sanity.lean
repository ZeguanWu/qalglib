import QCertBench.SCHMIDTGRAPH.Statement
import QCertBench.VREG.Main
import QCertBench.GRAPHSTATE.Main
import QCertBench.GRAPHBASIS.Main
import QCertBench.DENSITY.Main

/-!
# SCHMIDTGRAPH: sanity checks of the definitions

* `ρ^A_G` and `tr_A[|G⟩⟨G|]` are density operators (unit trace, positive): they are reduced states.
* The cut matrix has the entries of the adjacency matrix between `A` and `B`; `G[A]` and `G − A` keep the
  adjacency of `G`.
* `U(0) = 1` and `|Γ′∅⟩_{G[A]} = |G[A]⟩` (the trivial cases of HEB04 Eq. (42) and HDERVB06 Eq. (115)).
* `𝒮_A` contains the identity, so it is never empty.
* The claims quantify over every finite graph and every cut, with no other hypothesis; they elaborate on
  the edge on two vertices with the cut `A = {0}`.
-/

namespace QCertBench.SCHMIDTGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `ρ^A_G = tr_B |G⟩⟨G|` is a density operator. -/
theorem isDensity_rhoA (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    IsDensity (rhoA G A) :=
  isDensity_ptraceR ((isDensity_relabelOp_iff _ _).1 (isDensity_ketbra (norm_graphState G)))

/-- `tr_A[|G⟩⟨G|]` is a density operator. -/
theorem isDensity_rhoB (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    IsDensity (rhoB G A) :=
  isDensity_ptraceL ((isDensity_relabelOp_iff _ _).1 (isDensity_ketbra (norm_graphState G)))

omit [Fintype V] [DecidableEq V] in
/-- The cut matrix is the adjacency between `A` and `B` over `𝔽₂`. -/
theorem cutMat_apply (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (a : {a // a ∈ A})
    (b : {b // b ∉ A}) : cutMat G A a b = if G.Adj a.1 b.1 then 1 else 0 := by
  simp [cutMat, SimpleGraph.adjMatrix_apply]

omit [Fintype V] [DecidableEq V] in
/-- `G[A]` and `G − A` keep the adjacency of `G`. -/
theorem induced_adj (G : SimpleGraph V) (A : Finset V) :
    (∀ a a' : {a // a ∈ A}, (inducedIn G A).Adj a a' ↔ G.Adj a.1 a'.1) ∧
      ∀ b b' : {b // b ∉ A}, (inducedOut G A).Adj b b' ↔ G.Adj b.1 b'.1 :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- `U(0) = 1`. -/
theorem cutOp_zero (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : cutOp G A 0 = 1 := by
  have : vecSupp ((0 : {a // a ∈ A} → ZMod 2) ᵥ* cutMat G A) = ∅ := by
    ext b; simp [vecSupp]
  rw [cutOp, this, onSet_empty]

/-- `|Γ′∅⟩_{G[A]} = |G[A]⟩`. -/
theorem cutKet_zero (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutKet G A 0 = graphState (inducedIn G A) := by
  have : vecSupp (cutMat G A *ᵥ (0 : {b // b ∉ A} → ZMod 2)) = ∅ := by
    ext a; simp [vecSupp]
  rw [cutKet, this, graphBasis_empty]

/-- `1 ∈ 𝒮_A`. -/
theorem one_mem_stabA (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {n : ℕ}
    (e : V ≃ Fin n) : (1 : VOp {a // a ∈ A}) ∈ stabA G A e := by
  refine ⟨1, one_mem _, ?_⟩
  rw [OneMemClass.coe_one, relabelOp_one, relabelOp_one, opTensor_one]

/-- The claims elaborate on the edge on two vertices with the cut `A = {0}`. -/
example (h : SchmidtRank.{0}) :
    (rhoA (⊤ : SimpleGraph (Fin 2)) {0}).rank = 2 ^ (cutMat (⊤ : SimpleGraph (Fin 2)) {0}).rank :=
  (h (Fin 2) ⊤ {0}).2.2.1

example (h : StabilizerSum.{0}) :
    rhoA (⊤ : SimpleGraph (Fin 2)) {0} = ((2 : ℂ) ^ ({0} : Finset (Fin 2)).card)⁻¹ •
      ∑ᶠ σ ∈ stabA (⊤ : SimpleGraph (Fin 2)) {0} (Equiv.refl (Fin 2)), σ :=
  (h (Fin 2) ⊤ {0} 2 (Equiv.refl _)).2

end

end QCertBench.SCHMIDTGRAPH
