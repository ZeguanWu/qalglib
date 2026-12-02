import QCertBench.EWUNBOUNDED.Statement
import QCertBench.UNIVRESOURCE.Sanity
import QCertBench.RANKWIDTH.Main
import QCertBench.GRAPHSTATE.Graph

/-!
# EWUNBOUNDED: sanity checks

Not part of the proof. They check the definitions and show which hypotheses of the claims can hold (corrected after the
review, Astra's note N3: the antecedents of `Theorem5`, `NotUniversal` and `BoundedRankWidth` contain `GridUnbounded`,
which is not shown):

* **The `k × k` cluster** (`gridIso`, `card_sq`, `clusterSq_hyps`): `gridGraph k` is item CLUSTER's `k × k` cluster
  graph up to the numbering of its sites, the square has `k²` sites, and `|C_{k×k}⟩` is a unit vector on at least one
  qubit for `k ≥ 1`.
* **A universal resource exists** (`universal_hyps`): item UNIVRESOURCE's family of all states, for `ClusterBound` and
  `Theorem5`.
* **A resource of bounded `E_wd` exists** (`bounded_hyps`, added after the review): item UNIVRESOURCE's one-state family
  `{|0⟩}` has `E_wd(Ψ) < ∞`, the other antecedent of `NotUniversal`.
* **`BoundedRankWidth`'s hypotheses on the family hold** (`boundedRW_hyps`): the one-vertex graph state has
  rank-width `0`.

The hypothesis `GridUnbounded` of `Theorem5`, `NotUniversal` and `BoundedRankWidth` is the cited step (issue MBR-3);
it is not shown here.
-/

namespace QCertBench.EWUNBOUNDED.Sanity

open QCertBench.CIRCUIT QCertBench.GRAPHSTATE QCertBench.CLUSTER QCertBench.EWUNBOUNDED

noncomputable section

/-- **`gridGraph k` is the lattice graph of the `k × k` square** (item CLUSTER's `clusterGraph (sq k)`), with the sites
numbered. -/
def gridIso (k : ℕ) : gridGraph k ≃g clusterGraph (sq k) where
  toEquiv := (sq k).equivFin.symm
  map_rel_iff' := Iff.rfl

/-- **The square has `k²` sites.** -/
theorem card_sq (k : ℕ) : (sq k).card = k * k := by
  rw [sq, Finset.card_image_of_injective, Finset.card_product, Finset.card_range]
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at h0 h1
  exact Prod.ext h0 h1

/-- For `k ≥ 1`, `|C_{k×k}⟩` is a state on at least one qubit. -/
theorem clusterSq_hyps (k : ℕ) (hk : 1 ≤ k) : 1 ≤ (sq k).card ∧ ‖clusterSq k‖ = 1 :=
  ⟨by rw [card_sq]; exact Nat.mul_le_mul hk hk, norm_graphState _⟩

/-- **A universal resource of states on at least one qubit exists** (item UNIVRESOURCE's `allStates`). -/
theorem universal_hyps :
    (∀ i, 1 ≤ (UNIVRESOURCE.Sanity.allStates i).1 ∧ ‖(UNIVRESOURCE.Sanity.allStates i).2‖ = 1) ∧
      UNIVRESOURCE.IsUniversal UNIVRESOURCE.Sanity.allStates :=
  ⟨UNIVRESOURCE.Sanity.allStates_universal.2, UNIVRESOURCE.Sanity.allStates_universal.1⟩

/-- **A resource of bounded `E_wd`** (added after the review, Astra's note N3): the one-state family `{|0⟩}` of item
UNIVRESOURCE is a family of states on at least one qubit with `E_wd(Ψ) < ∞`, the bounded-width antecedent of
`NotUniversal`. -/
theorem bounded_hyps :
    (∀ i, 1 ≤ (UNIVRESOURCE.Sanity.oneQubit i).1 ∧ ‖(UNIVRESOURCE.Sanity.oneQubit i).2‖ = 1) ∧
      UNIVRESOURCE.supOn ENTWIDTH.ewd UNIVRESOURCE.Sanity.oneQubit < ⊤ := by
  refine ⟨UNIVRESOURCE.Sanity.cor2_hyps.1, ?_⟩
  rw [UNIVRESOURCE.supOn]
  simp only [UNIVRESOURCE.Sanity.oneQubit, ciSup_const]
  exact EReal.coe_lt_top _

/-- **`BoundedRankWidth`'s hypotheses on the family hold**: the one-vertex graph has rank-width `0`. -/
theorem boundedRW_hyps : 1 ≤ 1 ∧ RANKWIDTH.rankWidth (⊥ : SimpleGraph (Fin 1)) ≤ 0 :=
  ⟨le_rfl, (RANKWIDTH.statement.2.2.2.2.2.1 (Fin 1) ⊥ (by simp)).2.le⟩

end

end QCertBench.EWUNBOUNDED.Sanity
