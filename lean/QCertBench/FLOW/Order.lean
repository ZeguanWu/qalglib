import QCertBench.FLOW.Statement

/-!
# FLOW: a product order exists (DK06 p. 3)

"Since the product can always be ordered according to `>`": a finite set has a listing along a
strict order, a minimal element first (the order is well founded on a finite type).
-/

namespace QCertBench.FLOW

open QCertBench.OPENGRAPH

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite set has a listing, each element once, with no element after one that is `>`
it. -/
theorem exists_list_of_finset (gt : V → V → Prop) (hs : IsStrictOrder V gt) (s : Finset V) :
    ∃ l : List V, l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ s) ∧ l.Pairwise fun a b => ¬ gt a b := by
  have : IsTrans V fun x y => gt y x := ⟨fun _ _ _ h₁ h₂ => hs.trans _ _ _ h₂ h₁⟩
  have : Std.Irrefl fun x y : V => gt y x := ⟨fun a => hs.irrefl a⟩
  have hwf : WellFounded fun x y : V => gt y x :=
    Finite.wellFounded_of_trans_of_irrefl _
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
    · obtain ⟨m, hm, hmin⟩ := hwf.has_min (s : Set V) hne
      obtain ⟨l, hnd, hmem, hpw⟩ := ih (s.erase m) (Finset.erase_ssubset hm)
      refine ⟨m :: l, List.nodup_cons.2 ⟨fun h => ?_, hnd⟩, fun i => ?_, ?_⟩
      · exact (Finset.notMem_erase m s) ((hmem m).1 h)
      · rw [List.mem_cons, hmem, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hi⟩)
          · exact hm
          · exact hi
        · intro hi
          by_cases him : i = m
          · exact Or.inl him
          · exact Or.inr ⟨him, hi⟩
      · refine List.pairwise_cons.2 ⟨fun b hb => ?_, hpw⟩
        exact hmin b (Finset.mem_coe.2 (Finset.mem_of_mem_erase ((hmem b).1 hb)))

/-- **The claim `OrderExists`.** -/
theorem orderExists : OrderExists.{u} := by
  intro V _ _ og gt hs
  obtain ⟨l, hnd, hmem, hpw⟩ := exists_list_of_finset gt hs (Finset.univ.filter fun i => i ∉ og.O)
  exact ⟨l, hnd, fun i => by rw [hmem]; simp, hpw⟩

end QCertBench.FLOW
