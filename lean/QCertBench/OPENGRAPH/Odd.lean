import QCertBench.OPENGRAPH.Statement

/-!
# OPENGRAPH: odd neighbourhoods (proofs)

Proof of the claim `OddNeighbourhood`: `Odd(K)` is the set of vertices with an odd number of
neighbours in `K`, `Odd(∅) = ∅`, `Odd({v}) = N_G(v)` and `Odd(K Δ L) = Odd(K) Δ Odd(L)`.
-/

namespace QCertBench.OPENGRAPH

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_oddNbhd (K : Finset V) (u : V) :
    u ∈ oddNbhd G K ↔ (G.neighborFinset u ∩ K).card % 2 = 1 := by
  simp [oddNbhd]

theorem mem_oddNbhd_iff_odd (K : Finset V) (u : V) :
    u ∈ oddNbhd G K ↔ Odd (G.neighborFinset u ∩ K).card := by
  rw [mem_oddNbhd, Nat.odd_iff]

theorem oddNbhd_empty : oddNbhd G ∅ = ∅ := by
  ext u
  simp [mem_oddNbhd]

theorem oddNbhd_singleton (v : V) : oddNbhd G {v} = G.neighborFinset v := by
  ext u
  rw [mem_oddNbhd, Finset.inter_singleton]
  by_cases h : G.Adj u v
  · have hv : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr h
    have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr (G.adj_symm h)
    simp [hv, hu]
  · have hv : v ∉ G.neighborFinset u := fun h' => h ((SimpleGraph.mem_neighborFinset G u v).mp h')
    have hu : u ∉ G.neighborFinset v := fun h' =>
      h (G.adj_symm ((SimpleGraph.mem_neighborFinset G v u).mp h'))
    simp [hv, hu]

omit [Fintype V] in
/-- The parity of `|A ∩ (K Δ L)|` is the sum of the parities of `|A ∩ K|` and `|A ∩ L|`. -/
lemma card_inter_symmDiff_mod_two (A K L : Finset V) :
    ((A ∩ symmDiff K L).card % 2 = 1) ↔
      ((A ∩ K).card % 2 = 1 ∧ ¬ (A ∩ L).card % 2 = 1) ∨
        ((A ∩ L).card % 2 = 1 ∧ ¬ (A ∩ K).card % 2 = 1) := by
  set X := A ∩ K
  set Y := A ∩ L
  have hXY : A ∩ symmDiff K L = (X \ Y) ∪ (Y \ X) := by
    ext x
    simp only [X, Y, Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : (X \ Y) ∩ (Y \ X) = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    tauto
  have h1 := Finset.card_union_add_card_inter (X \ Y) (Y \ X)
  rw [hdisj, Finset.card_empty, add_zero] at h1
  have h2 := Finset.card_sdiff_add_card_inter X Y
  have h3 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm Y X] at h3
  rw [hXY]
  omega

theorem oddNbhd_symmDiff (K L : Finset V) :
    oddNbhd G (symmDiff K L) = symmDiff (oddNbhd G K) (oddNbhd G L) := by
  ext u
  rw [Finset.mem_symmDiff, mem_oddNbhd, mem_oddNbhd, mem_oddNbhd,
    card_inter_symmDiff_mod_two]

theorem oddNeighbourhood : OddNeighbourhood.{u} := by
  intro V _ _ G _
  exact ⟨mem_oddNbhd_iff_odd G, oddNbhd_empty G, oddNbhd_singleton G, oddNbhd_symmDiff G⟩

end

end QCertBench.OPENGRAPH
