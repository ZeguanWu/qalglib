import QCertBench.LATTICEUNIV.Final

/-!
# LATTICEUNIV: a layer of `σ_y` measurements on an independent set

* `foldl_lc_adj`: local complementation at the vertices of a list `l` that are pairwise non-adjacent, one after
  another, leaves two vertices `u ≠ v` outside `l` adjacent iff they were adjacent, exclusive or, an odd number of
  vertices of `l` are adjacent to both. (Local complementation at `s` toggles only pairs inside `N_s`, and does not
  change the neighbourhood of another vertex of `l`.)
* `finalG` of `σ_z` steps is the graph itself, and of `σ_y` steps the fold of local complementation.
* `pauliLOCC_of_run`: a list of steps whose measured qubits are exactly those outside `e(Fin n)`, and whose final graph
  is `H` on `e(Fin n)`, transforms `|G⟩` into `|H⟩` on `e(Fin n)` with `|0⟩` elsewhere.
-/

namespace QCertBench.LATTICEUNIV

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.UNIVRESOURCE
  QCertBench.LOCALCOMP

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Lists of steps -/

/-- `σ_y` at each qubit of the list. -/
def ySteps (l : List V) : List (Kind × V) := l.map fun a => (.y, a)

/-- `σ_z` at each qubit of the list. -/
def zSteps (l : List V) : List (Kind × V) := l.map fun a => (.z, a)

omit [Fintype V] [DecidableEq V] in
lemma finalG_append (G : SimpleGraph V) :
    ∀ L₁ L₂ : List (Kind × V), finalG G (L₁ ++ L₂) = finalG (finalG G L₁) L₂
  | [], _ => rfl
  | (.y, a) :: L₁, L₂ => finalG_append (localComp G a) L₁ L₂
  | (.z, _) :: L₁, L₂ => finalG_append G L₁ L₂

omit [Fintype V] [DecidableEq V] in
lemma finalG_zSteps (G : SimpleGraph V) : ∀ l : List V, finalG G (zSteps l) = G
  | [] => rfl
  | _ :: l => finalG_zSteps G l

omit [Fintype V] [DecidableEq V] in
lemma finalG_ySteps (G : SimpleGraph V) : ∀ l : List V, finalG G (ySteps l) = l.foldl localComp G
  | [] => rfl
  | a :: l => finalG_ySteps (localComp G a) l

omit [Fintype V] [DecidableEq V] in
lemma map_snd_ySteps (l : List V) : (ySteps l).map Prod.snd = l := by
  simp [ySteps, Function.comp_def]

omit [Fintype V] [DecidableEq V] in
lemma map_snd_zSteps (l : List V) : (zSteps l).map Prod.snd = l := by
  simp [zSteps, Function.comp_def]

omit [Fintype V] [DecidableEq V] in
lemma length_ySteps (l : List V) : (ySteps l).length = l.length := by simp [ySteps]

omit [Fintype V] [DecidableEq V] in
lemma length_zSteps (l : List V) : (zSteps l).length = l.length := by simp [zSteps]

/-! ## The layer lemma -/

omit [Fintype V] in
/-- **A layer of local complementations on an independent set**: for `u ≠ v` outside `l`, adjacency after the layer
is adjacency before, exclusive or, an odd number of vertices of `l` adjacent to both. -/
theorem foldl_lc_adj : ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V), l.Nodup → (∀ s ∈ l, ∀ t ∈ l, ¬ G.Adj s t) →
    ∀ u v, u ∉ l → v ∉ l → u ≠ v →
      ((l.foldl localComp G).Adj u v ↔
        Xor (G.Adj u v) (Odd (l.countP fun s => decide (G.Adj s u ∧ G.Adj s v))))
  | G, _, [], _, _, u, v, _, _, _ => by
      simp only [List.foldl_nil, List.countP_nil]
      unfold Xor
      simp
  | G, _, s :: l, hnd, hind, u, v, hu, hv, huv => by
      rw [List.foldl_cons]
      have hu' : u ∉ l := fun h => hu (List.mem_cons_of_mem _ h)
      have hv' : v ∉ l := fun h => hv (List.mem_cons_of_mem _ h)
      have hind' : ∀ a ∈ l, ∀ b ∈ l, ¬ (localComp G s).Adj a b := by
        intro a ha b hb h
        rw [localComp_adj] at h
        rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact hind s List.mem_cons_self a (List.mem_cons_of_mem _ ha) h1
        · exact hind a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) h2
      rw [foldl_lc_adj (localComp G s) l (List.nodup_cons.1 hnd).2 hind' u v hu' hv' huv]
      have hcount : (l.countP fun t => decide ((localComp G s).Adj t u ∧ (localComp G s).Adj t v)) =
          l.countP fun t => decide (G.Adj t u ∧ G.Adj t v) := by
        refine List.countP_congr fun t ht => ?_
        have hst : ¬ G.Adj s t := hind s List.mem_cons_self t (List.mem_cons_of_mem _ ht)
        simp only [decide_eq_true_eq]
        rw [localComp_adj_of_not G s (fun h => hst h.1), localComp_adj_of_not G s (fun h => hst h.1)]
      have hG' : (localComp G s).Adj u v ↔ Xor (G.Adj u v) (G.Adj s u ∧ G.Adj s v) := by
        by_cases h : G.Adj s u ∧ G.Adj s v
        · rw [localComp_adj_of_mem G s h.1 h.2]
          unfold Xor
          simp only [ne_eq, huv, not_false_eq_true, true_and, h]
          tauto
        · rw [localComp_adj_of_not G s h]
          unfold Xor
          tauto
      rw [hcount, hG', List.countP_cons]
      set n := l.countP fun t => decide (G.Adj t u ∧ G.Adj t v)
      by_cases hp : G.Adj s u ∧ G.Adj s v
      · have h1 : (if decide (G.Adj s u ∧ G.Adj s v) = true then 1 else 0) = 1 := by simp [hp]
        rw [h1, Nat.odd_add_one]
        unfold Xor
        tauto
      · have h0 : (if decide (G.Adj s u ∧ G.Adj s v) = true then 1 else 0) = 0 := by simp [hp]
        rw [h0, add_zero]
        unfold Xor
        tauto

/-! ## From a run to a protocol -/

/-- **A run that measures exactly the qubits outside `e(Fin n)` and leaves `H` on them** transforms `|G⟩` into
`|H⟩` on `e(Fin n)` and `|0⟩` elsewhere, by `σ_y`/`σ_z` measurements and local unitaries, in depth at most
`|L| (N + 2)`. -/
theorem pauliLOCC_of_run {n N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (L : List (Kind × Fin N))
    (e : Fin n ↪ Fin N) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hnd : (L.map Prod.snd).Nodup)
    (hsites : ∀ j, j ∈ L.map Prod.snd ↔ ∀ i, e i ≠ j)
    (hG : ∀ i i', (finalG G L).Adj (e i) (e i') ↔ H.Adj i i') :
    ∃ P : Protocol (Fin N), P.Valid ∧ IsPauliYZ P ∧ P.Ends (graphState G) (pad e (graphState H)) ∧
      pdepth P ≤ L.length * (N + 2) := by
  have hE := ends_run G L ∅ hnd (fun _ _ => Finset.notMem_empty _)
  rw [zstate_empty] at hE
  obtain ⟨c, hc⟩ := zstate_pad (finalG G L) (∅ ∪ (L.map Prod.snd).toFinset) e H
    (fun j => by rw [Finset.empty_union, List.mem_toFinset]; exact hsites j) hG
  rw [hc] at hE
  refine ⟨run G L, valid_run G L, pauli_run G L, ends_of_smul _ _ _ c hE, ?_⟩
  have := depth_run G L
  rwa [Fintype.card_fin] at this

end

end QCertBench.LATTICEUNIV
