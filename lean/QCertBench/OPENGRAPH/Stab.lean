import QCertBench.OPENGRAPH.Prep
import QCertBench.GRAPHSTATE.Main

/-!
# OPENGRAPH: BKMP07 Eq. (1) (proof)

`K_i E_G N_{I^c} ψ = E_G N_{I^c} ψ` for every non-input `i`, by induction over the edges, as item
`GRAPHSTATE` proves `K_a |G⟩ = |G⟩` (HDERVB06's proof of Proposition 2). For no edges, `K_i = X_i`,
which fixes the `|+⟩` of the non-input `i` (`vPauli_prepPlus`). Adding an edge `{u, v}` multiplies
`E_G` by `U_uv` (GRAPHSTATE's `czProd_toggle`) and conjugates every `K_c` by `U_uv`
(`cz_conj_corrOp_toggle`, HDERVB06 Eqs. (25)–(26)). This is the route of BKMP07's references [5, 13],
which BKMP07 recalls without proof.
-/

namespace QCertBench.OPENGRAPH

open Matrix QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem corrOp_entPrep_aux (I : Finset V) (k : ℕ) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    G.edgeFinset.card = k → ∀ i : V, i ∉ I → ∀ ψ : VState {a // a ∈ I},
      vact (corrOp G i) (vact (czProd G) (prepPlus I ψ)) = vact (czProd G) (prepPlus I ψ) := by
  induction k with
  | zero =>
    intro G _ hk i hi ψ
    have hE : G.edgeFinset = ∅ := Finset.card_eq_zero.1 hk
    rw [czProd_of_edgeFinset_empty G hE, vact_one_apply, corrOp]
    refine vPauli_prepPlus I (fun c => ?_) ψ
    by_cases hci : c = i
    · subst hci
      exact Or.inr ⟨corrLabel_self G c, hi⟩
    · have hn : ¬ G.Adj i c := by
        intro hadj
        have hm : s(i, c) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
        rw [hE] at hm
        exact absurd hm (Finset.notMem_empty _)
      exact Or.inl (by rw [corrLabel_of_ne' G hci, ite_eq_right hn])
  | succ k ih =>
    intro G _ hk i hi ψ
    obtain ⟨e, he⟩ : G.edgeFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨u, v, huv⟩ : ∃ u v, s(u, v) ∈ G.edgeFinset := by
      induction e using Sym2.ind with
      | h u v => exact ⟨u, v, he⟩
    have hadj : G.Adj u v := (SimpleGraph.mem_edgeSet G).1 (SimpleGraph.mem_edgeFinset.1 huv)
    have hne : u ≠ v := G.ne_of_adj hadj
    let G' := G.deleteEdges {s(u, v)}
    let _ : DecidableRel G'.Adj := Classical.decRel _
    have hG'set : G'.edgeSet = G.edgeSet \ {s(u, v)} := SimpleGraph.edgeSet_deleteEdges _
    have hG : G.edgeSet = symmDiff G'.edgeSet {s(u, v)} := by
      rw [hG'set]
      ext f
      simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hf
        by_cases hfe : f = s(u, v)
        · exact Or.inr ⟨hfe, fun h => h.2 hfe⟩
        · exact Or.inl ⟨⟨hf, hfe⟩, hfe⟩
      · rintro (⟨⟨hf, -⟩, -⟩ | ⟨rfl, -⟩)
        · exact hf
        · exact (SimpleGraph.mem_edgeSet G).2 hadj
    have hcard : G'.edgeFinset.card = k := by
      have hfin : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by
        ext f
        rw [SimpleGraph.mem_edgeFinset, hG'set, Finset.mem_erase, SimpleGraph.mem_edgeFinset]
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      rw [hfin, Finset.card_erase_of_mem huv, hk, Nat.add_sub_cancel]
    have hprod : czProd G = cz u v * czProd G' := czProd_toggle G' G hne hG
    have hconj := cz_conj_corrOp_toggle G' G hne hG i
    rw [← hconj, hprod]
    simp only [vact_mul_apply]
    rw [← vact_mul_apply (cz u v)ᴴ (cz u v), cz_conjTranspose, cz_mul_self, vact_one_apply,
      ih G' hcard i hi ψ]

/-- **BKMP07 Eq. (1)**: `K_i E_G N_{I^c} ψ = E_G N_{I^c} ψ` for every non-input `i`. -/
theorem corrOp_entPrep (og : OpenGraph V) [DecidableRel og.G.Adj] (i : V) (hi : i ∉ og.I)
    (ψ : VState {a // a ∈ og.I}) : vact (corrOp og.G i) (entPrep og ψ) = entPrep og ψ :=
  corrOp_entPrep_aux og.I _ og.G rfl i hi ψ

theorem stabilizerEq1 : StabilizerEq1.{u} :=
  ⟨fun _ _ _ og _ i hi ψ => corrOp_entPrep og i hi ψ, eq1_fails_on_input⟩

end

end QCertBench.OPENGRAPH
