import QCertBench.OPENGRAPH.Statement

/-!
# OPENGRAPH: patterns and open graphs (proofs)

Proofs of the claims `UnderlyingOpenGraph` (DK06's underlying open graph of a pattern) and
`OpenGraphPatterns` (`N_{I^c}` and `E_G` as pattern commands).
-/

namespace QCertBench.OPENGRAPH

open QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.PATTERN

noncomputable section

universe u

/-! ## Edges of command lists -/

section Edges

variable {Q : Type u} [DecidableEq Q]

omit [DecidableEq Q] in
theorem edgeOf_eq_some {c : Cmd Q} {e : Sym2 Q} :
    edgeOf c = some e ↔ ∃ (i j : Q) (h : i ≠ j), c = Cmd.E i j h ∧ s(i, j) = e := by
  cases c with
  | E i j h =>
    simp only [edgeOf, Option.some.injEq, Cmd.E.injEq]
    constructor
    · rintro rfl
      exact ⟨i, j, h, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨i', j', _, ⟨rfl, rfl⟩, rfl⟩
      rfl
  | N i => simp [edgeOf]
  | M i p α s t => simp [edgeOf]
  | X i s => simp [edgeOf]
  | Z i s => simp [edgeOf]

theorem mem_edgesIn {l : List (Cmd Q)} {e : Sym2 Q} :
    e ∈ edgesIn l ↔ ∃ (i j : Q) (h : i ≠ j), Cmd.E i j h ∈ l ∧ s(i, j) = e := by
  simp only [edgesIn, List.mem_toFinset, List.mem_filterMap, edgeOf_eq_some]
  constructor
  · rintro ⟨c, hc, i, j, h, rfl, he⟩
    exact ⟨i, j, h, hc, he⟩
  · rintro ⟨i, j, h, hc, he⟩
    exact ⟨_, hc, i, j, h, rfl, he⟩

theorem edgesIn_append (l l' : List (Cmd Q)) : edgesIn (l ++ l') = edgesIn l ∪ edgesIn l' := by
  simp [edgesIn, List.filterMap_append, List.toFinset_append]

theorem underlying_adj (P : Pattern Q) (a b : {x // x ∈ P.V}) :
    (underlying P).G.Adj a b ↔ a ≠ b ∧ s(a.1, b.1) ∈ edgesIn P.cmds :=
  Iff.rfl

theorem underlying_adj_iff (P : Pattern Q) (a b : {x // x ∈ P.V}) :
    (underlying P).G.Adj a b ↔
      ∃ h : a.1 ≠ b.1, Cmd.E a.1 b.1 h ∈ P.cmds ∨ Cmd.E b.1 a.1 h.symm ∈ P.cmds := by
  rw [underlying_adj, mem_edgesIn]
  constructor
  · rintro ⟨hab, i, j, h, hc, he⟩
    have hab' : a.1 ≠ b.1 := fun h' => hab (Subtype.ext h')
    refine ⟨hab', ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hc
    · exact Or.inr hc
  · rintro ⟨h, hc | hc⟩
    · exact ⟨fun h' => h (congrArg Subtype.val h'), a.1, b.1, h, hc, rfl⟩
    · exact ⟨fun h' => h (congrArg Subtype.val h'), b.1, a.1, h.symm, hc, Sym2.eq_swap⟩

theorem underlying_mem_I (P : Pattern Q) (a : {x // x ∈ P.V}) :
    a ∈ (underlying P).I ↔ a.1 ∈ P.I :=
  Finset.mem_subtype

theorem underlying_mem_O (P : Pattern Q) (a : {x // x ∈ P.V}) :
    a ∈ (underlying P).O ↔ a.1 ∈ P.O :=
  Finset.mem_subtype

theorem edgesIn_filter (l : List (Cmd Q)) :
    edgesIn (l.filter fun c => (edgeOf c).isSome) = edgesIn l := by
  ext e
  simp only [mem_edgesIn, List.mem_filter]
  constructor
  · rintro ⟨i, j, h, ⟨hc, _⟩, he⟩
    exact ⟨i, j, h, hc, he⟩
  · rintro ⟨i, j, h, hc, he⟩
    exact ⟨i, j, h, ⟨hc, rfl⟩, he⟩

theorem underlying_forget (P : Pattern Q) :
    underlying P = underlying (Pattern.mk P.V P.I P.O (P.cmds.filter fun c => (edgeOf c).isSome)) := by
  obtain ⟨V, I, O, cmds⟩ := P
  have he := edgesIn_filter cmds
  unfold underlying
  congr 1
  ext a b
  show (a ≠ b ∧ s(a.1, b.1) ∈ edgesIn cmds) ↔ (a ≠ b ∧ s(a.1, b.1) ∈ edgesIn _)
  rw [he]

theorem underlying_onSpace (P : Pattern Q) (hP : P.OnSpace) :
    (underlying P).I.map (Function.Embedding.subtype _) = P.I ∧
      (underlying P).O.map (Function.Embedding.subtype _) = P.O ∧
      ∀ (i j : Q) (h : i ≠ j), Cmd.E i j h ∈ P.cmds →
        ∃ (hi : i ∈ P.V) (hj : j ∈ P.V), (underlying P).G.Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  obtain ⟨hI, hO, hc⟩ := hP
  refine ⟨?_, ?_, fun i j h hmem => ?_⟩
  · show (P.I.subtype (· ∈ P.V)).map _ = P.I
    rw [Finset.subtype_map, Finset.filter_true_of_mem fun x hx => hI hx]
  · show (P.O.subtype (· ∈ P.V)).map _ = P.O
    rw [Finset.subtype_map, Finset.filter_true_of_mem fun x hx => hO hx]
  · have hq := hc _ hmem
    have hi : i ∈ P.V := hq (by simp [Cmd.qubits])
    have hj : j ∈ P.V := hq (by simp [Cmd.qubits])
    exact ⟨hi, hj, (underlying_adj_iff P ⟨i, hi⟩ ⟨j, hj⟩).mpr ⟨h, Or.inl hmem⟩⟩

theorem underlyingOpenGraph : UnderlyingOpenGraph.{u} := by
  intro Q _ P
  exact ⟨underlying_adj_iff P, fun a => ⟨underlying_mem_I P a, underlying_mem_O P a⟩,
    underlying_forget P, underlying_onSpace P⟩

end Edges

/-! ## An open graph as the beginning of a pattern -/

namespace OpenGraph

variable {V : Type u} [Fintype V] [DecidableEq V] (og : OpenGraph V) [DecidableRel og.G.Adj]

theorem mem_edgePairs (p : {p : V × V // p.1 ≠ p.2}) :
    p ∈ og.edgePairs ↔
      og.G.Adj p.1.1 p.1.2 ∧ Fintype.equivFin V p.1.1 < Fintype.equivFin V p.1.2 := by
  simp [edgePairs, Finset.mem_subtype]

/-- The edge `s(i, j)` of a pair. -/
abbrev pairEdge (p : {p : V × V // p.1 ≠ p.2}) : Sym2 V :=
  s(p.1.1, p.1.2)

theorem edgePairs_inj : ∀ p ∈ og.edgePairs, ∀ q ∈ og.edgePairs, pairEdge p = pairEdge q → p = q := by
  intro p hp q hq he
  rw [mem_edgePairs] at hp hq
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · exfalso
    rw [h1, h2] at hp
    exact lt_asymm hp.2 hq.2

theorem nodup_edgePairs_map : (og.edgePairs.map pairEdge).Nodup :=
  List.Nodup.map_on og.edgePairs_inj (Finset.nodup_toList _)

theorem mem_edgePairs_map (e : Sym2 V) : e ∈ og.edgePairs.map pairEdge ↔ e ∈ og.G.edgeFinset := by
  rw [List.mem_map, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (SimpleGraph.mem_edgeSet _).mpr ((og.mem_edgePairs p).mp hp).1
  · induction e using Sym2.ind with
    | h a b =>
      intro hab
      rw [SimpleGraph.mem_edgeSet] at hab
      have hne : a ≠ b := og.G.ne_of_adj hab
      have hne' : Fintype.equivFin V a ≠ Fintype.equivFin V b :=
        fun h => hne ((Fintype.equivFin V).injective h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact ⟨⟨(a, b), hne⟩, (og.mem_edgePairs _).mpr ⟨hab, hlt⟩, rfl⟩
      · exact ⟨⟨(b, a), hne.symm⟩, (og.mem_edgePairs _).mpr ⟨og.G.adj_symm hab, hlt⟩,
          Sym2.eq_swap⟩

theorem entCmds_filterMap : og.entCmds.filterMap edgeOf = og.edgePairs.map pairEdge := by
  simp only [entCmds, List.filterMap_map]
  show List.filterMap (some ∘ pairEdge) og.edgePairs = _
  rw [List.filterMap_eq_map]

theorem edgesIn_entCmds : edgesIn og.entCmds = og.G.edgeFinset := by
  ext e
  rw [edgesIn, og.entCmds_filterMap, List.mem_toFinset, og.mem_edgePairs_map]

theorem prod_cz_edgePairs : (og.edgePairs.map fun p => cz p.1.1 p.1.2).prod = czProd og.G := by
  have hs : og.G.edgeFinset = (og.edgePairs.map pairEdge).toFinset := by
    ext e
    rw [List.mem_toFinset, og.mem_edgePairs_map]
  have key : ∀ (s t : Finset (Sym2 V)), s = t →
      s.noncommProd czEdge (czEdge_pairwise s) = t.noncommProd czEdge (czEdge_pairwise t) := by
    rintro s t rfl
    rfl
  show _ = og.G.edgeFinset.noncommProd czEdge (czEdge_pairwise og.G.edgeFinset)
  rw [key _ _ hs, Finset.noncommProd_toFinset _ _ _ og.nodup_edgePairs_map, List.map_map]
  rfl

omit [DecidableRel og.G.Adj] in
theorem prepCmds_filterMap : og.prepCmds.filterMap Cmd.prepOf = og.Iᶜ.toList := by
  simp only [prepCmds, List.filterMap_map]
  show List.filterMap some og.Iᶜ.toList = _
  rw [List.filterMap_some]

omit [DecidableRel og.G.Adj] in
theorem edgesIn_prepCmds : edgesIn og.prepCmds = ∅ := by
  ext e
  simp only [mem_edgesIn, Finset.notMem_empty, iff_false]
  rintro ⟨i, j, h, hc, -⟩
  simp [prepCmds] at hc

theorem openGraphPatterns_aux (rest : List (Cmd V)) (hrest : edgesIn rest = ∅) :
    (∀ a b : {x // x ∈ (og.toPattern rest).V},
        (underlying (og.toPattern rest)).G.Adj a b ↔ og.G.Adj a.1 b.1) ∧
      ∀ a : {x // x ∈ (og.toPattern rest).V},
        (a ∈ (underlying (og.toPattern rest)).I ↔ a.1 ∈ og.I) ∧
        (a ∈ (underlying (og.toPattern rest)).O ↔ a.1 ∈ og.O) := by
  have hE : edgesIn (og.toPattern rest).cmds = og.G.edgeFinset := by
    show edgesIn (og.prepCmds ++ og.entCmds ++ rest) = _
    rw [edgesIn_append, edgesIn_append, og.edgesIn_prepCmds, og.edgesIn_entCmds, hrest,
      Finset.empty_union, Finset.union_empty]
  refine ⟨fun a b => ?_, fun a => ⟨underlying_mem_I _ a, underlying_mem_O _ a⟩⟩
  rw [underlying_adj, hE, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun h' => og.G.ne_of_adj h (congrArg Subtype.val h'), h⟩

end OpenGraph

theorem openGraphPatterns : OpenGraphPatterns.{u} := by
  intro V _ _ og _
  refine ⟨?_, ?_, og.edgesIn_entCmds, og.prod_cz_edgePairs, ?_, ?_, ?_,
    og.openGraphPatterns_aux⟩
  · intro c hc
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
    rfl
  · rw [og.entCmds_filterMap]
    exact og.nodup_edgePairs_map
  · intro c hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    rfl
  · rw [og.prepCmds_filterMap]
    exact Finset.nodup_toList _
  · rw [preparedIn, og.prepCmds_filterMap, Finset.toList_toFinset]

end

end QCertBench.OPENGRAPH
