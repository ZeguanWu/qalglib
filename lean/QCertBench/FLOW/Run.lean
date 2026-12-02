import QCertBench.FLOW.Bra

/-!
# FLOW: the run of DK06's pattern

* `run_prep_ent`: the run of `N_{I^c}` and `E_G` maps `ψ` to item OPENGRAPH's `E_G N_{I^c} ψ`;
* `run_blocks`: the factors of the qubits of the product order, in turn, measure them all with
  outcome `+` (DK06 p. 3, "Finally", assembled by induction along the order);
* `Bst_eq_flowMap`: the result is `U_{G,I,O,α⃗} ψ`;
* `branchMap_flowPattern`: hence every branch map is `U`.
-/

namespace QCertBench.FLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM
  QCertBench.GRAPHSTATE QCertBench.PAULI QCertBench.CIRCUIT

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The preparations `N_{I^c}` -/

omit [Fintype V] in
lemma subset_liveAfter_N : ∀ (ns : List V) (S : Finset V), S ⊆ liveAfter (ns.map Cmd.N) S
  | [], _ => subset_rfl
  | a :: ns, S => (Finset.subset_insert a S).trans (subset_liveAfter_N ns (insert a S))

omit [Fintype V] in
/-- The preparations in coordinates: `(q ⊗ |+⟩^{ns})(z) = 2^{-|ns|/2} q(z|_S)`. -/
lemma run_Ns_apply (σ : V → Fin 2) : ∀ (ns : List V) (S : Finset V) (v : Reg S),
    (∀ a ∈ ns, a ∉ S) → ns.Nodup →
    ∀ z : VQubits {a // a ∈ liveAfter (ns.map Cmd.N) S},
      run σ (ns.map Cmd.N) S v z =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ ns.length * v fun a => z ⟨a.1, subset_liveAfter_N ns S a.2⟩
  | [], S, v, _, _, z => by
    simp only [List.length_nil, pow_zero, one_mul]
    rfl
  | a :: ns, S, v, hS, hnd, z => by
    have ha : a ∉ S := hS a List.mem_cons_self
    have hS' : ∀ b ∈ ns, b ∉ insert a S := by
      intro b hb
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => (List.nodup_cons.1 hnd).1 (h ▸ hb), hS b (List.mem_cons_of_mem _ hb)⟩
    show run σ (Cmd.N a :: ns.map Cmd.N) S v z = _
    rw [run_cons_apply]
    erw [run_Ns_apply σ ns (insert a S) _ hS' (List.nodup_cons.1 hnd).2 z]
    rw [step_N_apply σ ha, List.length_cons, pow_succ]
    beta_reduce
    ring

/-! ### The entangling commands `E_G` -/

/-- The signs of a list of `E` commands, on a register that holds every vertex. -/
def signv (L : Finset V) (hL : ∀ a, a ∈ L) (es : List {p : V × V // p.1 ≠ p.2}) (v : Reg L) :
    Reg L :=
  WithLp.toLp 2 fun z => (es.map fun p => czSign p.1.1 p.1.2 fun a => z ⟨a, hL a⟩).prod * v z

omit [Fintype V] [DecidableEq V] in
lemma signv_nil (L : Finset V) (hL : ∀ a, a ∈ L) (v : Reg L) : signv L hL [] v = v := by
  ext z
  simp [signv]

omit [Fintype V] in
lemma run_Es (σ : V → Fin 2) (L : Finset V) (hL : ∀ a, a ∈ L) :
    ∀ (es : List {p : V × V // p.1 ≠ p.2}) (v : Reg L),
      run σ (es.map fun p => Cmd.E p.1.1 p.1.2 p.2) L v =
        castReg L (liveAfter (es.map fun p => Cmd.E p.1.1 p.1.2 p.2) L) (signv L hL es v)
  | [], v => by
    show v = castReg L L (signv L hL [] v)
    rw [signv_nil, castReg_self]
  | p :: es, v => by
    show run σ (Cmd.E p.1.1 p.1.2 p.2 :: es.map fun p => Cmd.E p.1.1 p.1.2 p.2) L v = _
    rw [run_cons_apply]
    have hstep : step σ (Cmd.E p.1.1 p.1.2 p.2) L v = signv L hL [p] v := by
      ext z
      rw [step_E_apply σ p.2 (hL _) (hL _)]
      simp [signv, czSign]
    have hcomp : signv L hL es (signv L hL [p] v) = signv L hL (p :: es) v := by
      ext z
      simp only [signv, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        PiLp.toLp_apply]
      ring
    erw [hstep, run_Es σ L hL es, hcomp]
    rfl

/-- A product of diagonal matrices along a list. -/
lemma list_prod_diagonal {ι : Type*} (d : ι → VQubits V → ℂ) :
    ∀ l : List ι, (l.map fun p => Matrix.diagonal (d p)).prod =
      Matrix.diagonal fun x => (l.map fun p => d p x).prod
  | [] => by simp
  | p :: l => by
    rw [List.map_cons, List.prod_cons, list_prod_diagonal d l, Matrix.diagonal_mul_diagonal]
    simp

/-- The signs of `E_G` in OPENGRAPH's command order are those of GRAPHSTATE's `czProd`. -/
lemma prod_czSign_edgePairs (og : OpenGraph V) [DecidableRel og.G.Adj] (x : VQubits V) :
    (og.edgePairs.map fun p => czSign p.1.1 p.1.2 x).prod =
      ∏ e ∈ og.G.edgeFinset, edgeSign e x := by
  have h := congrArg (fun M => M x x) og.prod_cz_edgePairs
  simp only [cz_eq_diag] at h
  rw [list_prod_diagonal, czProd_eq_diag, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h
  exact h

/-! ### `E_G N_{I^c}` -/

omit [Fintype V] in
lemma liveAfter_Es : ∀ (es : List {p : V × V // p.1 ≠ p.2}) (L : Finset V),
    liveAfter (es.map fun p => Cmd.E p.1.1 p.1.2 p.2) L = L
  | [], _ => rfl
  | _ :: es, L => liveAfter_Es es L

lemma liveAfter_prep (og : OpenGraph V) :
    liveAfter og.prepCmds og.I = og.I ∪ og.Iᶜ.toList.toFinset :=
  (fitsAll_map_N og.Iᶜ.toList og.I (Finset.nodup_toList _) fun a ha => by simpa using ha).2

lemma mem_liveAfter_prep (og : OpenGraph V) (a : V) : a ∈ liveAfter og.prepCmds og.I := by
  rw [liveAfter_prep, Finset.mem_union, List.mem_toFinset, Finset.mem_toList, Finset.mem_compl]
  exact em _

lemma univ_eq_liveAfter_prep_ent (og : OpenGraph V) [DecidableRel og.G.Adj] :
    (Finset.univ : Finset V) = liveAfter (og.prepCmds ++ og.entCmds) og.I := by
  rw [liveAfter_append]
  erw [liveAfter_Es]
  ext a
  simp [mem_liveAfter_prep og a]

/-- **`N_{I^c}` then `E_G`**: the run maps `ψ` to item OPENGRAPH's `E_G N_{I^c} ψ`, on the register
of all the vertices. -/
lemma run_prep_ent (og : OpenGraph V) [DecidableRel og.G.Adj] (α : V → ℝ) (σ : V → Fin 2)
    (ψ : Reg og.I) :
    run σ (og.prepCmds ++ og.entCmds) og.I ψ =
      castReg Finset.univ (liveAfter (og.prepCmds ++ og.entCmds) og.I)
        (Bst α Finset.univ (entPrep og ψ)) := by
  have hL := mem_liveAfter_prep og
  have hA : liveAfter og.entCmds (liveAfter og.prepCmds og.I) =
      liveAfter (og.prepCmds ++ og.entCmds) og.I := (liveAfter_append _ _ _).symm
  have hB : liveAfter og.prepCmds og.I =
      liveAfter (og.edgePairs.map fun p => Cmd.E p.1.1 p.1.2 p.2) (liveAfter og.prepCmds og.I) :=
    (liveAfter_Es _ _).symm
  rw [run_append]
  erw [run_Es σ _ hL og.edgePairs]
  ext y
  erw [castReg_apply hA, castReg_apply hB, castReg_apply (univ_eq_liveAfter_prep_ent og)]
  rw [Bst_univ_apply]
  simp only [signv, PiLp.toLp_apply]
  erw [run_Ns_apply σ og.Iᶜ.toList og.I ψ (fun a ha => by simpa using ha) (Finset.nodup_toList _)]
  rw [entPrep, czProd_eq_diag, VLocal.vact_diagonal_apply, prepPlus_apply,
    prod_czSign_edgePairs, Finset.length_toList]

/-! ### The factors of the qubits -/

lemma liveAfter_qubitCmds (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V) (α : V → ℝ)
    (S : Finset V) (i : V) : liveAfter (qubitCmds og f α i) S = S.erase i := by
  show liveAfter (((og.G.neighborFinset (f i)).erase i).toList.map (fun k => Cmd.Z k (Signal.out i))
    ++ [Cmd.X (f i) (Signal.out i)]) (S.erase i) = S.erase i
  rw [liveAfter_append, liveAfter_Zs]

lemma liveAfter_blocks (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V) (α : V → ℝ) :
    ∀ (l : List V) (S : Finset V), liveAfter (l.flatMap (qubitCmds og f α)) S = S \ l.toFinset
  | [], S => by simp
  | i :: l, S => by
    rw [List.flatMap_cons, liveAfter_append, liveAfter_qubitCmds, liveAfter_blocks og f α l]
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
      List.mem_toFinset]
    tauto

lemma castReg_Bst (α : V → ℝ) {S T : Finset V} (h : S = T) (w : VState V) :
    castReg S T (Bst α S w) = Bst α T w := by
  subst h
  exact castReg_self _ _

/-- **The run of the factors along the order** (DK06 p. 3, "Finally"): from the state with the
qubits of `pre` measured, the factors of the qubits of `post` measure them all with outcome `+`. -/
theorem run_blocks (og : OpenGraph V) [DecidableRel og.G.Adj] {f : V → V} {gt : V → V → Prop}
    {ord : List V} (α : V → ℝ) (σ : V → Fin 2) (hflow : IsFlow og f gt)
    (hord : IsMeasOrder og gt ord) (ψ : Reg og.I) :
    ∀ (post pre : List V) (S : Finset V), pre ++ post = ord → S = Finset.univ \ pre.toFinset →
      run σ (post.flatMap (qubitCmds og f α)) S (Bst α S (entPrep og ψ)) =
        castReg (Finset.univ \ ord.toFinset) (liveAfter (post.flatMap (qubitCmds og f α)) S)
          (Bst α (Finset.univ \ ord.toFinset) (entPrep og ψ))
  | [], pre, S, h, hS => by
    rw [List.append_nil] at h
    subst h
    subst hS
    exact (castReg_self _ _).symm
  | i :: post, pre, S, h, hS => by
    obtain ⟨hnd, hmem, hpw⟩ := hord
    have hnd' : (pre ++ i :: post).Nodup := h ▸ hnd
    have hpw' : (pre ++ i :: post).Pairwise fun a b => ¬ gt a b := h ▸ hpw
    have hiord : i ∈ ord := h ▸ List.mem_append_right pre List.mem_cons_self
    have hiO : i ∉ og.O := (hmem i).1 hiord
    obtain ⟨hfI, hadj, hF1, hF2⟩ := hflow.2 i hiO
    have hipre : i ∉ pre := fun hp =>
      (List.disjoint_of_nodup_append hnd') hp List.mem_cons_self
    have hbefore : ∀ a ∈ pre, ¬ gt a i := fun a ha =>
      (List.pairwise_append.1 hpw').2.2 a ha i List.mem_cons_self
    have hlive : ∀ a, gt a i → a ∈ S.erase i := by
      intro a ha
      rw [Finset.mem_erase, hS]
      refine ⟨fun hai => ?_, ?_⟩
      · subst hai
        exact hflow.1.irrefl a ha
      · simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and]
        exact fun hap => hbefore a hap ha
    have hi : i ∈ S := by
      rw [hS]
      simpa using hipre
    have hk : ∀ k ∈ (og.G.neighborFinset (f i)).erase i, k ∈ S.erase i := by
      intro k hk
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hk
      exact hlive k (hF2 k hk.2 hk.1)
    have hS' : S.erase i = Finset.univ \ (pre ++ [i]).toFinset := by
      rw [hS]
      ext a
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_append, List.mem_singleton]
      tauto
    have hT : Finset.univ \ ord.toFinset =
        liveAfter (post.flatMap (qubitCmds og f α)) (S.erase i) := by
      rw [liveAfter_blocks, hS', ← h]
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_append,
        List.mem_cons]
      tauto
    have hQ : S.erase i = liveAfter (qubitCmds og f α i) S := (liveAfter_qubitCmds og f α S i).symm
    rw [List.flatMap_cons, run_append,
      run_qubitCmds_Bst og f α σ hi (hlive _ hF1) hk hadj _ (entPrep_stab og hfI ψ),
      run_castReg σ _ hQ,
      run_blocks og α σ hflow ⟨hnd, hmem, hpw⟩ ψ post (pre ++ [i]) (S.erase i)
        (by rw [List.append_assoc, List.singleton_append, h]) hS',
      castReg_castReg hT (by rw [hQ]),
      castReg_castReg (hT.trans (by rw [hQ])) (liveAfter_append _ _ _).symm]

/-! ### The branch maps -/

/-- With every non-output measured, the state is `U_{G,I,O,α⃗} ψ`. -/
lemma Bst_eq_flowMap (og : OpenGraph V) [DecidableRel og.G.Adj] (α : V → ℝ) (ψ : Reg og.I) :
    Bst α og.O (entPrep og ψ) = flowMap og α ψ := by
  ext y
  rw [Bst_apply, flowMap, braR_apply, ← Finset.sum_filter]
  let join : VQubits {a // a ∉ og.O} → VQubits V := fun y' a =>
    if h : a ∈ og.O then y ⟨a, h⟩ else y' ⟨a, h⟩
  have hjoin : ∀ y' : VQubits {a // a ∉ og.O},
      (fun a => (Sum.elim y y') ((splitEquiv og.O).symm a)) = join y' := by
    intro y'
    funext a
    by_cases ha : a ∈ og.O
    · simp [join, ha, splitEquiv, Equiv.sumCompl_symm_apply_of_pos ha]
    · simp [join, ha, splitEquiv, Equiv.sumCompl_symm_apply_of_neg ha]
  refine Finset.sum_bij' (fun z _ => fun a : {a // a ∉ og.O} => z a.1) (fun y' _ => join y')
    (fun _ _ => Finset.mem_univ _) (fun y' _ => ?_) (fun z hz => ?_) (fun y' _ => ?_)
    (fun z hz => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro a
    simp [join, a.2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext a
    by_cases ha : a ∈ og.O
    · simp [join, ha, ← hz ⟨a, ha⟩]
    · simp [join, ha]
  · funext a
    simp [join, a.2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hz' : join (fun a : {a // a ∉ og.O} => z a.1) = z := by
      funext a
      by_cases ha : a ∈ og.O
      · simp [join, ha, ← hz ⟨a, ha⟩]
      · simp [join, ha]
    rw [prodState_apply, relabel_apply, hjoin, hz', Complex.star_def, map_prod,
      Finset.prod_subtype og.Oᶜ (fun a => Finset.mem_compl)
        (fun a => starRingEnd ℂ (ketPM (α a) 0 ![z a]))]

end

end QCertBench.FLOW
