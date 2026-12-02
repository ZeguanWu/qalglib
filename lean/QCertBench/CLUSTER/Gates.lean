import QCertBench.CLUSTER.Lattice
import QCertBench.GRAPHSTATE.Main
import QCertBench.VREG.Main

/-!
# CLUSTER: the entangling transformation and its conjugations

* `Entangler` (RBB03 Eqs. (5)–(6)): GRAPHSTATE's `U_ab` is RBB03's `S^{ab}`
  `= ½(1 + σ_z^{(a)} + σ_z^{(b)} - σ_z^{(a)} σ_z^{(b)})` (all four operators are diagonal), it gives
  `|1⟩_a|1⟩_b` the phase `e^{iπ}`, the `S^{ab}` commute, and `S^{(C)}` of Eq. (5) is GRAPHSTATE's
  edge product of the cluster's graph: both are diagonal, with the product of the signs of the
  pairs of Eq. (5), resp. of the edges, and the pairs are in bijection with the edges
  (`QCertBench.CLUSTER.Lattice`).
* `Conjugations` (Eqs. (8)–(10)): `σ_x^{(a)}` and `σ_x^{(b)}` pick up `σ_z` on the other qubit,
  other `σ_x^{(c)}` and every `σ_z^{(c)}` are unchanged. For (8)–(9) these are GRAPHSTATE's
  Eqs. (25)–(26) and "`K_c` commutes with `U_ab`" for the empty graph, whose `K_c` is `σ_x^{(c)}`;
  (10) holds because `U_ab` and `σ_z^{(c)}` are diagonal.
* **Eq. (11)** for any graph: `(∏_E U_ab) σ_x^{(a)} (∏_E U_ab)† = K_a`, by induction over the
  edges (RBB03: "from (8), (9) and (10) it follows"): adding one edge conjugates the operator by
  one more `U`, which is GRAPHSTATE's `cz_conj_corrOp_toggle`.
-/

namespace QCertBench.CLUSTER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## `S^{ab}` (Eq. (6)) -/

/-- **RBB03 Eq. (6)**: `S^{ab} = ½(1 + σ_z^{(a)} + σ_z^{(b)} - σ_z^{(a)} σ_z^{(b)})`. -/
theorem cz_eq_eq6 (a b : V) :
    cz a b = (1 / 2 : ℂ) • (1 + onSite a pauliZMat + onSite b pauliZMat -
      onSite a pauliZMat * onSite b pauliZMat) := by
  rw [VLocal.onSite_Z a, VLocal.onSite_Z b, diagonal_mul_diagonal, ← diagonal_one, diagonal_add,
    diagonal_add, diagonal_sub, ← diagonal_smul, cz]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases ha : x a = 1 <;> by_cases hb : x b = 1 <;> simp [ha, hb] <;> norm_num

/-- **`|1⟩_a|1⟩_b` acquires the phase `π`** under `S^{ab}`, the other basis states none. -/
theorem cz_vket (a b : V) (x : VQubits V) :
    vact (cz a b) (vket x) =
      (if x a = 1 ∧ x b = 1 then Complex.exp ((Real.pi : ℂ) * Complex.I) else 1) • vket x := by
  rw [Complex.exp_pi_mul_I, cz]
  ext y
  rw [VLocal.vact_diagonal_apply, PiLp.smul_apply, smul_eq_mul, vket_apply]
  by_cases hy : y = x
  · subst hy
    rfl
  · simp [hy]

/-! ## `S^{(C)}` (Eq. (5)) -/

/-- The product of the `S^{ab}` over any set of pairs is the diagonal of the product of the
signs. -/
lemma noncommProd_cz_eq_diag (s : Finset (V × V)) :
    s.noncommProd (fun p => cz p.1 p.2) (cz_pairs_pairwise s) =
      Matrix.diagonal fun x => ∏ p ∈ s, czSign p.1 p.2 x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp only [Finset.prod_empty]
    exact Matrix.diagonal_one.symm
  | insert p s hp ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hp, ih, cz_eq_diag,
      Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun x =>
      (Finset.prod_insert (f := fun q => czSign q.1 q.2 x) hp).symm)

variable {d : ℕ} (C : Finset (Site d))

/-- **`S^{(C)}` of Eq. (5) is GRAPHSTATE's `∏_{E_C} U_ab`** of the cluster's graph. -/
theorem entangler_eq_czProd : entangler C = czProd (clusterGraph C) := by
  rw [entangler, noncommProd_cz_eq_diag, czProd_eq_diag, ← image_latticePairs C]
  congr 1
  funext x
  rw [Finset.prod_image (latticePairs_injOn C)]
  rfl

/-- **`S^{(C)} |+⟩_C = |φ⟩_C`.** -/
theorem entangler_plus : vact (entangler C) (prodState fun _ => plus) = clusterState C := by
  rw [entangler_eq_czProd]
  rfl

/-- **The claim `Entangler`.** -/
theorem entangler_claim : Entangler.{u} :=
  ⟨fun _ _ _ a b _ => ⟨cz_eq_eq6 a b, cz_vket a b⟩, fun _ C =>
    ⟨fun p _ q _ => czEdge_commute s(p.1, p.2) s(q.1, q.2), entangler_eq_czProd C,
      entangler_plus C⟩⟩

/-! ## Eqs. (8)–(10) -/

/-- The empty graph's `K_c` is `σ_x^{(c)}`. -/
lemma corrOp_bot (c : V) : corrOp (⊥ : SimpleGraph V) c = onSite c pauliXMat := by
  rw [corrOp_eq_source]
  have : (⊥ : SimpleGraph V).neighborFinset c = ∅ := by
    ext b
    simp
  rw [this, onSet_empty, mul_one]

/-- **RBB03 Eq. (8), first line**: `S^{ab} σ_x^{(a)} S^{ab†} = σ_x^{(a)} σ_z^{(b)}`. -/
theorem cz_conj_X_left {a b : V} (hab : a ≠ b) :
    cz a b * onSite a pauliXMat * (cz a b)ᴴ = onSite a pauliXMat * onSite b pauliZMat := by
  rw [← corrOp_bot, cz_conj_corrOp_left _ hab, corrOp_bot]
  exact (onSite_commute (Ne.symm hab) _ _).eq

/-- **RBB03 Eq. (8), second line**: `S^{ab} σ_x^{(b)} S^{ab†} = σ_z^{(a)} σ_x^{(b)}`. -/
theorem cz_conj_X_right {a b : V} (hab : a ≠ b) :
    cz a b * onSite b pauliXMat * (cz a b)ᴴ = onSite a pauliZMat * onSite b pauliXMat := by
  rw [← corrOp_bot, cz_conj_corrOp_right _ hab, corrOp_bot]

/-- **RBB03 Eq. (9)**: `S^{ab} σ_x^{(c)} S^{ab†} = σ_x^{(c)}` for `c ∉ {a, b}`. -/
theorem cz_conj_X_other {a b c : V} (hca : c ≠ a) (hcb : c ≠ b) :
    cz a b * onSite c pauliXMat * (cz a b)ᴴ = onSite c pauliXMat := by
  rw [← corrOp_bot, cz_conj_corrOp_other _ hca hcb]

/-- **RBB03 Eq. (10)**: `S^{ab} σ_z^{(c)} S^{ab†} = σ_z^{(c)}` (both are diagonal). -/
theorem cz_conj_Z (a b c : V) :
    cz a b * onSite c pauliZMat * (cz a b)ᴴ = onSite c pauliZMat := by
  have hcomm : cz a b * onSite c pauliZMat = onSite c pauliZMat * cz a b := by
    rw [VLocal.onSite_Z, cz, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun x => mul_comm _ _)
  rw [hcomm, cz_conjTranspose, mul_assoc, cz_mul_self, mul_one]

/-- **The claim `Conjugations`** (Eqs. (8)–(10)). -/
theorem conjugations_claim : Conjugations.{u} := fun _ _ _ _ _ hab =>
  ⟨cz_conj_X_left hab, cz_conj_X_right hab, fun _ hca hcb => cz_conj_X_other hca hcb,
    fun c => cz_conj_Z _ _ c⟩

/-! ## Eq. (11) for any graph -/

/-- **RBB03 Eq. (11)** for any graph, by induction over the number of edges:
`(∏_E U_ab) σ_x^{(a)} (∏_E U_ab)† = K_a`. -/
theorem czProd_conj_X_aux (k : ℕ) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    G.edgeFinset.card = k → ∀ a : V,
      czProd G * onSite a pauliXMat * (czProd G)ᴴ = corrOp G a := by
  induction k with
  | zero =>
    intro G _ hk a
    have hE : G.edgeFinset = ∅ := Finset.card_eq_zero.1 hk
    have hN : G.neighborFinset a = ∅ := by
      ext c
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      intro hadj
      have hm : s(a, c) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
      rw [hE] at hm
      exact absurd hm (Finset.notMem_empty _)
    rw [czProd_of_edgeFinset_empty G hE, conjTranspose_one, one_mul, mul_one, corrOp_eq_source,
      hN, onSet_empty, mul_one]
  | succ k ih =>
    intro G _ hk a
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
    rw [czProd_toggle G' G hne hG, conjTranspose_mul,
      show cz u v * czProd G' * onSite a pauliXMat * ((czProd G')ᴴ * (cz u v)ᴴ) =
        cz u v * (czProd G' * onSite a pauliXMat * (czProd G')ᴴ) * (cz u v)ᴴ by
          simp only [mul_assoc],
      ih G' hcard a, cz_conj_corrOp_toggle G' G hne hG a]

theorem czProd_conj_X (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) :
    czProd G * onSite a pauliXMat * (czProd G)ᴴ = corrOp G a :=
  czProd_conj_X_aux _ G rfl a

/-- **RBB03 Eq. (11)**: `S σ_x^{(a)} S† = K^{(a)}`. -/
theorem entangler_conj_X (a : C) :
    entangler C * onSite a pauliXMat * (entangler C)ᴴ = corrOp (clusterGraph C) a := by
  rw [entangler_eq_czProd]
  exact czProd_conj_X _ a

end

end QCertBench.CLUSTER
