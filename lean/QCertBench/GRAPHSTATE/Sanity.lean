import QCertBench.GRAPHSTATE.Statement

/-!
# GRAPHSTATE: sanity checks

Direct computations, not part of the proof. They show that the definitions are the intended
objects on small graphs, and that the hypotheses of the statement can hold.

* The empty graph on any vertex set: no edges, `∏_E U_ab = 1`, `|G⟩ = |+⟩^V`, and `K_a = σ_x^a`
  (HDERVB06 p. 15: "the graph state for the empty graph actually is stabilized by the set of
  independent Pauli matrices `{σ_x^a | a ∈ V}`").
* One edge on two vertices (`⊤` on `Fin 2`): `∏_E U_ab = U_01`, `|G⟩ = (|00⟩ + |01⟩ + |10⟩ - |11⟩)/2`
  (HDERVB06 Eq. (23)), `K_0 = σ_x ⊗ σ_z`, `K_1 = σ_z ⊗ σ_x`.
* The path `0 – 1 – 2`: two edges, `K_0 = X Z 1`, `K_1 = Z X Z`, `K_2 = 1 Z X`.
* A vertex set that is not a `Fin n`: one edge on `Bool`; along `Bool ≃ Fin 2` its `K_false` is
  PAULI's `X ⊗ Z`, and `|G⟩` has the same entries as on `Fin 2`.
* The hypotheses: for `a ≠ b` the graph `G` with the edge `{a, b}` toggled exists, and the
  bijection `e : V ≃ Fin n` exists with `n = |V|`.
-/

namespace QCertBench.GRAPHSTATE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG

noncomputable section

universe u

section General

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Entries of `vact`. -/
lemma vact_apply'' (U : VOp V) (ψ : VState V) (x : VQubits V) :
    vact U ψ x = ∑ y, U x y * ψ y := by
  simp [vact, Matrix.mulVec, dotProduct]

/-! ## The empty graph -/

/-- `noncommProd` over equal `Finset`s. -/
lemma noncommProd_of_eq {α β : Type*} [Monoid β] {s t : Finset α} (h : s = t) (f : α → β)
    (hs : (s : Set α).Pairwise (Function.onFun Commute f)) :
    s.noncommProd f hs = t.noncommProd f (h ▸ hs) := by
  subst h
  rfl

/-- A graph without edges has `∏_E U_ab = 1`. -/
lemma czProd_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.edgeFinset = ∅) :
    czProd G = 1 := by
  unfold czProd
  rw [noncommProd_of_eq h]
  exact Finset.noncommProd_empty _ _

/-- The empty graph has no `U_ab`. -/
lemma czProd_bot : czProd (⊥ : SimpleGraph V) = 1 :=
  czProd_eq_one _ (by ext e; simp)

/-- **The empty graph's state is `|+⟩^V`** (HDERVB06 p. 14). -/
lemma graphState_bot : graphState (⊥ : SimpleGraph V) = prodState fun _ => plus := by
  rw [graphState, czProd_bot]
  simp [vact]

omit [Fintype V] in
/-- For the empty graph `K_a = σ_x^a`: label `X` at `a` and `1` elsewhere. -/
lemma corrLabel_bot (a : V) :
    corrLabel (⊥ : SimpleGraph V) a = Function.update (fun _ => 0) a 1 := by
  funext b
  by_cases h : b = a
  · subst h
    simp [corrLabel]
  · simp [corrLabel, h]

/-! ## The hypotheses can hold -/

omit [Fintype V] [DecidableEq V] in
/-- For `a ≠ b`, the graph `G` with the edge `{a, b}` toggled exists (the hypothesis of
`GraphStates` and `EdgeConjugation`). -/
lemma exists_toggle (G : SimpleGraph V) {a b : V} (h : a ≠ b) :
    ∃ G' : SimpleGraph V, G'.edgeSet = symmDiff G.edgeSet {s(a, b)} := by
  refine ⟨SimpleGraph.fromEdgeSet (symmDiff G.edgeSet {s(a, b)}), ?_⟩
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext f
  simp only [Set.mem_sdiff, and_iff_left_iff_imp]
  intro hf
  rcases Set.mem_symmDiff.1 hf with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact G.not_isDiag_of_mem_edgeSet h1
  · rw [Set.mem_singleton_iff] at h1
    rw [h1]
    exact fun hd => h (Sym2.mk_isDiag_iff.1 hd)

omit [DecidableEq V] in
/-- The bijection `e : V ≃ Fin n` of `StabilizerGroup` exists, with `n = |V|`. -/
lemma exists_wires : Nonempty (V ≃ Fin (Fintype.card V)) :=
  ⟨Fintype.equivFin V⟩

end General

/-! ## One edge on two vertices -/

lemma edgeFinset_top_fin2 : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
  ext f
  induction f using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_singleton,
      SimpleGraph.top_adj]
    fin_cases x <;> fin_cases y <;> simp [Sym2.eq_swap]

lemma czProd_top_fin2 : czProd (⊤ : SimpleGraph (Fin 2)) = cz 0 1 := by
  unfold czProd
  rw [noncommProd_of_eq edgeFinset_top_fin2, Finset.noncommProd_singleton]
  rfl

/-- The entries of `|+⟩`. -/
lemma plus_apply (x : Qubits 1) : plus x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ :=
  rfl

/-- `|+⟩|+⟩` has all entries `1/2`. -/
lemma prodState_plus_fin2 (x : Qubits 2) : (prodState fun _ : Fin 2 => plus) x = 1 / 2 := by
  show ∏ a : Fin 2, plus ![x a] = 1 / 2
  rw [Fin.prod_univ_two, plus_apply, plus_apply, inv_sqrt_two_mul_self]

/-- **One edge**: `|G⟩ = U_01 |+⟩|+⟩ = (|00⟩ + |01⟩ + |10⟩ - |11⟩)/2` (HDERVB06 Eq. (23)). -/
lemma graphState_top_fin2 (x : Qubits 2) :
    graphState (⊤ : SimpleGraph (Fin 2)) x =
      (1 / 2 : ℂ) * (if x 0 = 1 ∧ x 1 = 1 then -1 else 1) := by
  rw [graphState, czProd_top_fin2, vact_apply'', Finset.sum_eq_single x]
  · rw [cz, Matrix.diagonal_apply_eq, prodState_plus_fin2, mul_comm]
  · intro y _ hy
    rw [cz, Matrix.diagonal_apply_ne _ (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- `K_0 = σ_x ⊗ σ_z` and `K_1 = σ_z ⊗ σ_x` on one edge. -/
lemma corrLabel_top_fin2 :
    corrLabel (⊤ : SimpleGraph (Fin 2)) 0 = ![1, 3] ∧
      corrLabel (⊤ : SimpleGraph (Fin 2)) 1 = ![3, 1] := by
  constructor <;> funext b <;> fin_cases b <;> rfl

/-- On the wires `Equiv.refl`, `K_0` is PAULI's `X ⊗ Z`. -/
lemma corrPauli_top_fin2 :
    corrPauli (⊤ : SimpleGraph (Fin 2)) (Equiv.refl (Fin 2)) 0 = pU ![1, 3] := by
  rw [corrPauli]
  congr 1
  funext j
  fin_cases j <;> rfl

/-! ## The path `0 – 1 – 2` -/

/-- The path on three vertices, `0 – 1 – 2`. -/
def path3 : SimpleGraph (Fin 3) where
  Adj i j := (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> omega⟩

instance : DecidableRel path3.Adj := fun i j =>
  inferInstanceAs (Decidable ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i))

lemma edgeFinset_path3 : path3.edgeFinset = {s(0, 1), s(1, 2)} := by
  ext f
  induction f using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    fin_cases x <;> fin_cases y <;> simp [path3, Sym2.eq_swap]

/-- `K_0 = X Z 1`, `K_1 = Z X Z`, `K_2 = 1 Z X` on the path. -/
lemma corrLabel_path3 :
    corrLabel path3 0 = ![1, 3, 0] ∧ corrLabel path3 1 = ![3, 1, 3] ∧
      corrLabel path3 2 = ![0, 3, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext b <;> fin_cases b <;> rfl

/-! ## A vertex set that is not `Fin n`: one edge on `Bool` -/

/-- Along `Bool ≃ Fin 2` (`false ↦ 0`, `true ↦ 1`), `K_false` of the one-edge graph on `Bool` is
PAULI's `X ⊗ Z`. -/
lemma corrPauli_top_bool :
    corrPauli (⊤ : SimpleGraph Bool) finTwoEquiv.symm false = pU ![1, 3] := by
  rw [corrPauli]
  congr 1
  funext j
  fin_cases j <;> rfl

lemma edgeFinset_top_bool : (⊤ : SimpleGraph Bool).edgeFinset = {s(false, true)} := by
  ext f
  induction f using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_singleton,
      SimpleGraph.top_adj]
    cases x <;> cases y <;> simp [Sym2.eq_swap]

lemma czProd_top_bool : czProd (⊤ : SimpleGraph Bool) = cz false true := by
  unfold czProd
  rw [noncommProd_of_eq edgeFinset_top_bool, Finset.noncommProd_singleton]
  rfl

/-- **One edge on `Bool`**: `|G⟩` has the entries `(1/2)(-1)^{x_false x_true}`, as on `Fin 2`. -/
lemma graphState_top_bool (x : VQubits Bool) :
    graphState (⊤ : SimpleGraph Bool) x =
      (1 / 2 : ℂ) * (if x false = 1 ∧ x true = 1 then -1 else 1) := by
  rw [graphState, czProd_top_bool, vact_apply'', Finset.sum_eq_single x]
  · rw [cz, Matrix.diagonal_apply_eq, mul_comm]
    congr 1
    show ∏ a : Bool, plus ![x a] = 1 / 2
    rw [Fintype.prod_bool, plus_apply, plus_apply, inv_sqrt_two_mul_self]
  · intro y _ hy
    rw [cz, Matrix.diagonal_apply_ne _ (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

end

end QCertBench.GRAPHSTATE
