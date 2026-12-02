import QCertBench.GRAPHBASIS.Statement
import QCertBench.VREG.Sites

/-!
# GRAPHBASIS: sanity checks

Direct computations, not part of the proof. They show that the definitions are the intended
objects on small graphs, that the eigenvalue signs are not trivial, and that the statement's
quantifiers range over non-empty data. The statement has no hypotheses beyond a finite vertex type,
a simple graph and (for Eq. (30)) a bijection `e : V ≃ Fin n`, which exists.

* `σ_z^W` is diagonal with entries `∏_{b∈W} (-1)^{x_b}`, so `|W⟩_G` has the entries of `|G⟩` times
  that sign (any graph).
* The empty graph on any vertex set: `|W⟩_G = ⊗_a (|−⟩ if a ∈ W, |+⟩ otherwise)`, the `σ_x` basis
  up to labels (`σ_x|+⟩ = |+⟩`, `σ_x|−⟩ = −|−⟩`, and `K_a = σ_x^a` here).
* One edge on two vertices (`⊤` on `Fin 2`): the four vectors `|∅⟩, |{0}⟩, |{1}⟩, |{0,1}⟩`.
* A vertex set that is not a `Fin n`: one edge on `Bool`; along `Bool ≃ Fin 2` its basis vectors are
  those on `Fin 2`.
* The sign `(-1)^{W_a}` is `-1` exactly on `W`; distinct sets are told apart by a vertex.
* `𝒮` contains `1` and every `K_a`, so the sum in Eq. (30) is not over an empty set; the bijection
  `e` exists with `n = |V|`.
-/

namespace QCertBench.GRAPHBASIS

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

universe u

/-! ## The sign `(-1)^{W_a}` -/

section Signs

variable {V : Type u} [DecidableEq V]

lemma wSign_of_mem {W : Finset V} {a : V} (h : a ∈ W) : wSign W a = -1 := by
  simp [wSign, h]

lemma wSign_of_not_mem {W : Finset V} {a : V} (h : a ∉ W) : wSign W a = 1 := by
  simp [wSign, h]

/-- Two different sets have different sign tuples. -/
lemma wSign_injective : Function.Injective (wSign : Finset V → V → ℂ) := by
  intro W W' h
  ext a
  have ha := congrFun h a
  by_cases h1 : a ∈ W <;> by_cases h2 : a ∈ W' <;>
    simp_all [wSign_of_mem, wSign_of_not_mem]
  · norm_num at ha
  · norm_num at ha

end Signs

/-! ## Entries of `σ_z^W` and `|W⟩_G` (any graph) -/

section General

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `σ_z^W` is diagonal, with the sign `∏_{b∈W} (-1)^{x_b}` at `|x⟩`. -/
lemma onSet_Z_apply (W : Finset V) (x y : VQubits V) :
    onSet W pauliZMat x y =
      if x = y then ∏ b ∈ W, (if x b = 1 then -1 else 1) else 0 := by
  rw [onSet, siteProd_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ W)]
    have h1 : ∏ a ∈ Finset.univ.filter (· ∈ W),
        (if a ∈ W then pauliZMat else 1) (x a) (x a) = ∏ b ∈ W, (if x b = 1 then -1 else 1) := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.prod_congr rfl fun b hb => ?_
      simp only [hb, ↓reduceIte]
      generalize x b = c
      fin_cases c <;> simp [pauliZMat]
    have h2 : ∏ a ∈ Finset.univ.filter (fun a => a ∉ W),
        (if a ∈ W then pauliZMat else 1) (x a) (x a) = 1 :=
      Finset.prod_eq_one fun b hb => by
        simp only [(Finset.mem_filter.1 hb).2, ↓reduceIte, Matrix.one_apply_eq]
    rw [h1, h2, mul_one]
  · simp only [hxy, ↓reduceIte]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hxy
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    split_ifs
    · revert ha
      generalize x a = c
      generalize y a = d
      intro ha
      fin_cases c <;> fin_cases d <;> simp_all [pauliZMat]
    · exact Matrix.one_apply_ne ha

/-- **The entries of `|W⟩_G = σ_z^W |G⟩`**: those of `|G⟩` times `∏_{b∈W} (-1)^{x_b}`. -/
lemma graphBasis_apply (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (x : VQubits V) :
    graphBasis G W x = (∏ b ∈ W, (if x b = 1 then -1 else 1)) * graphState G x := by
  rw [graphBasis, vact_apply, Finset.sum_eq_single x]
  · simp only [onSet_Z_apply, ↓reduceIte]
  · intro y _ hy
    simp only [onSet_Z_apply, Ne.symm hy, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-! ## The empty graph: the `σ_x` basis -/

/-- `noncommProd` over equal `Finset`s (as in GRAPHSTATE's sanity checks). -/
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

/-- The empty graph's state is `|+⟩^V`. -/
lemma graphState_bot : graphState (⊥ : SimpleGraph V) = prodState fun _ => plus := by
  rw [graphState, czProd_bot]
  simp [vact]

/-- The one-qubit state `|−⟩ = (|0⟩ - |1⟩)/√2`. -/
def minus : State 1 :=
  WithLp.toLp 2 fun x => if x 0 = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else -((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma sum_qubits1 (f : Qubits 1 → ℂ) : ∑ y, f y = f ![0] + f ![1] := by
  rw [sum_qubits_one, Fin.sum_univ_two]

/-- `σ_z |+⟩ = |−⟩`. -/
lemma act_Z_plus : act (op1 pauliZMat) plus = minus := by
  ext x
  rw [act_apply, sum_qubits1, qubits1_eq x]
  generalize x 0 = a
  fin_cases a <;> simp [op1_apply, pauliZMat, plus, minus]

/-- `σ_x |+⟩ = |+⟩`. -/
lemma act_X_plus : act (op1 pauliXMat) plus = plus := by
  ext x
  rw [act_apply, sum_qubits1, qubits1_eq x]
  generalize x 0 = a
  fin_cases a <;> simp [op1_apply, pauliXMat, plus]

/-- `σ_x |−⟩ = -|−⟩`: `|−⟩` is the `σ_x` eigenvector with eigenvalue `-1`. -/
lemma act_X_minus : act (op1 pauliXMat) minus = -minus := by
  ext x
  rw [act_apply, sum_qubits1, qubits1_eq x]
  generalize x 0 = a
  fin_cases a <;> simp [op1_apply, pauliXMat, minus]

/-- **The empty graph**: `|W⟩_G = ⊗_a (|−⟩ if a ∈ W, |+⟩ otherwise)`, a product of `σ_x`
eigenvectors with eigenvalue `(-1)^{W_a}` on vertex `a`: the `σ_x` basis, labelled by `W`. -/
lemma graphBasis_bot (W : Finset V) :
    graphBasis (⊥ : SimpleGraph V) W = prodState fun a => if a ∈ W then minus else plus := by
  rw [graphBasis, graphState_bot, onSet, vact_siteProd_prodState]
  congr 1
  funext a
  by_cases ha : a ∈ W
  · simp only [ha, ite_true, act_Z_plus]
  · simp only [ha, ite_false, op1_one, act_one, one_apply_eq_self]

omit [Fintype V] in
/-- Each factor of the empty graph's `|W⟩_G` is a `σ_x` eigenvector with eigenvalue `(-1)^{W_a}`. -/
lemma act_X_factor (W : Finset V) (a : V) :
    act (op1 pauliXMat) (if a ∈ W then minus else plus) =
      wSign W a • (if a ∈ W then minus else plus) := by
  by_cases ha : a ∈ W
  · simp only [ha, ite_true, wSign_of_mem ha, act_X_minus, neg_one_smul]
  · simp only [ha, ite_false, wSign_of_not_mem ha, act_X_plus, one_smul]

/-- For the empty graph `K_a = σ_x^a`. -/
lemma corrOp_bot (a : V) : corrOp (⊥ : SimpleGraph V) a = onSite a pauliXMat := by
  rw [corrOp, vPauli, onSite_eq_siteProd]
  refine siteProd_congr fun b => ?_
  by_cases h : b = a
  · subst h
    simp [corrLabel, pauliMat]
  · simp [corrLabel, h, pauliMat]

/-! ## The hypotheses and the sum over `𝒮` -/

omit [DecidableEq V] in
/-- The bijection `e : V ≃ Fin n` of `StabilizerProjector` exists, with `n = |V|`. -/
lemma exists_wires : Nonempty (V ≃ Fin (Fintype.card V)) :=
  ⟨Fintype.equivFin V⟩

omit [Fintype V] in
/-- `𝒮` contains `1` and every `K_a`. -/
lemma mem_graphStabilizer (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (e : V ≃ Fin n)
    (a : V) : (1 : UOp n) ∈ graphStabilizer G e ∧ corrPauli G e a ∈ graphStabilizer G e :=
  ⟨Subgroup.one_mem _, Subgroup.subset_closure ⟨a, rfl⟩⟩

omit [DecidableEq V] in
/-- `Finset V` has `2^{|V|}` elements, the number of basis vectors. -/
lemma card_finset : Fintype.card (Finset V) = 2 ^ Fintype.card V :=
  Fintype.card_finset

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

/-- One edge: `|G⟩ = (|00⟩ + |01⟩ + |10⟩ - |11⟩)/2` (HDERVB06 Eq. (23)). -/
lemma graphState_top_fin2 (x : Qubits 2) :
    graphState (⊤ : SimpleGraph (Fin 2)) x =
      (1 / 2 : ℂ) * (if x 0 = 1 ∧ x 1 = 1 then -1 else 1) := by
  rw [graphState, czProd_top_fin2, vact_apply, Finset.sum_eq_single x]
  · rw [cz, Matrix.diagonal_apply_eq, mul_comm, prodState_apply, Fin.prod_univ_two]
    congr 1
    show plus ![x 0] * plus ![x 1] = 1 / 2
    exact inv_sqrt_two_mul_self
  · intro y _ hy
    rw [cz, Matrix.diagonal_apply_ne _ (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- **One edge: the four basis vectors.** `|W⟩_G` has the entry `(1/2)(-1)^{x_0 x_1}` times
`(-1)^{x_0}` if `0 ∈ W` and `(-1)^{x_1}` if `1 ∈ W`: `|∅⟩ = (|00⟩+|01⟩+|10⟩-|11⟩)/2`,
`|{0}⟩ = (|00⟩+|01⟩-|10⟩+|11⟩)/2`, `|{1}⟩ = (|00⟩-|01⟩+|10⟩+|11⟩)/2`,
`|{0,1}⟩ = (|00⟩-|01⟩-|10⟩-|11⟩)/2`. -/
lemma graphBasis_top_fin2 (W : Finset (Fin 2)) (x : Qubits 2) :
    graphBasis (⊤ : SimpleGraph (Fin 2)) W x =
      (if 0 ∈ W ∧ x 0 = 1 then -1 else 1) * (if 1 ∈ W ∧ x 1 = 1 then -1 else 1) *
        ((1 / 2 : ℂ) * (if x 0 = 1 ∧ x 1 = 1 then -1 else 1)) := by
  rw [graphBasis_apply, graphState_top_fin2, ← Fintype.prod_ite_mem, Fin.prod_univ_two]
  by_cases h0 : (0 : Fin 2) ∈ W <;> by_cases h1 : (1 : Fin 2) ∈ W <;> simp [h0, h1]

/-! ## A vertex set that is not `Fin n`: one edge on `Bool` -/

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

lemma graphState_top_bool (x : VQubits Bool) :
    graphState (⊤ : SimpleGraph Bool) x =
      (1 / 2 : ℂ) * (if x false = 1 ∧ x true = 1 then -1 else 1) := by
  rw [graphState, czProd_top_bool, vact_apply, Finset.sum_eq_single x]
  · rw [cz, Matrix.diagonal_apply_eq, mul_comm, prodState_apply, Fintype.prod_bool]
    congr 1
    show plus ![x true] * plus ![x false] = 1 / 2
    exact inv_sqrt_two_mul_self
  · intro y _ hy
    rw [cz, Matrix.diagonal_apply_ne _ (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- **One edge on `Bool`**, carried to CIRCUIT's two wires along `Bool ≃ Fin 2`
(`false ↦ 0`, `true ↦ 1`): `|{false}⟩_G` becomes `|{0}⟩_G` of the one-edge graph on `Fin 2`. -/
lemma relabel_graphBasis_top_bool :
    relabel finTwoEquiv.symm (graphBasis (⊤ : SimpleGraph Bool) {false}) =
      graphBasis (⊤ : SimpleGraph (Fin 2)) {0} := by
  ext z
  rw [relabel_apply, graphBasis_apply, graphBasis_apply, graphState_top_bool, graphState_top_fin2,
    Finset.prod_singleton, Finset.prod_singleton]
  rfl

end

end QCertBench.GRAPHBASIS
