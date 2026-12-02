import QCertBench.SCHMIDTGRAPH.Defs
import QCertBench.PAULIYZ.Main
import QCertBench.GRAPHBASIS.Main
import QCertBench.DENSITY.Main

/-!
# SCHMIDTGRAPH: the graph state across the cut

Item PAULIYZ's closed form (`graphState_split`) across VREG's `splitEquiv A`:
`⟨(x, y)|G⟩ = ⟨x|G[A]⟩ ⟨y|G − A⟩ ∏_{a∈A, b∈B, a∼b} (−1)^{x_a y_b}`, and the crossing sign through the cut
matrix over `𝔽₂`: it is the entry of `σ_z^{supp(xᵀΓ)}` at `y`, and of `σ_z^{supp(Γ y)}` at `x`. These are
HEB04 Eqs. (77)–(79) and HDERVB06 Eqs. (120)–(122), the `σ_z` measurements of one side done at once.
-/

namespace QCertBench.SCHMIDTGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY

noncomputable section

universe u

/-! ## Signs over `𝔽₂` -/

/-- A product of signs is `−1` exactly when the number of `−1` factors is odd. -/
lemma prod_sign_eq {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    ∏ i, (if p i then (-1 : ℂ) else 1) =
      if ((Finset.univ.filter p).card : ZMod 2) = 1 then -1 else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rcases Nat.even_or_odd (Finset.univ.filter p).card with h | h
  · rw [h.neg_one_pow, ite_eq_right]
    rw [(ZMod.natCast_eq_zero_iff_even).2 h]
    decide
  · rw [h.neg_one_pow, ite_eq_left ((ZMod.natCast_eq_one_iff_odd).2 h)]

/-- A label in `Fin 2` as a vector over `𝔽₂ = ZMod 2`. -/
def zv {ι : Type*} (x : ι → Fin 2) : ι → ZMod 2 := fun i => ((x i : ℕ) : ZMod 2)

lemma zv_eq_one {ι : Type*} (x : ι → Fin 2) (i : ι) : zv x i = 1 ↔ x i = 1 := by
  unfold zv
  generalize x i = t
  revert t
  decide

lemma zv_mul_ite (t : Fin 2) (P : Prop) [Decidable P] :
    ((t : ℕ) : ZMod 2) * (if P then 1 else 0) = if P ∧ t = 1 then 1 else 0 := by
  by_cases hP : P
  · simp only [hP, ite_true, mul_one, true_and]
    revert t
    decide
  · simp [hP]

variable {V : Type u} [Fintype V] [DecidableEq V]

lemma mem_vecSupp {ι : Type*} [Fintype ι] (v : ι → ZMod 2) (i : ι) : i ∈ vecSupp v ↔ v i = 1 := by
  simp [vecSupp]

omit [Fintype V] [DecidableEq V] in
lemma cutMat_apply' (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (a : {a // a ∈ A})
    (b : {b // b ∉ A}) : cutMat G A a b = if G.Adj a.1 b.1 then 1 else 0 := by
  simp [cutMat, SimpleGraph.adjMatrix_apply]

omit [Fintype V] [DecidableEq V] in
/-- `(zᵀΓ)_b` counts the neighbours of `b` in the support of `z`, mod 2. -/
lemma vecMul_cutMat (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (z : {a // a ∈ A} → Fin 2) (b : {b // b ∉ A}) :
    (zv z ᵥ* cutMat G A) b = ((Finset.univ.filter fun a : {a // a ∈ A} => G.Adj a.1 b.1 ∧ z a = 1).card :
      ZMod 2) := by
  simp only [Matrix.vecMul, dotProduct, cutMat_apply', zv, zv_mul_ite, Finset.sum_boole]

/-- `(Γ y)_a` counts the neighbours of `a` in the support of `y`, mod 2. -/
lemma mulVec_cutMat (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (y : {b // b ∉ A} → Fin 2) (a : {a // a ∈ A}) :
    (cutMat G A *ᵥ zv y) a = ((Finset.univ.filter fun b : {b // b ∉ A} => G.Adj a.1 b.1 ∧ y b = 1).card :
      ZMod 2) := by
  simp only [Matrix.mulVec, dotProduct, cutMat_apply', zv, mul_comm _ ((y _ : ℕ) : ZMod 2), zv_mul_ite,
    Finset.sum_boole]

/-! ## The closed form across the cut -/

lemma splitEquiv_symm_left (A : Finset V) (a : {a // a ∈ A}) :
    (splitEquiv A).symm a.1 = Sum.inl a := by
  rw [Equiv.symm_apply_eq, splitEquiv_inl]

lemma splitEquiv_symm_right (A : Finset V) (b : {b // b ∉ A}) :
    (splitEquiv A).symm b.1 = Sum.inr b := by
  rw [Equiv.symm_apply_eq, splitEquiv_inr]

/-- The entry of `|G⟩` at the label joined from `x` on `A` and `y` on `B`. -/
def joinLabel (A : Finset V) (x : VQubits {a // a ∈ A}) (y : VQubits {b // b ∉ A}) : VQubits V :=
  fun v => Sum.elim x y ((splitEquiv A).symm v)

lemma joinLabel_left (A : Finset V) (x : VQubits {a // a ∈ A}) (y : VQubits {b // b ∉ A})
    (a : {a // a ∈ A}) : joinLabel A x y a.1 = x a := by
  rw [joinLabel, splitEquiv_symm_left]
  rfl

lemma joinLabel_right (A : Finset V) (x : VQubits {a // a ∈ A}) (y : VQubits {b // b ∉ A})
    (b : {b // b ∉ A}) : joinLabel A x y b.1 = y b := by
  rw [joinLabel, splitEquiv_symm_right]
  rfl

/-- **`⟨(x, y)|G⟩` across the cut**, with the crossing sign `∏_{a,b} (−1)^{[a∼b] x_a y_b}`. -/
theorem graphState_join (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (x : VQubits {a // a ∈ A}) (y : VQubits {b // b ∉ A}) :
    graphState G (joinLabel A x y) = graphState (inducedIn G A) x * graphState (inducedOut G A) y *
      ∏ a : {a // a ∈ A}, ∏ b : {b // b ∉ A},
        (if G.Adj a.1 b.1 ∧ x a = 1 ∧ y b = 1 then (-1 : ℂ) else 1) := by
  rw [QCertBench.PAULIYZ.graphState_split (splitEquiv A) G (inducedIn G A) (inducedOut G A)
    (fun _ _ => by simp [inducedIn]) (fun _ _ => by simp [inducedOut])]
  simp only [splitEquiv_inl, splitEquiv_inr, joinLabel_left, joinLabel_right]
  congr 1
  rw [QCertBench.PAULIYZ.crossCount, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [splitEquiv_inl, splitEquiv_inr, joinLabel_left, joinLabel_right]
  split_ifs <;> simp

/-- The crossing sign as the entry of `σ_z^{supp(xᵀΓ)}` at `y` (HEB04 Eqs. (78)–(80)). -/
lemma cross_sign_right (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (x : VQubits {a // a ∈ A}) (y : VQubits {b // b ∉ A}) :
    (∏ a : {a // a ∈ A}, ∏ b : {b // b ∉ A},
        (if G.Adj a.1 b.1 ∧ x a = 1 ∧ y b = 1 then (-1 : ℂ) else 1)) =
      ∏ b : {b // b ∉ A}, (if b ∈ vecSupp (zv x ᵥ* cutMat G A) ∧ y b = 1
        then (-1 : ℂ) else 1) := by
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [mem_vecSupp, vecMul_cutMat]
  by_cases hy : y b = 1
  · simp only [hy, and_true]
    rw [prod_sign_eq]
  · simp [hy]

/-- The crossing sign as the entry of `σ_z^{supp(Γy)}` at `x` (HDERVB06 Eqs. (121)–(122)). -/
lemma cross_sign_left (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (x : VQubits {a // a ∈ A}) (y : VQubits {b // b ∉ A}) :
    (∏ a : {a // a ∈ A}, ∏ b : {b // b ∉ A},
        (if G.Adj a.1 b.1 ∧ x a = 1 ∧ y b = 1 then (-1 : ℂ) else 1)) =
      ∏ a : {a // a ∈ A}, (if a ∈ vecSupp (cutMat G A *ᵥ zv y) ∧ x a = 1
        then (-1 : ℂ) else 1) := by
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [mem_vecSupp, mulVec_cutMat]
  by_cases hx : x a = 1
  · simp only [hx, true_and, and_true]
    rw [prod_sign_eq]
  · simp [hx]

end

end QCertBench.SCHMIDTGRAPH
