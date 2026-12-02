import QCertBench.KITAEVCHAIN.Idle
import QCertBench.CLUSTER2DUNIV.Lift

/-!
# KITAEVCHAIN: operators of a sub-pattern on a larger one (proof)

Item CLUSTER2DUNIV's lifting of operators from `T ⊆ V` to `V` (`CLUSTER2DUNIV/Lift.lean`), generalized
from finite sets of lattice sites to finite sets of any type of qubit names (`res`, `merge`, `liftOp`
and their lemmas, with the same proofs). The entangler of an edge graph is a diagonal over its edge
set (`czProd_edgeGraph`); it lifts to the edge graph with the same edges on a larger set
(`liftOp_czProd`), and the entangler of a disjoint union of edge sets is the product
(`czProd_edgeGraph_union`).
-/

namespace QCertBench.KITAEVCHAIN

open Matrix QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.GADGETTHM

noncomputable section

universe u

variable {Q : Type u} [DecidableEq Q]

/-! ## Lifting (CLUSTER2DUNIV's `Lift.lean` on `Finset Q`) -/

section Lift

variable {V T : Finset Q}

/-- The label of `T` inside a label of `V`. -/
def res (hT : T ⊆ V) (x : VQubits V) : VQubits T :=
  fun a => x ⟨a.1, hT a.2⟩

/-- The label of `V` that is `w` on `T` and `x` elsewhere. -/
def merge (_hT : T ⊆ V) (x : VQubits V) (w : VQubits T) : VQubits V :=
  fun a => if h : a.1 ∈ T then w ⟨a.1, h⟩ else x a

/-- **An operator on `T` acting on `V`**: the identity on `V ∖ T`. -/
def liftOp (hT : T ⊆ V) (A : VOp T) : VOp V :=
  Matrix.of fun x y => if ∀ a : V, a.1 ∉ T → x a = y a then A (res hT x) (res hT y) else 0

lemma res_merge (hT : T ⊆ V) (x : VQubits V) (w : VQubits T) : res hT (merge hT x w) = w := by
  funext a
  simp only [res, merge, dite_eq_left a.2]

lemma merge_off (hT : T ⊆ V) (x : VQubits V) (w : VQubits T) (a : V) (ha : a.1 ∉ T) :
    merge hT x w a = x a := by
  simp only [merge, dite_eq_right ha]

lemma merge_res (hT : T ⊆ V) {x y : VQubits V} (h : ∀ a : V, a.1 ∉ T → x a = y a) :
    merge hT x (res hT y) = y := by
  funext a
  by_cases ha : a.1 ∈ T
  · simp only [merge, res, dite_eq_left ha]
  · rw [merge_off hT x _ a ha, h a ha]

lemma sum_off (hT : T ⊆ V) (x : VQubits V) (g : VQubits V → ℂ) :
    ∑ y, (if ∀ a : V, a.1 ∉ T → x a = y a then g y else 0) = ∑ w : VQubits T, g (merge hT x w) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y => res hT y) (fun w => merge hT x w) (fun _ _ => Finset.mem_univ _)
    (fun w _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha => (merge_off hT x w a ha).symm⟩)
    (fun y hy => merge_res hT (Finset.mem_filter.1 hy).2) (fun w _ => res_merge hT x w)
    (fun y hy => by rw [merge_res hT (Finset.mem_filter.1 hy).2])

lemma vact_liftOp (hT : T ⊆ V) (A : VOp T) (v : VState V) (x : VQubits V) :
    vact (liftOp hT A) v x = ∑ w, A (res hT x) w * v (merge hT x w) := by
  rw [VREG.vact_apply]
  simp only [liftOp, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_off hT x fun y => A (res hT x) (res hT y) * v y]
  simp only [res_merge]

/-- **A lifted operator on a vector that is, for each label outside `T`, a factor times a vector of
`T`**: it acts on the vector of `T` (CLUSTER2DUNIV's `vact_liftOp_prod`, with the vector of `T`
allowed to depend on the label outside `T`). -/
lemma vact_liftOp_prod (hT : T ⊆ V) (A : VOp T) (v : VState V) (f : VQubits V → ℂ)
    (h : VQubits V → VState T) (hv : ∀ y, v y = f y * h y (res hT y))
    (hf : ∀ y y' : VQubits V, (∀ a : V, a.1 ∉ T → y a = y' a) → f y = f y')
    (hh : ∀ y y' : VQubits V, (∀ a : V, a.1 ∉ T → y a = y' a) → h y = h y') (x : VQubits V) :
    vact (liftOp hT A) v x = f x * vact A (h x) (res hT x) := by
  rw [vact_liftOp, VREG.vact_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hoff : ∀ a : V, a.1 ∉ T → merge hT x w a = x a := fun a ha => merge_off hT x w a ha
  rw [hv, res_merge, hf _ x hoff, hh _ x hoff]
  ring

lemma liftOp_mul (hT : T ⊆ V) (A B : VOp T) : liftOp hT (A * B) = liftOp hT A * liftOp hT B := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [liftOp, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_off hT x fun z => A (res hT x) (res hT z) * (if ∀ a : V, a.1 ∉ T → z a = y a then
    B (res hT z) (res hT y) else 0)]
  simp only [res_merge]
  by_cases hxy : ∀ a : V, a.1 ∉ T → x a = y a
  · rw [ite_eq_left hxy, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ite_eq_left fun a ha => (merge_off hT x w a ha).trans (hxy a ha)]
  · rw [ite_eq_right hxy]
    symm
    apply Finset.sum_eq_zero
    intro w _
    rw [ite_eq_right fun h' => hxy fun a ha => (merge_off hT x w a ha).symm.trans (h' a ha),
      mul_zero]

lemma liftOp_diagonal (hT : T ⊆ V) (D : VQubits T → ℂ) :
    liftOp hT (Matrix.diagonal D) = Matrix.diagonal fun x => D (res hT x) := by
  ext x y
  simp only [liftOp, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right hxy]
    split_ifs with h h'
    · exact absurd (funext fun a => if ha : a.1 ∈ T then by
        have := congrFun h' ⟨a.1, ha⟩
        simpa [res] using this else h a ha) hxy
    · rfl
    · rfl

lemma liftOp_siteProd (hT : T ⊆ V) (B : T → Matrix (Fin 2) (Fin 2) ℂ) :
    liftOp hT (siteProd B) = siteProd fun a : V => if h : a.1 ∈ T then B ⟨a.1, h⟩ else 1 := by
  ext x y
  rw [siteProd_apply, ← Fintype.prod_subtype_mul_prod_subtype (fun a : V => a.1 ∈ T)]
  have h1 : ∏ a : {a : V // a.1 ∈ T},
      (if h : a.1.1 ∈ T then B ⟨a.1.1, h⟩ else 1) (x a.1) (y a.1) =
        ∏ b : T, B b (res hT x b) (res hT y b) := by
    refine Fintype.prod_equiv ⟨fun a => ⟨a.1.1, a.2⟩, fun b => ⟨⟨b.1, hT b.2⟩, b.2⟩,
      fun _ => rfl, fun _ => rfl⟩ _ _ fun a => ?_
    simp only [Equiv.coe_fn_mk, dite_eq_left a.2]
    rfl
  have h2 : ∏ a : {a : V // ¬ a.1 ∈ T},
      (if h : a.1.1 ∈ T then B ⟨a.1.1, h⟩ else 1) (x a.1) (y a.1) =
        if ∀ a : V, a.1 ∉ T → x a = y a then 1 else 0 := by
    rw [show ∏ a : {a : V // ¬ a.1 ∈ T},
        (if h : a.1.1 ∈ T then B ⟨a.1.1, h⟩ else 1) (x a.1) (y a.1) =
          ∏ a : {a : V // ¬ a.1 ∈ T}, (if x a.1 = y a.1 then (1 : ℂ) else 0) from
      Finset.prod_congr rfl fun a _ => by rw [dite_eq_right a.2, Matrix.one_apply]]
    by_cases hxy : ∀ a : V, a.1 ∉ T → x a = y a
    · rw [ite_eq_left hxy]
      exact Finset.prod_eq_one fun a _ => ite_eq_left (hxy a.1 a.2)
    · rw [ite_eq_right hxy]
      obtain ⟨a, ha, hne⟩ : ∃ a : V, a.1 ∉ T ∧ x a ≠ y a := by
        by_contra hc
        exact hxy fun a ha => by_contra fun hne => hc ⟨a, ha, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨a, ha⟩) (ite_eq_right hne)
  rw [h1, h2]
  simp only [liftOp, Matrix.of_apply, siteProd_apply]
  split_ifs <;> simp

/-- **A measurement projector of `T` read on `V`**: the projector of the image of `S ⊆ T`. -/
lemma liftOp_measProj (hT : T ⊆ V) (S : Finset T) (r : Q → EuclideanSpace ℝ (Fin 3)) (s : Q → Fin 2) :
    liftOp hT (GADGETTHM.measProj S (fun a => r a) (fun a => s a)) =
      GADGETTHM.measProj (Finset.univ.filter fun a : V => ∃ h : a.1 ∈ T, (⟨a.1, h⟩ : T) ∈ S)
        (fun a => r a) (fun a => s a) := by
  rw [GADGETTHM.measProj, liftOp_siteProd, GADGETTHM.measProj]
  congr 1
  funext a
  by_cases ha : a.1 ∈ T
  · rw [dite_eq_left ha]
    by_cases hS : (⟨a.1, ha⟩ : T) ∈ S
    · have : a ∈ Finset.univ.filter fun a : V => ∃ h : a.1 ∈ T, (⟨a.1, h⟩ : T) ∈ S :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hS⟩
      rw [ite_eq_left hS, ite_eq_left this]
    · have : a ∉ Finset.univ.filter fun a : V => ∃ h : a.1 ∈ T, (⟨a.1, h⟩ : T) ∈ S := by
        simp [hS]
      rw [ite_eq_right hS, ite_eq_right this]
  · rw [dite_eq_right ha]
    have : a ∉ Finset.univ.filter fun a : V => ∃ h : a.1 ∈ T, (⟨a.1, h⟩ : T) ∈ S := by
      simp [ha]
    rw [ite_eq_right this]

end Lift

/-! ## The entangler of an edge graph -/

section Edges

/-- The sign of the pair `e` of qubit names on a label of `V`: item GRAPHSTATE's `czSign` when its
names are two distinct qubits of `V`, and `1` otherwise. -/
def qSign (V : Finset Q) (x : VQubits V) : Sym2 Q → ℂ :=
  Sym2.lift ⟨fun a b => if h : a ∈ V ∧ b ∈ V ∧ a ≠ b then czSign (⟨a, h.1⟩ : V) ⟨b, h.2.1⟩ x else 1,
    fun a b => by
      by_cases h : a ∈ V ∧ b ∈ V ∧ a ≠ b
      · have h' : b ∈ V ∧ a ∈ V ∧ b ≠ a := ⟨h.2.1, h.1, h.2.2.symm⟩
        dsimp only
        rw [dite_eq_left h, dite_eq_left h']
        simp only [czSign, and_comm]
      · have h' : ¬ (b ∈ V ∧ a ∈ V ∧ b ≠ a) := fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩
        dsimp only
        rw [dite_eq_right h, dite_eq_right h']⟩

lemma qSign_mk (V : Finset Q) (x : VQubits V) (a b : Q) :
    qSign V x s(a, b) =
      if h : a ∈ V ∧ b ∈ V ∧ a ≠ b then czSign (⟨a, h.1⟩ : V) ⟨b, h.2.1⟩ x else 1 :=
  rfl

/-- **The entangler of the edge graph** `∏_{{a,b}∈E} U_ab` as a diagonal over the edge set `E`. -/
theorem czProd_edgeGraph (V : Finset Q) (E : Finset (Sym2 Q)) :
    czProd (edgeGraph V E) = Matrix.diagonal fun x => ∏ e ∈ E, qSign V x e := by
  rw [czProd_eq_diag]
  congr 1
  funext x
  have hval : ∀ e ∈ (edgeGraph V E).edgeFinset, qSign V x (Sym2.map Subtype.val e) = edgeSign e x := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hne : a.1 ≠ b.1 := fun h => he.1 (Subtype.ext h)
      rw [Sym2.map_mk, qSign_mk, dite_eq_left ⟨a.2, b.2, hne⟩]
      rfl
  rw [← Finset.prod_congr rfl hval, ← Finset.prod_image (f := qSign V x)
    (fun e _ e' _ h => Sym2.map.injective Subtype.val_injective h)]
  refine Finset.prod_subset (fun e he => ?_) (fun e he hn => ?_)
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    induction e' using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
      rw [Sym2.map_mk]
      exact he'.2
  · induction e using Sym2.ind with
    | h a b =>
      rw [qSign_mk]
      by_cases hab : a ∈ V ∧ b ∈ V ∧ a ≠ b
      · refine absurd (Finset.mem_image.2 ⟨s((⟨a, hab.1⟩ : V), ⟨b, hab.2.1⟩), ?_, rfl⟩) hn
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact ⟨fun h => hab.2.2 (congrArg Subtype.val h), he⟩
      · rw [dite_eq_right hab]

variable {V T : Finset Q}

/-- **The entangler of an edge graph on `T`, read on `V ⊇ T`**, is that of the same edges on `V`. -/
theorem liftOp_czProd (hT : T ⊆ V) (E : Finset (Sym2 Q)) (hE : E ⊆ T.sym2) :
    liftOp hT (czProd (edgeGraph T E)) = czProd (edgeGraph V E) := by
  rw [czProd_edgeGraph, czProd_edgeGraph, liftOp_diagonal]
  congr 1
  funext x
  refine Finset.prod_congr rfl fun e he => ?_
  have he' := Finset.mem_sym2_iff.1 (hE he)
  induction e using Sym2.ind with
  | h a b =>
    have ha : a ∈ T := he' a (Sym2.mem_mk_left a b)
    have hb : b ∈ T := he' b (Sym2.mem_mk_right a b)
    rw [qSign_mk, qSign_mk]
    by_cases hab : a = b
    · rw [dite_eq_right fun h => h.2.2 hab, dite_eq_right fun h => h.2.2 hab]
    · rw [dite_eq_left ⟨ha, hb, hab⟩, dite_eq_left ⟨hT ha, hT hb, hab⟩]
      rfl

/-- **Disjoint edge sets**: the entangler of the union is the product. -/
theorem czProd_edgeGraph_union (E₁ E₂ : Finset (Sym2 Q)) (h : Disjoint E₁ E₂) :
    czProd (edgeGraph V (E₁ ∪ E₂)) = czProd (edgeGraph V E₁) * czProd (edgeGraph V E₂) := by
  rw [czProd_edgeGraph, czProd_edgeGraph, czProd_edgeGraph, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  exact Finset.prod_union h

/-- The entangler of an edge graph depends only on the labels of the qubits of its edges. -/
lemma czProd_edgeGraph_diag_eq (E : Finset (Sym2 Q)) (hE : E ⊆ T.sym2)
    (x y : VQubits V) (hxy : ∀ a : V, a.1 ∈ T → x a = y a) :
    (fun x => ∏ e ∈ E, qSign V x e) x = (fun x => ∏ e ∈ E, qSign V x e) y := by
  refine Finset.prod_congr rfl fun e he => ?_
  have he' := Finset.mem_sym2_iff.1 (hE he)
  induction e using Sym2.ind with
  | h a b =>
    rw [qSign_mk, qSign_mk]
    by_cases hab : a ∈ V ∧ b ∈ V ∧ a ≠ b
    · rw [dite_eq_left hab, dite_eq_left hab]
      simp only [czSign, hxy ⟨a, hab.1⟩ (he' a (Sym2.mem_mk_left a b)),
        hxy ⟨b, hab.2.1⟩ (he' b (Sym2.mem_mk_right a b))]
    · rw [dite_eq_right hab, dite_eq_right hab]

end Edges

end

end QCertBench.KITAEVCHAIN
