import QCertBench.CLUSTER2DUNIV.Statement
import QCertBench.GADGETTHM.Ops
import QCertBench.GRAPHSTATE.Gate
import QCertBench.VREG.Sites

/-!
# CLUSTER2DUNIV: operators of a sub-cluster on the whole cluster (proof)

For `T ⊆ V` (finite sets of lattice sites), an operator on the qubits of `T` acts on those of `V`
as the identity on `V ∖ T` (`liftOp`). In coordinates it sums over the labels of `T` with the rest
of the label fixed (`vact_liftOp`); on a vector that is a function of the labels outside `T` times
one of the labels of `T`, it acts on the second factor (`vact_liftOp_prod`). It is multiplicative
(`liftOp_mul`), and it sends the entangler of `T` to `S^{(T)}` (`liftOp_entangler`) and the
measurement projector of `S ⊆ T` to that of the image of `S` (`liftOp_measProj`).
-/

namespace QCertBench.CLUSTER2DUNIV

open Matrix QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER QCertBench.GRAPHSTATE
  QCertBench.GADGETTHM

noncomputable section

/-! ## Diagonal entanglers and products of projectors -/

lemma noncommProd_cz_diag {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (V × V)) :
    S.noncommProd (fun p => cz p.1 p.2) (cz_pairs_pairwise S) =
      Matrix.diagonal fun x => ∏ p ∈ S, czSign p.1 p.2 x := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp only [Finset.prod_empty]
    exact Matrix.diagonal_one.symm
  | insert p S hp ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hp, ih, cz_eq_diag, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun x =>
      (Finset.prod_insert (f := fun q : V × V => czSign q.1 q.2 x) hp).symm)

variable {d : ℕ}

lemma subEntangler_eq (C : Finset (Site d)) (T : Finset C) :
    subEntangler C T = Matrix.diagonal fun x => ∏ p ∈ pairsIn C T, czSign p.1 p.2 x :=
  noncommProd_cz_diag _

lemma entangler_eq (C : Finset (Site d)) :
    entangler C = Matrix.diagonal fun x => ∏ p ∈ latticePairs C, czSign p.1 p.2 x :=
  noncommProd_cz_diag _

lemma measProj_mul_disjoint {V : Type*} [Fintype V] [DecidableEq V] (T T' : Finset V)
    (h : Disjoint T T') (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2) :
    GADGETTHM.measProj T r s * GADGETTHM.measProj T' r s = GADGETTHM.measProj (T ∪ T') r s := by
  rw [GADGETTHM.measProj, GADGETTHM.measProj, GADGETTHM.measProj, siteProd_mul]
  congr 1
  funext a
  by_cases ha : a ∈ T
  · have ha' : a ∉ T' := Finset.disjoint_left.1 h ha
    simp [ha, ha']
  · by_cases ha' : a ∈ T' <;> simp [ha, ha']

lemma measProj_congr {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V)
    {r r' : V → EuclideanSpace ℝ (Fin 3)} {s s' : V → Fin 2} (hr : ∀ a ∈ T, r a = r' a)
    (hs : ∀ a ∈ T, s a = s' a) : GADGETTHM.measProj T r s = GADGETTHM.measProj T r' s' := by
  rw [GADGETTHM.measProj, GADGETTHM.measProj]
  congr 1
  funext a
  by_cases ha : a ∈ T
  · simp [ha, hr a ha, hs a ha]
  · simp [ha]

lemma siteProd_comm_diag {V : Type*} [Fintype V] [DecidableEq V] (B : V → Matrix (Fin 2) (Fin 2) ℂ)
    (D : VQubits V → ℂ) (U : Finset V) (hB : ∀ a ∈ U, B a = 1)
    (hD : ∀ x y : VQubits V, (∀ a ∈ U, x a = y a) → D x = D y) :
    siteProd B * Matrix.diagonal D = Matrix.diagonal D * siteProd B := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : siteProd B x y = 0
  · rw [h, mul_zero, zero_mul]
  · rw [hD y x fun a ha => (eq_of_siteProd_ne_zero h (hB a ha)).symm, mul_comm]

/-! ## Lifting -/

variable {V T : Finset (Site d)}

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

/-- **A lifted operator in coordinates.** -/
lemma vact_liftOp (hT : T ⊆ V) (A : VOp T) (v : VState V) (x : VQubits V) :
    vact (liftOp hT A) v x = ∑ w, A (res hT x) w * v (merge hT x w) := by
  rw [VREG.vact_apply]
  simp only [liftOp, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_off hT x fun y => A (res hT x) (res hT y) * v y]
  simp only [res_merge]

/-- **A lifted operator on a product vector** acts on the factor of `T`. -/
lemma vact_liftOp_prod (hT : T ⊆ V) (A : VOp T) (v : VState V) (f : VQubits V → ℂ)
    (h : VState T) (hv : ∀ y, v y = f y * h (res hT y))
    (hf : ∀ y y' : VQubits V, (∀ a : V, a.1 ∉ T → y a = y' a) → f y = f y') (x : VQubits V) :
    vact (liftOp hT A) v x = f x * vact A h (res hT x) := by
  rw [vact_liftOp, VREG.vact_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hv, res_merge, hf (merge hT x w) x fun a ha => merge_off hT x w a ha]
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

/-- The sites of `T` among those of `V`. -/
def img (V T : Finset (Site d)) : Finset V :=
  Finset.univ.filter fun a => a.1 ∈ T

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

/-- **The entangler of `T` read on `V`** is `S^{(T)}` (assignment (A2)). -/
lemma liftOp_entangler (hT : T ⊆ V) : liftOp hT (entangler T) = subEntangler V (img V T) := by
  rw [entangler_eq, liftOp_diagonal, subEntangler_eq]
  congr 1
  funext x
  refine Finset.prod_bij (fun p _ => ((⟨p.1.1, hT p.1.2⟩ : V), (⟨p.2.1, hT p.2.2⟩ : V))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [pairsIn, latticePairs, img, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp, p.1.2, p.2.2⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · intro q hq
    simp only [pairsIn, latticePairs, img, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨(⟨q.1.1, hq.2.1⟩, ⟨q.2.1, hq.2.2⟩), by simpa [latticePairs] using hq.1, rfl⟩
  · intro p _
    rfl

/-- **A tensor product on `T` read on `V`.** -/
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

end

end QCertBench.CLUSTER2DUNIV
