import QCertBench.BOUNDEDSIM.Defs

/-!
# BOUNDEDSIM: vectors on subsets of the qubits

Functions of the full label `x : V → Fin 2`; `p` selects a set of qubits.
* `patch p x s`: `x` with its labels on `{a | p a}` replaced by `s`; `res p x`: the labels of `x` there.
* `pip p g f`: the partial inner product over the qubits of `p`, `x ↦ Σ_s g(x[s])* f(x[s])`, a function of the other
  labels.
* `dependsOn_pip`, `pip_mul_left`, `pip_sum`: dependence, factoring out a function of other qubits, linearity.
* `expand_leaf`: every function expands in the basis `|i⟩_a` of one qubit.
* `sum_split`: a sum over all labels is a double sum over the labels on `p` and off `p`.
-/

namespace QCertBench.BOUNDEDSIM

open QCertBench.VREG

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Patching labels -/

section Patch

variable (p : V → Prop) [DecidablePred p]

/-- `x` with its labels on `{a | p a}` replaced by `s`. -/
def patch (x : VQubits V) (s : {a // p a} → Fin 2) : VQubits V :=
  fun a => if h : p a then s ⟨a, h⟩ else x a

/-- The labels of `x` on `{a | p a}`. -/
def res (x : VQubits V) : {a // p a} → Fin 2 :=
  fun a => x a.1

variable {p}

omit [Fintype V] [DecidableEq V] in
lemma patch_pos {x : VQubits V} {s : {a // p a} → Fin 2} {a : V} (h : p a) : patch p x s a = s ⟨a, h⟩ := by
  simp [patch, h]

omit [Fintype V] [DecidableEq V] in
lemma patch_neg {x : VQubits V} {s : {a // p a} → Fin 2} {a : V} (h : ¬ p a) : patch p x s a = x a := by
  simp [patch, h]

omit [Fintype V] [DecidableEq V] in
@[simp] lemma res_patch (x : VQubits V) (s : {a // p a} → Fin 2) : res p (patch p x s) = s := by
  funext a
  simp [res, patch, a.2]

omit [Fintype V] [DecidableEq V] in
@[simp] lemma patch_res (x : VQubits V) : patch p x (res p x) = x := by
  funext a
  by_cases h : p a <;> simp [patch, res, h]

omit [Fintype V] [DecidableEq V] in
@[simp] lemma patch_patch (x : VQubits V) (s s' : {a // p a} → Fin 2) : patch p (patch p x s) s' = patch p x s' := by
  funext a
  by_cases h : p a <;> simp [patch, h]

end Patch

/-! ## Dependence -/

omit [Fintype V] [DecidableEq V] in
lemma DependsOn.mono {A B : Set V} {f : VQubits V → ℂ} (h : DependsOn A f) (hAB : A ⊆ B) : DependsOn B f :=
  fun x y hxy => h x y fun a ha => hxy a (hAB ha)

omit [Fintype V] [DecidableEq V] in
lemma DependsOn.const {f : VQubits V → ℂ} (h : DependsOn ∅ f) (x y : VQubits V) : f x = f y :=
  h x y fun _ ha => absurd ha (Set.notMem_empty _)

omit [Fintype V] [DecidableEq V] in
lemma dependsOn_univ (f : VQubits V → ℂ) : DependsOn Set.univ f :=
  fun x y h => by
    have : x = y := funext fun a => h a (Set.mem_univ a)
    rw [this]

omit [Fintype V] [DecidableEq V] in
lemma DependsOn.mul {A B : Set V} {f g : VQubits V → ℂ} (hf : DependsOn A f) (hg : DependsOn B g) :
    DependsOn (A ∪ B) (fun x => f x * g x) :=
  fun x y h => by
    show f x * g x = f y * g y
    rw [hf x y fun a ha => h a (Or.inl ha), hg x y fun a ha => h a (Or.inr ha)]

omit [Fintype V] [DecidableEq V] in
/-- A function of the labels off `p`: replacing the labels on `p` does not change it. -/
lemma DependsOn.patch_eq {p : V → Prop} [DecidablePred p] {A : Set V} {f : VQubits V → ℂ} (hf : DependsOn A f)
    (hA : ∀ a ∈ A, ¬ p a) (x : VQubits V) (s : {a // p a} → Fin 2) : f (patch p x s) = f x :=
  hf _ _ fun a ha => patch_neg (hA a ha)

/-! ## The partial inner product -/

section Pip

variable (p : V → Prop) [DecidablePred p] [Fintype {a // p a}]

/-- **The partial inner product over the qubits of `p`**: `x ↦ Σ_s g(x[s])* f(x[s])`, where `x[s]` has the labels `s`
on `p` and those of `x` elsewhere. -/
def pip (g f : VQubits V → ℂ) : VQubits V → ℂ :=
  fun x => ∑ s : {a // p a} → Fin 2, star (g (patch p x s)) * f (patch p x s)

variable {p}

omit [Fintype V] in
/-- `pip p g f` depends only on the labels off `p` among those `g` and `f` depend on. -/
lemma dependsOn_pip {A B : Set V} {g f : VQubits V → ℂ} (hg : DependsOn A g) (hf : DependsOn B f) :
    DependsOn ((A ∪ B) \ {a | p a}) (pip p g f) := by
  intro x y hxy
  refine Finset.sum_congr rfl fun s _ => ?_
  have key : ∀ C ⊆ A ∪ B, ∀ a ∈ C, patch p x s a = patch p y s a := by
    intro C hC a ha
    by_cases h : p a
    · rw [patch_pos h, patch_pos h]
    · rw [patch_neg h, patch_neg h]
      exact hxy a ⟨hC ha, h⟩
  rw [hg _ _ (key A Set.subset_union_left), hf _ _ (key B Set.subset_union_right)]

omit [Fintype V] in
/-- `pip p g f` does not depend on the labels on `p`. -/
lemma pip_patch (g f : VQubits V → ℂ) (x : VQubits V) (s : {a // p a} → Fin 2) :
    pip p g f (patch p x s) = pip p g f x := by
  simp only [pip, patch_patch]

omit [Fintype V] in
/-- A function of the qubits off `p` factors out of `pip p`. -/
lemma pip_mul_left {A : Set V} {φ : VQubits V → ℂ} (hφ : DependsOn A φ) (hA : ∀ a ∈ A, ¬ p a)
    (g f : VQubits V → ℂ) (x : VQubits V) :
    pip p g (fun y => φ y * f y) x = φ x * pip p g f x := by
  simp only [pip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hφ.patch_eq hA]
  ring

omit [Fintype V] in
lemma pip_sum {ι : Type} [Fintype ι] (g : VQubits V → ℂ) (F : ι → VQubits V → ℂ) (x : VQubits V) :
    pip p g (fun y => ∑ i, F i y) x = ∑ i, pip p g (F i) x := by
  simp only [pip, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype V] in
lemma pip_smul_left (c : ℂ) (g f : VQubits V → ℂ) (x : VQubits V) :
    pip p (fun y => c * g y) f x = star c * pip p g f x := by
  simp only [pip, Finset.mul_sum, star_mul']
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

end Pip

/-! ## One qubit -/

/-- `|i⟩_a` as a function of the full label. -/
def ket (a : V) (i : Fin 2) : VQubits V → ℂ :=
  fun x => if x a = i then 1 else 0

omit [Fintype V] [DecidableEq V] in
lemma dependsOn_ket (a : V) (i : Fin 2) : DependsOn {a} (ket a i) :=
  fun x y h => by simp only [ket, h a rfl]

omit [Fintype V] in
/-- **Every function expands in the basis of one qubit**: `f = Σ_i |i⟩_a · ⟨i|_a f`, for `p` true exactly at `a`. -/
lemma expand_one {p : V → Prop} [DecidablePred p] [Fintype {b // p b}] (a : V) (hp : ∀ b, p b ↔ b = a)
    (f : VQubits V → ℂ) (x : VQubits V) :
    f x = ∑ i : Fin 2, ket a i x * pip p (ket a i) f x := by
  have ha : p a := (hp a).2 rfl
  have hs : ∀ (i : Fin 2) (s : {b // p b} → Fin 2),
      ket a i (patch p x s) = if s = fun _ => i then 1 else 0 := by
    intro i s
    have hpa : patch p x s a = s ⟨a, ha⟩ := patch_pos ha
    simp only [ket, hpa]
    congr 1
    apply propext
    constructor
    · intro h
      funext b
      have hb : b = ⟨a, ha⟩ := Subtype.ext ((hp b.1).1 b.2)
      rw [hb]
      exact h
    · intro h
      rw [h]
  have hpip : ∀ i : Fin 2, pip p (ket a i) f x = f (patch p x fun _ => i) := by
    intro i
    simp only [pip, hs]
    rw [Finset.sum_eq_single (fun _ => i)]
    · simp
    · intro s _ hne
      simp [hne]
    · simp
  simp only [hpip]
  rw [Finset.sum_eq_single (x a)]
  · have : patch p x (fun _ => x a) = x := by
      funext b
      by_cases h : p b
      · have hb : b = a := (hp b).1 h
        subst hb
        simp [patch, h]
      · simp [patch, h]
    simp [ket, this]
  · intro i _ hne
    simp [ket, Ne.symm hne]
  · simp

omit [Fintype V] in
/-- `pip` over two predicates that select the same qubits. -/
lemma pip_congr {p q : V → Prop} [DecidablePred p] [DecidablePred q] [Fintype {a // p a}] [Fintype {a // q a}]
    (hpq : ∀ a, p a ↔ q a) (g f : VQubits V → ℂ) (x : VQubits V) : pip p g f x = pip q g f x := by
  let e : ({a // p a} → Fin 2) ≃ ({a // q a} → Fin 2) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight hpq) (Equiv.refl _)
  have hpatch : ∀ s, patch p x s = patch q x (e s) := by
    intro s
    funext b
    by_cases hb : p b
    · have hq : q b := (hpq b).1 hb
      simp only [patch, hb, hq, dite_true, e, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
      rfl
    · have hq : ¬ q b := fun h => hb ((hpq b).2 h)
      simp [patch, hb, hq]
  exact Fintype.sum_equiv e _ _ fun s => by rw [hpatch]

/-! ## Sums over all labels -/

/-- A sum over all labels as a double sum over the labels on `p` and off `p`. -/
lemma sum_split (p : V → Prop) [DecidablePred p] [Fintype {a // p a}] [Fintype {a // ¬ p a}]
    (F : VQubits V → ℂ) :
    ∑ x, F x = ∑ s : {a // p a} → Fin 2, ∑ t : {a // ¬ p a} → Fin 2,
      F (fun a => if h : p a then s ⟨a, h⟩ else t ⟨a, h⟩) := by
  symm
  calc (∑ s : {a // p a} → Fin 2, ∑ t : {a // ¬ p a} → Fin 2,
        F (fun a => if h : p a then s ⟨a, h⟩ else t ⟨a, h⟩))
      = ∑ q : ({a // p a} → Fin 2) × ({a // ¬ p a} → Fin 2),
          F (fun a => if h : p a then q.1 ⟨a, h⟩ else q.2 ⟨a, h⟩) :=
        (Fintype.sum_prod_type' (fun (s : {a // p a} → Fin 2) (t : {a // ¬ p a} → Fin 2) =>
          F (fun a => if h : p a then s ⟨a, h⟩ else t ⟨a, h⟩))).symm
    _ = ∑ x, F x := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd p fun _ => Fin 2).symm _ _ fun q => rfl

end

end QCertBench.BOUNDEDSIM
