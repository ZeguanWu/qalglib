import QCertBench.CIRCUIT.Statement

/-!
# CIRCUIT: registers, states and operators on wires

Lemmas about the model of `QCertBench.CIRCUIT.Model` that later items can reuse:
* `act` in coordinates, basis states `ket`, and `tensor`;
* `embed w U` (a gate on the wires `w`) is multiplicative, unital, linear and commutes with `ᴴ`,
  so it keeps unitaries unitary;
* on the first or last wires of two joined registers, `embed` is `U ⊗ I` or `I ⊗ U`.

It proves the claims `Register` and `Tensor` of `QCertBench.CIRCUIT.Statement`.
-/

namespace QCertBench.CIRCUIT

open Matrix
open scoped Kronecker

noncomputable section

variable {k m n : ℕ}

/-! ## States and the action of operators -/

lemma act_eq (U : Op n) (φ : State n) : act U φ = WithLp.toLp 2 (U *ᵥ WithLp.ofLp φ) := by
  rw [act]
  exact Matrix.toEuclideanCLM_toLp U (WithLp.ofLp φ)

lemma act_apply (U : Op n) (φ : State n) (x : Qubits n) : act U φ x = ∑ y, U x y * φ y := by
  rw [act_eq]
  rfl

lemma act_mul (U V : Op n) : act (U * V) = act U * act V :=
  map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) U V

lemma act_one : act (1 : Op n) = 1 :=
  map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n))

lemma act_add (U V : Op n) : act (U + V) = act U + act V :=
  map_add (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) U V

lemma act_zero : act (0 : Op n) = 0 :=
  map_zero (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n))

lemma act_sum {ι : Type*} (s : Finset ι) (f : ι → Op n) :
    act (∑ i ∈ s, f i) = ∑ i ∈ s, act (f i) :=
  map_sum (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) f s

lemma act_smul (c : ℂ) (U : Op n) : act (c • U) = c • act U :=
  map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) c U

lemma star_act (U : Op n) : star (act U) = act Uᴴ :=
  (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) U).symm

lemma ket_apply (y x : Qubits n) : ket y x = if x = y then 1 else 0 := by
  simp [ket]

lemma norm_ket (y : Qubits n) : ‖ket y‖ = 1 := by
  simp [ket]

lemma act_ket (U : Op n) (y : Qubits n) : act U (ket y) = WithLp.toLp 2 fun x => U x y := by
  ext x
  rw [act_apply]
  simp [ket_apply]

lemma tensor_apply (u : State m) (v : State n) (z : Qubits (m + n)) :
    tensor u v z = u (fun i => z (Fin.castAdd n i)) * v (fun j => z (Fin.natAdd m j)) :=
  rfl

/-- A label of two joined registers is `Fin.append` of its two parts. -/
lemma eq_append_iff (z : Qubits (m + n)) (x : Qubits m) (y : Qubits n) :
    z = Fin.append x y ↔
      (fun i => z (Fin.castAdd n i)) = x ∧ (fun j => z (Fin.natAdd m j)) = y := by
  have h : Fin.append x y = Fin.appendEquiv m n (x, y) := funext fun a => by
    rw [Fin.appendEquiv_apply]
  rw [h, ← Equiv.symm_apply_eq, Fin.appendEquiv_symm_apply, Prod.mk.injEq]

lemma tensor_ket (x : Qubits m) (y : Qubits n) : tensor (ket x) (ket y) = ket (Fin.append x y) := by
  ext z
  simp only [tensor_apply, ket_apply, eq_append_iff]
  by_cases hx : (fun i => z (Fin.castAdd n i)) = x <;>
    by_cases hy : (fun j => z (Fin.natAdd m j)) = y <;> simp [hx, hy]

lemma tensor_add_left (u u' : State m) (v : State n) :
    tensor (u + u') v = tensor u v + tensor u' v := by
  ext z
  simp only [tensor_apply, PiLp.add_apply]
  ring

lemma tensor_smul_left (c : ℂ) (u : State m) (v : State n) :
    tensor (c • u) v = c • tensor u v := by
  ext z
  simp only [tensor_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma tensor_smul_right (c : ℂ) (u : State m) (v : State n) :
    tensor u (c • v) = c • tensor u v := by
  ext z
  simp only [tensor_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma tensor_zero_left (v : State n) : tensor (0 : State m) v = 0 := by
  ext z
  simp [tensor_apply]

/-- `‖u ⊗ v‖ = ‖u‖ ‖v‖`. -/
lemma norm_tensor (u : State m) (v : State n) : ‖tensor u v‖ = ‖u‖ * ‖v‖ := by
  have h : ‖tensor u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.appendEquiv m n).symm _ _ fun z => ?_
    rw [tensor_apply, norm_mul, mul_pow, Fin.appendEquiv_symm_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h

/-! ## Gates on wires: `embed` -/

/-- The labels `x` and `y` agree off the wires `w`. -/
def Agree (w : Fin k ↪ Fin n) (x y : Qubits n) : Prop :=
  ∀ j, (∀ i, w i ≠ j) → x j = y j

instance (w : Fin k ↪ Fin n) (x y : Qubits n) : Decidable (Agree w x y) := by
  unfold Agree; infer_instance

lemma Agree.refl (w : Fin k ↪ Fin n) (x : Qubits n) : Agree w x x := fun _ _ => rfl

lemma Agree.symm {w : Fin k ↪ Fin n} {x y : Qubits n} (h : Agree w x y) : Agree w y x :=
  fun j hj => (h j hj).symm

lemma Agree.trans {w : Fin k ↪ Fin n} {x y z : Qubits n} (h : Agree w x y) (h' : Agree w y z) :
    Agree w x z :=
  fun j hj => (h j hj).trans (h' j hj)

lemma embed_apply (w : Fin k ↪ Fin n) (U : Op k) (x y : Qubits n) :
    embed w U x y = if Agree w x y then U (x ∘ w) (y ∘ w) else 0 :=
  rfl

/-- `x` with the wires `w` overwritten by `v`. -/
def fill (w : Fin k ↪ Fin n) (v : Qubits k) (x : Qubits n) : Qubits n :=
  Function.extend w v x

lemma fill_comp (w : Fin k ↪ Fin n) (v : Qubits k) (x : Qubits n) : fill w v x ∘ w = v :=
  funext fun i => w.injective.extend_apply v x i

lemma agree_fill (w : Fin k ↪ Fin n) (v : Qubits k) (x : Qubits n) : Agree w x (fill w v x) := by
  intro j hj
  rw [fill, Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hj i hi]

lemma fill_of_agree {w : Fin k ↪ Fin n} {x z : Qubits n} (h : Agree w x z) :
    fill w (z ∘ w) x = z := by
  funext j
  by_cases hj : ∃ i, w i = j
  · obtain ⟨i, rfl⟩ := hj
    exact w.injective.extend_apply _ x i
  · rw [fill, Function.extend_apply' _ _ _ hj]
    exact h j fun i hi => hj ⟨i, hi⟩

lemma eq_of_agree_of_comp_eq {w : Fin k ↪ Fin n} {x y : Qubits n} (h : Agree w x y)
    (h' : x ∘ w = y ∘ w) : x = y := by
  funext j
  by_cases hj : ∃ i, w i = j
  · obtain ⟨i, rfl⟩ := hj
    exact congrFun h' i
  · exact h j fun i hi => hj ⟨i, hi⟩

/-- A sum over all labels of terms that vanish unless the label agrees with `x` off `w` is a sum
over the values on the wires `w`. -/
lemma sum_agree {M : Type*} [AddCommMonoid M] (w : Fin k ↪ Fin n) (x : Qubits n)
    (f : Qubits n → M) (hf : ∀ z, ¬ Agree w x z → f z = 0) :
    ∑ z, f z = ∑ v, f (fill w v x) := by
  have hinj : Function.Injective fun v => fill w v x := by
    intro v v' h
    rw [← fill_comp w v x, ← fill_comp w v' x]
    exact congrArg (· ∘ w) h
  rw [← Finset.sum_image fun v _ v' _ h => hinj h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => hf z fun h => hz ?_).symm
  exact Finset.mem_image.2 ⟨z ∘ w, Finset.mem_univ _, fill_of_agree h⟩

lemma embed_mul (w : Fin k ↪ Fin n) (U V : Op k) :
    embed w (U * V) = embed w U * embed w V := by
  ext x y
  rw [Matrix.mul_apply, sum_agree w x _ fun z hz => by rw [embed_apply, ite_eq_right hz, zero_mul]]
  simp only [embed_apply, fill_comp, ite_eq_left (agree_fill w _ x)]
  by_cases hxy : Agree w x y
  · have h : ∀ v, Agree w (fill w v x) y := fun v => (agree_fill w v x).symm.trans hxy
    simp only [ite_eq_left hxy, h, ite_true, Matrix.mul_apply]
  · have h : ∀ v, ¬ Agree w (fill w v x) y := fun v h => hxy ((agree_fill w v x).trans h)
    simp [hxy, h]

lemma embed_one (w : Fin k ↪ Fin n) : embed w (1 : Op k) = 1 := by
  ext x y
  rw [embed_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [Agree.refl]
  · rw [ite_eq_right hxy]
    split_ifs with h h'
    · exact absurd (eq_of_agree_of_comp_eq h h') hxy
    · rfl
    · rfl

lemma embed_conjTranspose (w : Fin k ↪ Fin n) (U : Op k) : embed w Uᴴ = (embed w U)ᴴ := by
  ext x y
  rw [conjTranspose_apply, embed_apply, embed_apply, conjTranspose_apply]
  by_cases h : Agree w x y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, star_zero]

lemma embed_add (w : Fin k ↪ Fin n) (U V : Op k) : embed w (U + V) = embed w U + embed w V := by
  ext x y
  simp only [embed_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma embed_smul (w : Fin k ↪ Fin n) (c : ℂ) (U : Op k) : embed w (c • U) = c • embed w U := by
  ext x y
  simp only [embed_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma embed_zero (w : Fin k ↪ Fin n) : embed w (0 : Op k) = 0 := by
  ext x y
  simp [embed_apply]

lemma embed_sum {ι : Type*} (w : Fin k ↪ Fin n) (s : Finset ι) (f : ι → Op k) :
    embed w (∑ i ∈ s, f i) = ∑ i ∈ s, embed w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embed_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embed_add, ih]

lemma embed_mem_unitaryGroup (w : Fin k ↪ Fin n) {U : Op k}
    (hU : U ∈ unitaryGroup (Qubits k) ℂ) : embed w U ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← embed_conjTranspose, ← embed_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hU, embed_one]

lemma embed_refl (U : Op n) : embed (Function.Embedding.refl (Fin n)) U = U := by
  ext x y
  rw [embed_apply]
  exact ite_eq_left fun j hj => absurd rfl (hj j)

/-! ## Joined registers: `U ⊗ I` and `I ⊗ U` -/

lemma castAdd_ne_natAdd (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have h' := congrArg Fin.val h
  have := i.isLt
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  omega

/-- A gate on wires `w` of the first register of two joined registers is `embed w U ⊗ I`. -/
lemma embed_trans_castAdd (w : Fin k ↪ Fin m) (U : Op k) :
    embed (w.trans (Fin.castAddEmb n)) U =
      reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) (embed w U ⊗ₖ (1 : Op n)) := by
  ext z z'
  rw [reindex_apply, submatrix_apply, kroneckerMap_apply, Fin.appendEquiv_symm_apply,
    Fin.appendEquiv_symm_apply, embed_apply, embed_apply, Matrix.one_apply]
  have hiff : Agree (w.trans (Fin.castAddEmb n)) z z' ↔
      Agree w (fun i => z (Fin.castAdd n i)) (fun i => z' (Fin.castAdd n i)) ∧
        (fun j => z (Fin.natAdd m j)) = fun j => z' (Fin.natAdd m j) := by
    constructor
    · intro h
      refine ⟨fun j hj => h _ fun i hi => hj i (by simpa using hi), funext fun j => ?_⟩
      exact h _ fun i hi => castAdd_ne_natAdd _ _ hi
    · rintro ⟨h1, h2⟩ j hj
      induction j using Fin.addCases with
      | left j => exact h1 j fun i hi => hj i (by simp [hi])
      | right j => exact congrFun h2 j
  by_cases h : Agree (w.trans (Fin.castAddEmb n)) z z'
  · obtain ⟨h1, h2⟩ := hiff.1 h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, mul_one]
    rfl
  · rw [ite_eq_right h]
    by_cases h1 : Agree w (fun i => z (Fin.castAdd n i)) (fun i => z' (Fin.castAdd n i))
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (hiff.2 ⟨h1, h2⟩), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- A gate on wires `w` of the second register of two joined registers is `I ⊗ embed w U`. -/
lemma embed_trans_natAdd (w : Fin k ↪ Fin n) (U : Op k) :
    embed (w.trans (Fin.natAddEmb m)) U =
      reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) ((1 : Op m) ⊗ₖ embed w U) := by
  ext z z'
  rw [reindex_apply, submatrix_apply, kroneckerMap_apply, Fin.appendEquiv_symm_apply,
    Fin.appendEquiv_symm_apply, embed_apply, embed_apply, Matrix.one_apply]
  have hiff : Agree (w.trans (Fin.natAddEmb m)) z z' ↔
      (fun i => z (Fin.castAdd n i)) = (fun i => z' (Fin.castAdd n i)) ∧
        Agree w (fun j => z (Fin.natAdd m j)) (fun j => z' (Fin.natAdd m j)) := by
    constructor
    · intro h
      refine ⟨funext fun j => ?_, fun j hj => h _ fun i hi => hj i (by simpa using hi)⟩
      exact h _ fun i hi => castAdd_ne_natAdd _ _ hi.symm
    · rintro ⟨h1, h2⟩ j hj
      induction j using Fin.addCases with
      | left j => exact congrFun h1 j
      | right j => exact h2 j fun i hi => hj i (by simp [hi])
  by_cases h : Agree (w.trans (Fin.natAddEmb m)) z z'
  · obtain ⟨h1, h2⟩ := hiff.1 h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, one_mul]
    rfl
  · rw [ite_eq_right h]
    by_cases h1 : (fun i => z (Fin.castAdd n i)) = (fun i => z' (Fin.castAdd n i))
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (hiff.2 ⟨h1, h2⟩), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

lemma reindex_mul_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix α α ℂ) : reindex e e A * reindex e e B = reindex e e (A * B) := by
  simp only [reindex_apply]
  exact submatrix_mul_equiv A B _ _ _

/-- An operator on the whole first register is `U ⊗ I`. -/
lemma embed_castAddEmb (U : Op m) :
    embed (Fin.castAddEmb n) U =
      reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) (U ⊗ₖ (1 : Op n)) := by
  rw [← Function.Embedding.refl_trans (Fin.castAddEmb n), embed_trans_castAdd, embed_refl]

/-- An operator on the whole second register is `I ⊗ U`. -/
lemma embed_natAddEmb (U : Op n) :
    embed (Fin.natAddEmb m) U =
      reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) ((1 : Op m) ⊗ₖ U) := by
  rw [← Function.Embedding.refl_trans (Fin.natAddEmb m), embed_trans_natAdd, embed_refl]

/-- `(A ⊗ B)(u ⊗ v) = Au ⊗ Bv` for two joined registers. -/
lemma act_reindex_kronecker (A : Op m) (B : Op n) (u : State m) (v : State n) :
    act (reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) (A ⊗ₖ B)) (tensor u v) =
      tensor (act A u) (act B v) := by
  ext z
  rw [act_apply, tensor_apply, act_apply, act_apply, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m n).symm _ _ fun z' => ?_
  rw [reindex_apply, submatrix_apply, kroneckerMap_apply, tensor_apply,
    Fin.appendEquiv_symm_apply, Fin.appendEquiv_symm_apply]
  ring

/-! ## The integer of a label -/

/-- `toNat` is Mathlib's base-2 encoding (least significant digit first) of the reversed label. -/
lemma toNat_eq (x : Qubits n) : toNat x = (finFunctionFinEquiv (x ∘ Fin.rev) : ℕ) := by
  rw [finFunctionFinEquiv_apply, toNat]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun ℓ => ?_
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, Fin.val_rev]
  congr 2
  omega

lemma toNat_lt (x : Qubits n) : toNat x < 2 ^ n := by
  rw [toNat_eq]
  exact (finFunctionFinEquiv (x ∘ Fin.rev)).isLt

lemma toNat_bijOn : Set.BijOn (toNat (n := n)) Set.univ (Set.Iio (2 ^ n)) := by
  refine ⟨fun x _ => toNat_lt x, fun x _ y _ h => ?_, fun j hj => ?_⟩
  · rw [toNat_eq, toNat_eq] at h
    have h' := finFunctionFinEquiv.injective (Fin.ext h)
    funext ℓ
    simpa using congrFun h' (Fin.rev ℓ)
  · refine ⟨finFunctionFinEquiv.symm ⟨j, hj⟩ ∘ Fin.rev, Set.mem_univ _, ?_⟩
    rw [toNat_eq]
    have : (finFunctionFinEquiv.symm ⟨j, hj⟩ ∘ Fin.rev) ∘ Fin.rev =
        finFunctionFinEquiv.symm (⟨j, hj⟩ : Fin (2 ^ n)) := by
      funext ℓ
      simp
    rw [this, Equiv.apply_symm_apply]

lemma toNat_append (x : Qubits m) (y : Qubits n) :
    toNat (Fin.append x y) = toNat x * 2 ^ n + toNat y := by
  rw [toNat, Fin.sum_univ_add, toNat, toNat, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.append_left, mul_assoc, ← pow_add]
    congr 2
    have := i.isLt
    simp only [Fin.val_castAdd]
    omega
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.append_right]
    congr 2
    simp only [Fin.val_natAdd]
    omega

/-! ## The claims `Register` and `Tensor` -/

theorem register : Register :=
  fun _ _ => ⟨toNat_bijOn, toNat_append, tensor_ket⟩

theorem tensor_claim : Tensor := by
  intro k m U V
  have h1 := embed_castAddEmb (n := m) U
  have h2 := embed_natAddEmb (m := k) V
  refine ⟨h1, h2, fun u v => ?_⟩
  rw [h1, h2, reindex_mul_reindex, ← mul_kronecker_mul, mul_one, one_mul, act_reindex_kronecker]

end

end QCertBench.CIRCUIT
