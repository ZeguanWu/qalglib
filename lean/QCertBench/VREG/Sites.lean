import QCertBench.VREG.Basic
import QCertBench.PAULI.Conj

/-!
# VREG: operators on vertices, `σ^U` and product states

* `place w U` is multiplicative, unital, `ᴴ`-compatible and linear, keeps unitaries unitary, and
  operators on disjoint vertices commute (through the bridge to CIRCUIT's `embed`, with PAULI's
  Pauli expansion for the commutation).
* `A^a` changes only the bit of `a`, and is the tensor product `siteProd` with `A` at `a`.
* `siteProd` multiplies factor by factor and is the product of its one-vertex factors in any
  order; `A^U` (HDERVB06 Eq. (9)) likewise.
* Product states: norm, basis states, and the action of `siteProd`.

It proves the claims `SiteOperators`, `SiteProducts` and `ProductStates`.
-/

namespace QCertBench.VREG

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

set_option linter.unusedSectionVars false

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Operators placed on vertices -/

section Place

variable {k : ℕ}

lemma place_one (w : Fin k ↪ V) : place w (1 : Op k) = 1 := by
  apply relabelOp_injective (Fintype.equivFin V)
  rw [relabelOp_place_fin, embed_one, relabelOp_one]

lemma place_mul (w : Fin k ↪ V) (U U' : Op k) : place w (U * U') = place w U * place w U' := by
  apply relabelOp_injective (Fintype.equivFin V)
  rw [relabelOp_mul, relabelOp_place_fin, relabelOp_place_fin, relabelOp_place_fin, embed_mul]

lemma place_conjTranspose (w : Fin k ↪ V) (U : Op k) : place w Uᴴ = (place w U)ᴴ := by
  apply relabelOp_injective (Fintype.equivFin V)
  rw [relabelOp_conjTranspose, relabelOp_place_fin, relabelOp_place_fin, embed_conjTranspose]

lemma place_add (w : Fin k ↪ V) (U U' : Op k) : place w (U + U') = place w U + place w U' := by
  apply relabelOp_injective (Fintype.equivFin V)
  rw [relabelOp_add, relabelOp_place_fin, relabelOp_place_fin, relabelOp_place_fin, embed_add]

lemma place_smul (w : Fin k ↪ V) (c : ℂ) (U : Op k) : place w (c • U) = c • place w U := by
  apply relabelOp_injective (Fintype.equivFin V)
  rw [relabelOp_smul, relabelOp_place_fin, relabelOp_place_fin, embed_smul]

lemma place_mem_unitaryGroup (w : Fin k ↪ V) {U : Op k} (hU : U ∈ unitaryGroup (Qubits k) ℂ) :
    place w U ∈ unitaryGroup (VQubits V) ℂ := by
  rw [relabelOp_mem_unitaryGroup_iff (Fintype.equivFin V), relabelOp_place_fin]
  exact embed_mem_unitaryGroup _ hU

/-- Operators on disjoint wires commute (CIRCUIT's `embed`; PAULI's Pauli expansion). -/
lemma embed_commute_of_disjoint {n k' : ℕ} (w : Fin k ↪ Fin n) (w' : Fin k' ↪ Fin n)
    (h : ∀ i j, w i ≠ w' j) (U : Op k) (U' : Op k') :
    embed w U * embed w' U' = embed w' U' * embed w U := by
  rw [pauli_expansion U', embed_smul, embed_sum, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [embed_smul, mul_smul_comm, smul_mul_assoc, embed_pauliString, embed_commute w U]
  intro i
  exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => h i j hj.symm

lemma place_commute {k' : ℕ} (w : Fin k ↪ V) (w' : Fin k' ↪ V) (h : ∀ i j, w i ≠ w' j)
    (U : Op k) (U' : Op k') : Commute (place w U) (place w' U') := by
  apply relabelOp_injective (Fintype.equivFin V)
  rw [relabelOp_mul, relabelOp_mul, relabelOp_place_fin, relabelOp_place_fin]
  exact embed_commute_of_disjoint _ _ (fun i j hij => h i j ((Fintype.equivFin V).injective hij)) U U'

end Place

/-! ## One vertex: `A^a` -/

lemma onSite_apply (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : VQubits V) :
    onSite a A x y = if ∀ b, b ≠ a → x b = y b then A (x a) (y a) else 0 := by
  simp only [onSite, place, Matrix.of_apply]
  refine if_congr ⟨fun h b hb => h b fun _ hi => hb hi.symm, fun h b hb => h b fun hba => ?_⟩
    rfl rfl
  exact hb 0 hba.symm

lemma onSite_one (a : V) : onSite a 1 = 1 := by
  rw [onSite, op1_one, place_one]

lemma onSite_mul (a : V) (A A' : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite a (A * A') = onSite a A * onSite a A' := by
  rw [onSite, op1_mul, place_mul]
  rfl

lemma onSite_conjTranspose (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite a Aᴴ = (onSite a A)ᴴ := by
  rw [onSite, op1_conjTranspose, place_conjTranspose]
  rfl

lemma onSite_add (a : V) (A A' : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite a (A + A') = onSite a A + onSite a A' := by
  ext x y
  simp only [onSite_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma onSite_smul (a : V) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite a (c • A) = c • onSite a A := by
  ext x y
  simp only [onSite_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma onSite_mem_unitaryGroup (a : V) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * Aᴴ = 1) :
    onSite a A ∈ unitaryGroup (VQubits V) ℂ :=
  place_mem_unitaryGroup _ (op1_mem_unitaryGroup hA)

lemma onSite_commute {a b : V} (hab : a ≠ b) (A A' : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (onSite a A) (onSite b A') :=
  place_commute _ _ (fun _ _ h => hab h) _ _

lemma vact_onSite_vket (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) (x : VQubits V) :
    vact (onSite a A) (vket x) = ∑ c : Fin 2, A c (x a) • vket (Function.update x a c) := by
  rw [vact_vket]
  ext x'
  simp only [onSite_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    vket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : ∀ b, b ≠ a → x' b = x b
  · rw [ite_eq_left h, Finset.sum_eq_single (x' a)]
    · rw [ite_eq_left]
      funext b
      by_cases hb : b = a
      · subst hb
        simp
      · simp [hb, h b hb]
    · intro c _ hc
      rw [ite_eq_right]
      intro heq
      apply hc
      rw [heq]
      simp
    · simp
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    rw [ite_eq_right]
    rintro rfl
    exact h fun b hb => by simp [hb]

theorem siteOperators : SiteOperators.{u} := by
  intro V _ _
  exact ⟨fun _ w => ⟨place_one w, place_mul w, place_conjTranspose w,
      fun _ => place_mem_unitaryGroup w, fun _ w' h U U' => place_commute w w' h U U'⟩,
    vact_onSite_vket, onSite_one, onSite_mul, onSite_conjTranspose,
    fun _ _ hab A A' => onSite_commute hab A A'⟩

/-! ## Tensor products of one-qubit operators -/

lemma siteProd_apply (B : V → Matrix (Fin 2) (Fin 2) ℂ) (x y : VQubits V) :
    siteProd B x y = ∏ a, B a (x a) (y a) :=
  rfl

lemma siteProd_mul (B B' : V → Matrix (Fin 2) (Fin 2) ℂ) :
    siteProd B * siteProd B' = siteProd fun a => B a * B' a := by
  ext x z
  simp only [Matrix.mul_apply, siteProd_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma siteProd_one : siteProd (fun _ : V => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  rw [siteProd_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma siteProd_conjTranspose (B : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (siteProd B)ᴴ = siteProd fun a => (B a)ᴴ := by
  ext x y
  simp [siteProd_apply, conjTranspose_apply, star_prod]

lemma siteProd_congr {B B' : V → Matrix (Fin 2) (Fin 2) ℂ} (h : ∀ a, B a = B' a) :
    siteProd B = siteProd B' := by
  rw [funext h]

/-- `A^a` is the tensor product with `A` at `a` and `1` elsewhere. -/
lemma onSite_eq_siteProd (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite a A = siteProd (Function.update (fun _ => 1) a A) := by
  ext x y
  rw [onSite_apply, siteProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    Function.update_self]
  have hrest : ∀ b ∈ Finset.univ.erase a,
      Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) a A b (x b) (y b) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (x b) (y b) := fun b hb => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [Finset.prod_congr rfl hrest]
  by_cases h : ∀ b, b ≠ a → x b = y b
  · rw [ite_eq_left h, Finset.prod_eq_one fun b hb => by
      rw [h b (Finset.ne_of_mem_erase hb), Matrix.one_apply_eq], mul_one]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨b, hb, hne⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩) (by simp [hne]),
      mul_zero]

/-- The product of `B_a^a` along a list without repetitions is the tensor product with `B_a` on the
vertices of the list and `1` elsewhere. -/
lemma list_prod_onSite (B : V → Matrix (Fin 2) (Fin 2) ℂ) (l : List V) (hl : l.Nodup) :
    (l.map fun a => onSite a (B a)).prod = siteProd fun b => if b ∈ l then B b else 1 := by
  induction l with
  | nil => simp [siteProd_one]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2, onSite_eq_siteProd, siteProd_mul]
    refine siteProd_congr fun b => ?_
    by_cases hb : b = a
    · subst hb
      simp [hl.1]
    · simp [hb]

lemma siteProd_eq_list_prod (B : V → Matrix (Fin 2) (Fin 2) ℂ) (l : List V) (hl : l.Nodup)
    (hall : ∀ a, a ∈ l) : siteProd B = (l.map fun a => onSite a (B a)).prod := by
  rw [list_prod_onSite B l hl]
  exact siteProd_congr fun b => by simp [hall b]

lemma onSet_eq_list_prod (U : Finset V) (A : Matrix (Fin 2) (Fin 2) ℂ) (l : List V) (hl : l.Nodup)
    (hU : ∀ a, a ∈ l ↔ a ∈ U) : onSet U A = (l.map fun b => onSite b A).prod := by
  rw [list_prod_onSite (fun _ => A) l hl, onSet]
  exact siteProd_congr fun b => by simp [hU b]

lemma onSet_empty (A : Matrix (Fin 2) (Fin 2) ℂ) : onSet (∅ : Finset V) A = 1 := by
  rw [onSet]
  simp only [Finset.notMem_empty, ite_false]
  exact siteProd_one

lemma onSet_singleton (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) : onSet {a} A = onSite a A := by
  rw [onSet, onSite_eq_siteProd]
  refine siteProd_congr fun b => ?_
  by_cases hb : b = a
  · subst hb
    simp
  · simp [hb]

lemma onSet_insert {U : Finset V} {b : V} (hb : b ∉ U) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onSet (insert b U) A = onSite b A * onSet U A := by
  rw [onSet, onSet, onSite_eq_siteProd, siteProd_mul]
  refine siteProd_congr fun c => ?_
  by_cases hc : c = b
  · subst hc
    simp [hb]
  · simp [hc]

/-- `A^U A^{U'} = A^{U ∆ U'}` for `A² = 1`, for example a Pauli matrix (HDERVB06 §1.2: sets as
binary vectors). -/
lemma onSet_mul_onSet {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * A = 1) (U U' : Finset V) :
    onSet U A * onSet U' A = onSet (symmDiff U U') A := by
  rw [onSet, onSet, onSet, siteProd_mul]
  refine siteProd_congr fun b => ?_
  by_cases h : b ∈ U <;> by_cases h' : b ∈ U' <;> simp [h, h', Finset.mem_symmDiff, hA]

theorem siteProducts : SiteProducts.{u} := by
  intro V _ _
  exact ⟨siteProd_mul, siteProd_one, siteProd_conjTranspose, siteProd_eq_list_prod,
    onSet_eq_list_prod, onSet_empty, onSet_singleton⟩

/-! ## Product states -/

lemma prodState_apply (φ : V → State 1) (x : VQubits V) : prodState φ x = ∏ a, φ a ![x a] :=
  rfl

/-- A sum over the labels of one qubit is a sum over the bits. -/
lemma sum_qubits_one {M : Type*} [AddCommMonoid M] (f : Qubits 1 → M) :
    ∑ y, f y = ∑ c : Fin 2, f ![c] := by
  rw [← qubit1Equiv.sum_comp]
  simp only [qubit1Equiv_apply]

lemma norm_prodState (φ : V → State 1) : ‖prodState φ‖ = ∏ a, ‖φ a‖ := by
  have h : ‖prodState φ‖ ^ 2 = (∏ a, ‖φ a‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.prod_pow]
    simp_rw [EuclideanSpace.norm_sq_eq, sum_qubits_one]
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, prodState_apply, norm_prod, Finset.prod_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).1 h

lemma prodState_ket (x : VQubits V) : prodState (fun a => ket ![x a]) = vket x := by
  ext y
  rw [prodState_apply, vket_apply]
  simp only [ket_apply, vec1_inj]
  by_cases h : y = x
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

lemma vact_siteProd_prodState (B : V → Matrix (Fin 2) (Fin 2) ℂ) (φ : V → State 1) :
    vact (siteProd B) (prodState φ) = prodState fun a => act (op1 (B a)) (φ a) := by
  ext x
  rw [vact_apply, prodState_apply]
  simp only [act_apply, sum_qubits_one, op1_apply, siteProd_apply, prodState_apply,
    ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]

theorem productStates : ProductStates.{u} := by
  intro V _ _
  exact ⟨norm_prodState, prodState_ket, vact_siteProd_prodState⟩

end

end QCertBench.VREG
