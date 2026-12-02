import QCertBench.VREG.Sites

/-!
# VREG: two registers side by side, partitions and post-measurement states

On the disjoint union `A ⊕ B` of two vertex sets:
* sums over labels split into double sums; `vtensor`, `opTensor` in coordinates;
* `𝓗_A ⊗ 𝓗_B ≅ 𝓗_{A⊕B}` (Mathlib's tensor product), inner products multiply, kets join,
  `P ⊗ Q` acts factor by factor;
* the partial bras: `(1 ⊗ |φ⟩⟨φ|)ψ = ⟨φ|_B ψ ⊗ φ`, adjointness, and CIRCUIT's Born rule for a
  measurement of one side in an orthonormal basis;
* the splits `splitEquiv`, `vertexSplit`, `addQubitEquiv`, and operators across a split.

It proves the claims `TensorSplit`, `Partition`, `PostMeasurement`, `Splits` and `SplitOperators`.
-/

namespace QCertBench.VREG

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY
open scoped InnerProductSpace TensorProduct ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

universe u v w

variable {A : Type u} {B : Type v} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-! ## Labels of a sum -/

/-- A sum over the labels of `A ⊕ B` is a double sum over the labels of `A` and of `B`. -/
lemma sum_labels_sum {M : Type*} [AddCommMonoid M] (f : VQubits (A ⊕ B) → M) :
    ∑ z, f z = ∑ x : VQubits A, ∑ y : VQubits B, f (Sum.elim x y) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B (Fin 2)) _ _ fun z => by
    simp [Equiv.sumArrowEquivProdArrow, Sum.elim_comp_inl_inr]

lemma elim_eq_iff (x x' : VQubits A) (y y' : VQubits B) :
    (Sum.elim x y : VQubits (A ⊕ B)) = Sum.elim x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨funext fun a => congrFun h (Sum.inl a), funext fun b => congrFun h (Sum.inr b)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma vtensor_apply (u : VState A) (v : VState B) (z : VQubits (A ⊕ B)) :
    vtensor u v z = u (fun a => z (Sum.inl a)) * v fun b => z (Sum.inr b) :=
  rfl

lemma vtensor_apply_elim (u : VState A) (v : VState B) (x : VQubits A) (y : VQubits B) :
    vtensor u v (Sum.elim x y) = u x * v y :=
  rfl

lemma opTensor_apply_elim (P : VOp A) (Q : VOp B) (x x' : VQubits A) (y y' : VQubits B) :
    opTensor P Q (Sum.elim x y) (Sum.elim x' y') = P x x' * Q y y' :=
  rfl

/-- Two operators on `A ⊕ B` are equal if they agree on all pairs of joined labels. -/
lemma op_ext_elim {M N : VOp (A ⊕ B)}
    (h : ∀ (x x' : VQubits A) (y y' : VQubits B),
      M (Sum.elim x y) (Sum.elim x' y') = N (Sum.elim x y) (Sum.elim x' y')) : M = N := by
  ext z z'
  rw [← Sum.elim_comp_inl_inr z, ← Sum.elim_comp_inl_inr z']
  exact h _ _ _ _

lemma state_ext_elim {ψ φ : VState (A ⊕ B)}
    (h : ∀ (x : VQubits A) (y : VQubits B), ψ (Sum.elim x y) = φ (Sum.elim x y)) : ψ = φ := by
  ext z
  rw [← Sum.elim_comp_inl_inr z]
  exact h _ _

/-! ## Tensor products of states and operators -/

lemma vtensor_add_left (u u' : VState A) (v : VState B) :
    vtensor (u + u') v = vtensor u v + vtensor u' v := by
  ext z
  simp only [vtensor_apply, PiLp.add_apply]
  ring

lemma vtensor_add_right (u : VState A) (v v' : VState B) :
    vtensor u (v + v') = vtensor u v + vtensor u v' := by
  ext z
  simp only [vtensor_apply, PiLp.add_apply]
  ring

lemma vtensor_smul_left (c : ℂ) (u : VState A) (v : VState B) :
    vtensor (c • u) v = c • vtensor u v := by
  ext z
  simp only [vtensor_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma vtensor_smul_right (c : ℂ) (u : VState A) (v : VState B) :
    vtensor u (c • v) = c • vtensor u v := by
  ext z
  simp only [vtensor_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `vtensor` as a bilinear map. -/
def vtensorₗ : VState A →ₗ[ℂ] VState B →ₗ[ℂ] VState (A ⊕ B) :=
  LinearMap.mk₂ ℂ vtensor vtensor_add_left vtensor_smul_left vtensor_add_right vtensor_smul_right

lemma vtensorₗ_apply (u : VState A) (v : VState B) : vtensorₗ u v = vtensor u v :=
  rfl

lemma vtensor_vket (x : VQubits A) (y : VQubits B) :
    vtensor (vket x) (vket y) = vket (Sum.elim x y) := by
  refine state_ext_elim fun x' y' => ?_
  rw [vtensor_apply_elim, vket_apply, vket_apply, vket_apply]
  by_cases hx : x' = x <;> by_cases hy : y' = y <;> simp [hx, hy, elim_eq_iff]

lemma inner_vtensor (u u' : VState A) (v v' : VState B) :
    ⟪vtensor u v, vtensor u' v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [sum_labels_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [vtensor_apply_elim, vtensor_apply_elim, map_mul]
  ring

lemma norm_vtensor (u : VState A) (v : VState B) : ‖vtensor u v‖ = ‖u‖ * ‖v‖ := by
  have h : (‖vtensor u v‖ ^ 2 : ℝ) = (‖u‖ * ‖v‖) ^ 2 := by
    have := inner_vtensor u u v v
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    exact_mod_cast (by rw [mul_pow]; exact_mod_cast this)
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h

lemma opTensor_apply (P : VOp A) (Q : VOp B) (z z' : VQubits (A ⊕ B)) :
    opTensor P Q z z' =
      P (fun a => z (Sum.inl a)) (fun a => z' (Sum.inl a)) *
        Q (fun b => z (Sum.inr b)) fun b => z' (Sum.inr b) :=
  rfl

lemma vact_opTensor_vtensor (P : VOp A) (Q : VOp B) (u : VState A) (v : VState B) :
    vact (opTensor P Q) (vtensor u v) = vtensor (vact P u) (vact Q v) := by
  refine state_ext_elim fun x y => ?_
  rw [vact_apply, sum_labels_sum, vtensor_apply_elim, vact_apply, vact_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [opTensor_apply_elim, vtensor_apply_elim]
  ring

lemma opTensor_one : opTensor (1 : VOp A) (1 : VOp B) = 1 := by
  refine op_ext_elim fun x x' y y' => ?_
  rw [opTensor_apply_elim, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy, elim_eq_iff]

lemma opTensor_mul (P P' : VOp A) (Q Q' : VOp B) :
    opTensor P Q * opTensor P' Q' = opTensor (P * P') (Q * Q') := by
  refine op_ext_elim fun x x' y y' => ?_
  rw [Matrix.mul_apply, sum_labels_sum, opTensor_apply_elim, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [opTensor_apply_elim, opTensor_apply_elim]
  ring

lemma opTensor_conjTranspose (P : VOp A) (Q : VOp B) : (opTensor P Q)ᴴ = opTensor Pᴴ Qᴴ := by
  refine op_ext_elim fun x x' y y' => ?_
  rw [conjTranspose_apply, opTensor_apply_elim, opTensor_apply_elim, conjTranspose_apply,
    conjTranspose_apply, star_mul']

lemma opTensor_add_right (P : VOp A) (Q Q' : VOp B) :
    opTensor P (Q + Q') = opTensor P Q + opTensor P Q' := by
  refine op_ext_elim fun x x' y y' => ?_
  simp only [Matrix.add_apply, opTensor_apply_elim]
  ring

lemma opTensor_add_left (P P' : VOp A) (Q : VOp B) :
    opTensor (P + P') Q = opTensor P Q + opTensor P' Q := by
  refine op_ext_elim fun x x' y y' => ?_
  simp only [Matrix.add_apply, opTensor_apply_elim]
  ring

lemma opTensor_sum_right (P : VOp A) {ι : Type*} (s : Finset ι) (Q : ι → VOp B) :
    opTensor P (∑ i ∈ s, Q i) = ∑ i ∈ s, opTensor P (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine op_ext_elim fun x x' y y' => ?_
    simp [opTensor_apply_elim]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, opTensor_add_right, ih]

lemma opTensor_sum_left {ι : Type*} (s : Finset ι) (P : ι → VOp A) (Q : VOp B) :
    opTensor (∑ i ∈ s, P i) Q = ∑ i ∈ s, opTensor (P i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine op_ext_elim fun x x' y y' => ?_
    simp [opTensor_apply_elim]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, opTensor_add_left, ih]

/-- The tensor product of two tensor products of one-qubit operators. -/
lemma opTensor_siteProd (B₁ : A → Matrix (Fin 2) (Fin 2) ℂ) (B₂ : B → Matrix (Fin 2) (Fin 2) ℂ) :
    opTensor (siteProd B₁) (siteProd B₂) = siteProd (Sum.elim B₁ B₂) := by
  ext z z'
  rw [opTensor_apply, siteProd_apply, siteProd_apply, siteProd_apply, Fintype.prod_sum_type]
  rfl

/-! ## `𝓗_A ⊗ 𝓗_B ≅ 𝓗_{A⊕B}` -/

/-- The linear isomorphism from Mathlib's tensor product, sending basis tensors to basis states. -/
def tensorEquiv : VState A ⊗[ℂ] VState B ≃ₗ[ℂ] VState (A ⊕ B) :=
  ((EuclideanSpace.basisFun (VQubits A) ℂ).toBasis.tensorProduct
      (EuclideanSpace.basisFun (VQubits B) ℂ).toBasis).equiv
    (EuclideanSpace.basisFun (VQubits (A ⊕ B)) ℂ).toBasis
    (Equiv.sumArrowEquivProdArrow A B (Fin 2)).symm

lemma tensorEquiv_eq_lift :
    (tensorEquiv (A := A) (B := B)).toLinearMap = TensorProduct.lift vtensorₗ := by
  refine ((EuclideanSpace.basisFun (VQubits A) ℂ).toBasis.tensorProduct
      (EuclideanSpace.basisFun (VQubits B) ℂ).toBasis).ext fun p => ?_
  rw [LinearEquiv.coe_toLinearMap, tensorEquiv, Module.Basis.equiv_apply, Module.Basis.tensorProduct_apply,
    TensorProduct.lift.tmul, vtensorₗ_apply]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [← vket, ← vket, ← vket, vtensor_vket]
  rfl

lemma tensorEquiv_tmul (u : VState A) (v : VState B) : tensorEquiv (u ⊗ₜ v) = vtensor u v := by
  have := LinearMap.congr_fun (tensorEquiv_eq_lift (A := A) (B := B)) (u ⊗ₜ v)
  rw [LinearEquiv.coe_toLinearMap, TensorProduct.lift.tmul, vtensorₗ_apply] at this
  exact this

theorem tensorSplit : TensorSplit.{u, v} := by
  intro A B _ _ _ _
  exact ⟨⟨tensorEquiv, tensorEquiv_tmul⟩, inner_vtensor, vtensor_vket, vact_opTensor_vtensor,
    opTensor_one, opTensor_mul, opTensor_conjTranspose⟩

theorem partition : Partition.{u} := by
  intro V _ _ S
  refine ⟨tensorEquiv.trans (relabel (splitEquiv S)).toLinearEquiv, fun u v => ?_,
    fun u u' v v' => ?_⟩
  · rw [LinearEquiv.trans_apply, tensorEquiv_tmul]
    rfl
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, tensorEquiv_tmul, tensorEquiv_tmul]
    change ⟪relabel _ _, relabel _ _⟫_ℂ = _
    rw [LinearIsometryEquiv.inner_map_map, inner_vtensor]

/-! ## Partial bras and post-measurement states -/

lemma braR_apply (φ : VState B) (ψ : VState (A ⊕ B)) (x : VQubits A) :
    braR φ ψ x = ∑ y, star (φ y) * ψ (Sum.elim x y) :=
  rfl

lemma braL_apply (φ : VState A) (ψ : VState (A ⊕ B)) (y : VQubits B) :
    braL φ ψ y = ∑ x, star (φ x) * ψ (Sum.elim x y) :=
  rfl

lemma braR_add (φ : VState B) (ψ ψ' : VState (A ⊕ B)) :
    braR φ (ψ + ψ') = braR φ ψ + braR φ ψ' := by
  ext x
  simp only [braR_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

lemma braR_smul (φ : VState B) (c : ℂ) (ψ : VState (A ⊕ B)) :
    braR φ (c • ψ) = c • braR φ ψ := by
  ext x
  simp only [braR_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma braL_add (φ : VState A) (ψ ψ' : VState (A ⊕ B)) :
    braL φ (ψ + ψ') = braL φ ψ + braL φ ψ' := by
  ext y
  simp only [braL_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

lemma braL_smul (φ : VState A) (c : ℂ) (ψ : VState (A ⊕ B)) :
    braL φ (c • ψ) = c • braL φ ψ := by
  ext y
  simp only [braL_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `⟨φ|_B` as a linear map. -/
def braRₗ (φ : VState B) : VState (A ⊕ B) →ₗ[ℂ] VState A where
  toFun := braR φ
  map_add' := braR_add φ
  map_smul' := braR_smul φ

/-- `⟨φ|_A` as a linear map. -/
def braLₗ (φ : VState A) : VState (A ⊕ B) →ₗ[ℂ] VState B where
  toFun := braL φ
  map_add' := braL_add φ
  map_smul' := braL_smul φ

lemma braR_vtensor (φ : VState B) (u : VState A) (v : VState B) :
    braR φ (vtensor u v) = ⟪φ, v⟫_ℂ • u := by
  ext x
  simp only [braR_apply, vtensor_apply_elim, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [RCLike.star_def]; ring

lemma braL_vtensor (φ : VState A) (u : VState A) (v : VState B) :
    braL φ (vtensor u v) = ⟪φ, u⟫_ℂ • v := by
  ext y
  simp only [braL_apply, vtensor_apply_elim, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [RCLike.star_def]; ring

lemma braR_vket (y : VQubits B) (ψ : VState (A ⊕ B)) (x : VQubits A) :
    braR (vket y) ψ x = ψ (Sum.elim x y) := by
  rw [braR_apply, Finset.sum_eq_single y]
  · simp [vket_apply]
  · intro y' _ hy'
    simp [vket_apply, hy']
  · simp

lemma braL_vket (x : VQubits A) (ψ : VState (A ⊕ B)) (y : VQubits B) :
    braL (vket x) ψ y = ψ (Sum.elim x y) := by
  rw [braL_apply, Finset.sum_eq_single x]
  · simp [vket_apply]
  · intro x' _ hx'
    simp [vket_apply, hx']
  · simp

lemma vact_opTensor_one_ketbra (φ : VState B) (ψ : VState (A ⊕ B)) :
    vact (opTensor (1 : VOp A) (ketbra φ)) ψ = vtensor (braR φ ψ) φ := by
  refine state_ext_elim fun x y => ?_
  rw [vact_apply, sum_labels_sum, vtensor_apply_elim, braR_apply, Finset.sum_eq_single x]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [opTensor_apply_elim, Matrix.one_apply_eq, ketbra]
    simp only [Matrix.of_apply]
    ring
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun y' _ => by
      rw [opTensor_apply_elim, Matrix.one_apply_ne (Ne.symm hx')]
      ring
  · simp

lemma vact_opTensor_ketbra_one (φ : VState A) (ψ : VState (A ⊕ B)) :
    vact (opTensor (ketbra φ) (1 : VOp B)) ψ = vtensor φ (braL φ ψ) := by
  refine state_ext_elim fun x y => ?_
  rw [vact_apply, sum_labels_sum, vtensor_apply_elim, braL_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [opTensor_apply_elim, Matrix.one_apply_eq, ketbra]
    simp only [Matrix.of_apply]
    ring
  · intro y' _ hy'
    rw [opTensor_apply_elim, Matrix.one_apply_ne (Ne.symm hy')]
    ring
  · simp

lemma inner_vtensor_left (φ : VState B) (χ : VState A) (ψ : VState (A ⊕ B)) :
    ⟪vtensor χ φ, ψ⟫_ℂ = ⟪χ, braR φ ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [sum_labels_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [braR_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [vtensor_apply_elim, map_mul, RCLike.star_def]
  ring

lemma inner_vtensor_right (φ : VState A) (χ : VState B) (ψ : VState (A ⊕ B)) :
    ⟪vtensor φ χ, ψ⟫_ℂ = ⟪χ, braL φ ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [sum_labels_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [braL_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [vtensor_apply_elim, map_mul, RCLike.star_def]
  ring

/-! ### Measuring one side in an orthonormal basis -/

section Measure

variable {ι : Type*}

lemma ketbra_mul_ketbra (φ : EuclideanSpace ℂ ι) [Fintype ι] :
    ketbra φ * ketbra φ = ((‖φ‖ ^ 2 : ℝ) : ℂ) • ketbra φ := by
  ext x y
  simp only [Matrix.mul_apply, ketbra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have h : ((‖φ‖ ^ 2 : ℝ) : ℂ) = ∑ z, φ z * star (φ z) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [RCLike.star_def, Complex.mul_conj']
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

lemma ketbra_conjTranspose (φ : EuclideanSpace ℂ ι) : (ketbra φ)ᴴ = ketbra φ := by
  ext x y
  simp [ketbra, conjTranspose_apply, mul_comm]

/-- The completeness relation `∑_m |b_m⟩⟨b_m| = 1` of an orthonormal basis. -/
lemma sum_ketbra_basis [Fintype ι] [DecidableEq ι] {M : Type*} [Fintype M]
    (b : OrthonormalBasis M ℂ (EuclideanSpace ℂ ι)) : ∑ m, ketbra (b m) = 1 := by
  ext x y
  have h := congrArg (fun ψ : EuclideanSpace ℂ ι => ψ x)
    (b.sum_repr' (EuclideanSpace.single y (1 : ℂ)))
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, one_mul, PiLp.single_apply] at h
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [ketbra, Matrix.of_apply]
  rw [← h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [RCLike.star_def]
  ring

lemma isStarProjection_vact {V : Type*} [Fintype V] [DecidableEq V] {P : VOp V}
    (h1 : P * P = P) (h2 : Pᴴ = P) : IsStarProjection (vact P) := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← vact_mul, h1]
  · rw [IsSelfAdjoint, star_vact, h2]

lemma isProjMeas_vact_ketbra_right {M : Type*} [Fintype M]
    (b : OrthonormalBasis M ℂ (VState B)) :
    IsProjMeas (fun m => vact (opTensor (1 : VOp A) (ketbra (b m)))) := by
  refine ⟨fun m => isStarProjection_vact ?_ ?_, ?_⟩
  · rw [opTensor_mul, one_mul, ketbra_mul_ketbra, b.orthonormal.1 m]
    simp
  · rw [opTensor_conjTranspose, conjTranspose_one, ketbra_conjTranspose]
  · rw [← vact_sum, ← opTensor_sum_right, sum_ketbra_basis, opTensor_one, vact_one]

lemma isProjMeas_vact_ketbra_left {M : Type*} [Fintype M]
    (b : OrthonormalBasis M ℂ (VState A)) :
    IsProjMeas (fun m => vact (opTensor (ketbra (b m)) (1 : VOp B))) := by
  refine ⟨fun m => isStarProjection_vact ?_ ?_, ?_⟩
  · rw [opTensor_mul, one_mul, ketbra_mul_ketbra, b.orthonormal.1 m]
    simp
  · rw [opTensor_conjTranspose, conjTranspose_one, ketbra_conjTranspose]
  · rw [← vact_sum, ← opTensor_sum_left, sum_ketbra_basis, opTensor_one, vact_one]

/-- For a projective measurement, the probabilities add up to `‖ψ‖²`. -/
lemma sum_prob_of_isProjMeas {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {M : Type*} [Fintype M] {P : M → E →L[ℂ] E} (hP : IsProjMeas P) (φ : E) :
    ∑ m, prob P φ m = ‖φ‖ ^ 2 := by
  have hprob : ∀ m, prob P φ m = RCLike.re ⟪φ, P m φ⟫_ℂ := fun m => by
    rw [starProj_inner_apply_self (hP.1 m), inner_self_eq_norm_sq, prob]
  simp_rw [hprob, ← map_sum, ← inner_sum, ← _root_.sum_apply, hP.2,
    one_apply_eq_self, inner_self_eq_norm_sq]

lemma postMeasurement_right {M : Type*} [Fintype M] (b : OrthonormalBasis M ℂ (VState B))
    (ψ : VState (A ⊕ B)) :
    IsProjMeas (fun m => vact (opTensor (1 : VOp A) (ketbra (b m)))) ∧
    (∀ m, prob (fun m => vact (opTensor (1 : VOp A) (ketbra (b m)))) ψ m =
      ‖braR (b m) ψ‖ ^ 2) ∧
    ∑ m, ‖braR (b m) ψ‖ ^ 2 = ‖ψ‖ ^ 2 ∧
    ∀ m, post (fun m => vact (opTensor (1 : VOp A) (ketbra (b m)))) ψ m =
      vtensor (((‖braR (b m) ψ‖ : ℂ))⁻¹ • braR (b m) ψ) (b m) := by
  have hP := isProjMeas_vact_ketbra_right (A := A) b
  have hprob : ∀ m, prob (fun m => vact (opTensor (1 : VOp A) (ketbra (b m)))) ψ m =
      ‖braR (b m) ψ‖ ^ 2 := fun m => by
    rw [prob, vact_opTensor_one_ketbra, norm_vtensor, b.orthonormal.1 m, mul_one]
  refine ⟨hP, hprob, ?_, fun m => ?_⟩
  · rw [← sum_prob_of_isProjMeas hP ψ]
    exact Finset.sum_congr rfl fun m _ => (hprob m).symm
  · rw [post, vact_opTensor_one_ketbra, norm_vtensor, b.orthonormal.1 m, mul_one,
      vtensor_smul_left]

lemma postMeasurement_left {M : Type*} [Fintype M] (b : OrthonormalBasis M ℂ (VState A))
    (ψ : VState (A ⊕ B)) :
    IsProjMeas (fun m => vact (opTensor (ketbra (b m)) (1 : VOp B))) ∧
    (∀ m, prob (fun m => vact (opTensor (ketbra (b m)) (1 : VOp B))) ψ m =
      ‖braL (b m) ψ‖ ^ 2) ∧
    ∑ m, ‖braL (b m) ψ‖ ^ 2 = ‖ψ‖ ^ 2 ∧
    ∀ m, post (fun m => vact (opTensor (ketbra (b m)) (1 : VOp B))) ψ m =
      vtensor (b m) (((‖braL (b m) ψ‖ : ℂ))⁻¹ • braL (b m) ψ) := by
  have hP := isProjMeas_vact_ketbra_left (B := B) b
  have hprob : ∀ m, prob (fun m => vact (opTensor (ketbra (b m)) (1 : VOp B))) ψ m =
      ‖braL (b m) ψ‖ ^ 2 := fun m => by
    rw [prob, vact_opTensor_ketbra_one, norm_vtensor, b.orthonormal.1 m, one_mul]
  refine ⟨hP, hprob, ?_, fun m => ?_⟩
  · rw [← sum_prob_of_isProjMeas hP ψ]
    exact Finset.sum_congr rfl fun m _ => (hprob m).symm
  · rw [post, vact_opTensor_ketbra_one, norm_vtensor, b.orthonormal.1 m, one_mul,
      vtensor_smul_right]

end Measure

theorem postMeasurement : PostMeasurement.{u, v} := by
  intro A B _ _ _ _
  exact ⟨vact_opTensor_one_ketbra, vact_opTensor_ketbra_one, inner_vtensor_left,
    inner_vtensor_right, fun _ _ b ψ => postMeasurement_right b ψ,
    fun _ _ b ψ => postMeasurement_left b ψ⟩

/-! ## The splits of a vertex set -/

section Splits

variable {V : Type u} [Fintype V] [DecidableEq V]

@[simp] lemma splitEquiv_inl (S : Finset V) (a : {a // a ∈ S}) : splitEquiv S (Sum.inl a) = a.1 :=
  rfl

@[simp] lemma splitEquiv_inr (S : Finset V) (b : {a // a ∉ S}) : splitEquiv S (Sum.inr b) = b.1 :=
  rfl

@[simp] lemma vertexSplit_inl (a : V) (b : {b // b ≠ a}) : vertexSplit a (Sum.inl b) = b.1 :=
  rfl

@[simp] lemma vertexSplit_inr (a : V) (j : Fin 1) : vertexSplit a (Sum.inr j) = a :=
  rfl

@[simp] lemma addQubitEquiv_inl {S T : Finset V} {i : V} (hi : i ∉ S) (hT : T = insert i S)
    (a : {a // a ∈ S}) : (addQubitEquiv hi hT (Sum.inl a)).1 = a.1 :=
  rfl

@[simp] lemma addQubitEquiv_inr {S T : Finset V} {i : V} (hi : i ∉ S) (hT : T = insert i S)
    (j : Fin 1) : (addQubitEquiv hi hT (Sum.inr j)).1 = i :=
  rfl

@[simp] lemma sitePair_zero (a b : V) (h : a ≠ b) : sitePair a b h 0 = a :=
  rfl

@[simp] lemma sitePair_one (a b : V) (h : a ≠ b) : sitePair a b h 1 = b :=
  rfl

theorem splits : Splits.{u} := by
  intro V _ _
  exact ⟨splitEquiv_inl, splitEquiv_inr, vertexSplit_inl, vertexSplit_inr,
    fun _ _ _ hi hT => ⟨addQubitEquiv_inl hi hT, addQubitEquiv_inr hi hT⟩⟩

end Splits

/-! ## Operators across a split -/

section SplitOps

variable {C : Type w} [Fintype C] [DecidableEq C]

lemma relabelOp_opTensor_siteProd (E : A ⊕ B ≃ C) (B₁ : A → Matrix (Fin 2) (Fin 2) ℂ)
    (B₂ : B → Matrix (Fin 2) (Fin 2) ℂ) :
    relabelOp E (opTensor (siteProd B₁) (siteProd B₂)) =
      siteProd fun c => Sum.elim B₁ B₂ (E.symm c) := by
  rw [opTensor_siteProd, relabelOp_siteProd]

lemma relabelOp_opTensor_onSite_one (E : A ⊕ B ≃ C) (a : A) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    relabelOp E (opTensor (onSite a M) 1) = onSite (E (Sum.inl a)) M := by
  rw [onSite_eq_siteProd, ← siteProd_one, relabelOp_opTensor_siteProd, onSite_eq_siteProd]
  refine siteProd_congr fun c => ?_
  by_cases hc : c = E (Sum.inl a)
  · subst hc
    simp
  · rw [Function.update_of_ne hc]
    rcases h : E.symm c with a' | b'
    · have ha' : a' ≠ a := fun h' => hc (by rw [← h', ← h, Equiv.apply_symm_apply])
      simp [Function.update_of_ne ha']
    · rfl

lemma relabelOp_opTensor_one_onSite (E : A ⊕ B ≃ C) (b : B) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    relabelOp E (opTensor 1 (onSite b M)) = onSite (E (Sum.inr b)) M := by
  rw [onSite_eq_siteProd, ← siteProd_one, relabelOp_opTensor_siteProd, onSite_eq_siteProd]
  refine siteProd_congr fun c => ?_
  by_cases hc : c = E (Sum.inr b)
  · subst hc
    simp
  · rw [Function.update_of_ne hc]
    rcases h : E.symm c with a' | b'
    · rfl
    · have hb' : b' ≠ b := fun h' => hc (by rw [← h', ← h, Equiv.apply_symm_apply])
      simp [Function.update_of_ne hb']

lemma op1_eq_onSite (M : Matrix (Fin 2) (Fin 2) ℂ) : op1 M = onSite (0 : Fin 1) M := by
  ext x y
  simp only [onSite, place, Matrix.of_apply]
  rw [ite_eq_left fun b hb => absurd (Subsingleton.elim _ _) (hb 0)]
  rfl

lemma relabelOp_opTensor_one_op1 {A : Type u} [Fintype A] [DecidableEq A] (E : A ⊕ Fin 1 ≃ C)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    relabelOp E (opTensor (1 : VOp A) (op1 M)) = onSite (E (Sum.inr 0)) M := by
  rw [op1_eq_onSite, relabelOp_opTensor_one_onSite]

lemma relabel_vtensor_vket (E : A ⊕ B ≃ C) (x : VQubits A) (y : VQubits B) :
    relabel E (vtensor (vket x) (vket y)) = vket fun c => Sum.elim x y (E.symm c) := by
  rw [vtensor_vket, relabel_vket]

end SplitOps

theorem splitOperators : SplitOperators.{u, v, w} := by
  intro A B C _ _ _ _ _ _
  exact ⟨relabelOp_opTensor_onSite_one, relabelOp_opTensor_one_onSite,
    relabelOp_opTensor_one_op1, relabel_vtensor_vket⟩

end

end QCertBench.VREG
