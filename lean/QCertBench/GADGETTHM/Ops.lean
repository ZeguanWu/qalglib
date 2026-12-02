import QCertBench.GADGETTHM.Labels

/-!
# GADGETTHM: the operators of Scheme 1 in coordinates

Proof module.

* `zProj z`: RBB03's auxiliary projector `P^{(C_I)}_{Z,z}` (Eq. (87)), the input qubits in `|z⟩`, as a
  diagonal operator. `∑_z P_{Z,z} = 1`; `P_{Z,z} σ_z^{(inp i)} = (−1)^{z_i} P_{Z,z}`;
  `P_{Z,z} P_X P_{Z,z} = 2^{−n} P_{Z,z}`.
* It commutes with `S^{(C)}` (diagonal), with `P^{(C_M)}` and with operators placed on `C_O` (they act
  as the identity on `C_I`): the commutations behind Eq. (88).
* `P_X σ_x^{(inp i)} = (−1)^{s_i} P_X`, and operators placed on `C_O` commute with tensor products that
  are the identity on `C_O`.
* `readIn |z⟩ = 2^{n/2} P_{Z,z} |+⟩_V` (Eq. (87)), and `readIn` is linear.
-/

namespace QCertBench.GADGETTHM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.CLUSTER

noncomputable section

/-! ## One-qubit facts -/

lemma blochOp_xDir' : blochOp xDir = pauliXMat := by
  simp [blochOp, xDir]

/-- The diagonal entries of the `σ_x` projectors are `1/2`. -/
lemma blochProj_xDir_diag (b c : Fin 2) : blochProj xDir b c c = 1 / 2 := by
  rw [blochProj, blochOp_xDir']
  fin_cases b <;> fin_cases c <;> simp [pauliXMat]

/-- `(1 + (−1)^b σ_x)/2 · σ_x = (−1)^b (1 + (−1)^b σ_x)/2`. -/
lemma blochProj_xDir_mul_X (b : Fin 2) :
    blochProj xDir b * pauliXMat = (-1 : ℂ) ^ (b : ℕ) • blochProj xDir b := by
  rw [blochProj, blochOp_xDir']
  ext i j
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Tensor products -/

section Sites

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A tensor product with one factor scaled. -/
lemma siteProd_update_smul (B : V → Matrix (Fin 2) (Fin 2) ℂ) (b : V) (c : ℂ) :
    siteProd (Function.update B b (c • B b)) = c • siteProd B := by
  ext x y
  rw [siteProd_apply, Matrix.smul_apply, siteProd_apply, smul_eq_mul,
    Fintype.prod_eq_mul_prod_compl b, Fintype.prod_eq_mul_prod_compl b, Function.update_self,
    Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun a ha => ?_
  have hne : a ≠ b := by simpa using ha
  rw [show Function.update B b (c • B b) a = B a from Function.update_of_ne hne _ _]

/-- The entries of a measurement projector. -/
lemma measProj_apply (T : Finset V) (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2)
    (x y : VQubits V) :
    measProj T r s x y =
      ∏ a, if a ∈ T then blochProj (r a) (s a) (x a) (y a) else if x a = y a then 1 else 0 := by
  rw [measProj, siteProd_apply]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a ∈ T
  · simp only [ha, ite_true]
  · simp only [ha, ite_false, Matrix.one_apply]

omit [Fintype V] in
lemma eq_of_siteProd_ne_zero [Fintype V] {B : V → Matrix (Fin 2) (Fin 2) ℂ} {x y : VQubits V}
    (h : siteProd B x y ≠ 0) {a : V} (ha : B a = 1) : x a = y a := by
  by_contra hne
  apply h
  rw [siteProd_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha, Matrix.one_apply_ne hne])

end Sites

namespace GateCluster

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (g : GateCluster V n)

/-! ## `P^{(C_I)}_{Z,z}` -/

/-- **RBB03's `P^{(C_I(g))}_{Z,z}`** (Eq. (87)): the projector onto the input qubits in `|z⟩`, a
diagonal operator. -/
def zProj (z : Qubits n) : VOp V :=
  Matrix.diagonal fun x => if g.inpLab x = z then 1 else 0

lemma commute_zProj (z : Qubits n) {M : VOp V}
    (hM : ∀ x y, M x y ≠ 0 → g.inpLab x = g.inpLab y) : Commute (g.zProj z) M := by
  show g.zProj z * M = M * g.zProj z
  ext x y
  rw [zProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : M x y = 0
  · rw [h, mul_zero, zero_mul]
  · rw [hM x y h, mul_comm]

omit [DecidableEq V] in
lemma sum_zProj : ∑ z, g.zProj z = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [zProj, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [Matrix.one_apply_eq]
  · simp [hxy, Matrix.one_apply_ne hxy]

lemma zProj_mul_onSite_Z (z : Qubits n) (i : Fin n) :
    g.zProj z * onSite (g.inp i) pauliZMat = (-1 : ℂ) ^ (z i : ℕ) • g.zProj z := by
  rw [VLocal.onSite_Z, zProj, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : g.inpLab x = z
  · have hx : x (g.inp i) = z i := congrFun h i
    rw [ite_eq_left h, hx]
    generalize z i = b
    fin_cases b <;> simp
  · simp [h]

lemma zProj_mul_PX_mul_zProj (s : V → Fin 2) (z : Qubits n) :
    g.zProj z * measProj g.CI (fun _ => xDir) s * g.zProj z = ((1 / 2 : ℂ) ^ n) • g.zProj z := by
  ext x y
  rw [zProj, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.diagonal_apply,
    measProj_apply, smul_eq_mul]
  by_cases hx : g.inpLab x = z
  · by_cases hy : g.inpLab y = z
    · have hI : ∀ a ∈ g.CI, x a = y a := fun a ha => by
        obtain ⟨i, rfl⟩ := g.mem_CI.1 ha
        exact (congrFun hx i).trans (congrFun hy i).symm
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left hx, ite_eq_left rfl, one_mul, mul_one, mul_one, Finset.prod_ite,
          Finset.prod_congr rfl fun a _ => blochProj_xDir_diag (s a) (x a),
          Finset.prod_congr rfl fun a _ => ite_eq_left (rfl : x a = x a), Finset.prod_const_one,
          mul_one, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter, g.card_CI]
      · obtain ⟨a, ha⟩ := Function.ne_iff.1 hxy
        have haI : a ∉ g.CI := fun h => ha (hI a h)
        rw [ite_eq_right hxy, mul_zero, Finset.prod_eq_zero (Finset.mem_univ a)
          (by rw [ite_eq_right haI, ite_eq_right ha]), mul_zero, zero_mul]
    · have hxy : x ≠ y := fun h => hy (h ▸ hx)
      rw [ite_eq_right hy, mul_zero, ite_eq_right hxy, mul_zero]
  · rw [ite_eq_right hx]
    simp

/-! ## Commutations -/

lemma entangler_eq_of_ne_zero {d : ℕ} {C : Finset (Site d)} {x y : VQubits C}
    (h : entangler C x y ≠ 0) : x = y := by
  rw [entangler_eq_czProd, czProd_eq_diag] at h
  by_contra hxy
  exact h (Matrix.diagonal_apply_ne _ hxy)

lemma inpLab_eq_of_place_ne_zero {A : Op n} {x y : VQubits V} (h : place g.out A x y ≠ 0) :
    g.inpLab x = g.inpLab y := by
  rw [g.place_out_apply] at h
  by_cases hr : g.restLab x = g.restLab y
  · funext i
    exact congrFun hr ⟨g.inp i, g.inp_not_mem_CO i⟩
  · rw [ite_eq_right hr] at h
    exact absurd rfl h

lemma inpLab_eq_of_measProj_CM_ne_zero (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2)
    {x y : VQubits V} (h : measProj g.CM r s x y ≠ 0) : g.inpLab x = g.inpLab y := by
  funext i
  exact eq_of_siteProd_ne_zero h (a := g.inp i)
    (by simp [g.not_mem_CM_of_mem_CI (g.inp_mem_CI i)])

/-- Operators placed on `C_O` commute with tensor products that are the identity on `C_O`. -/
lemma commute_place_out_siteProd (A : Op n) (B : V → Matrix (Fin 2) (Fin 2) ℂ)
    (hB : ∀ a ∈ g.CO, B a = 1) : Commute (place g.out A) (siteProd B) := by
  rw [siteProd_eq_list_prod B Finset.univ.toList (Finset.nodup_toList _)
    (fun a => Finset.mem_toList.2 (Finset.mem_univ a))]
  refine Commute.list_prod_right _ _ fun M hM => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hM
  by_cases ha : a ∈ g.CO
  · rw [hB a ha, onSite_one]
    exact Commute.one_right _
  · exact place_commute g.out (site a) (fun i j h => ha (by
      rw [show a = g.out i from h.symm]
      exact g.out_mem_CO i)) A (op1 (B a))

lemma commute_place_out_PX (A : Op n) (s : V → Fin 2) :
    Commute (place g.out A) (measProj g.CI (fun _ => xDir) s) :=
  g.commute_place_out_siteProd A _ fun a ha => by
    rw [ite_eq_right (g.not_mem_CI_of_mem_CO ha)]

/-- `P_X σ_x^{(inp i)} = (−1)^{s_i} P_X`. -/
lemma PX_mul_onSite_X (s : V → Fin 2) (i : Fin n) :
    measProj g.CI (fun _ => xDir) s * onSite (g.inp i) pauliXMat =
      (-1 : ℂ) ^ (s (g.inp i) : ℕ) • measProj g.CI (fun _ => xDir) s := by
  rw [measProj, onSite_eq_siteProd, siteProd_mul, ← siteProd_update_smul]
  refine siteProd_congr fun a => ?_
  by_cases ha : a = g.inp i
  · subst ha
    rw [Function.update_self, Function.update_self, ite_eq_left (g.inp_mem_CI i),
      blochProj_xDir_mul_X]
  · rw [Function.update_of_ne ha, Function.update_of_ne ha, mul_one]

/-! ## The prepared state (Eq. (41)) -/

/-- `|+⟩` on every qubit. -/
abbrev plusV : VState V :=
  prodState fun _ => plus

/-- The all-ones vector `∑_z |z⟩ = 2^{n/2} |+⟩^{⊗n}` of the `n`-qubit register. -/
def ones : State n :=
  WithLp.toLp 2 fun _ => 1

omit [DecidableEq V] in
include g in
lemma card_le : n ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_embedding g.inp

omit [DecidableEq V] in
lemma readIn_apply (ψ : State n) (x : VQubits V) :
    readIn g ψ x = ψ (g.inpLab x) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (Fintype.card V - n) :=
  rfl

lemma sqrt_two_pow_mul (k m : ℕ) (hkm : k ≤ m) :
    ((Real.sqrt 2 : ℝ) : ℂ) ^ k * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ m =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (m - k) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h2, one_pow,
    one_mul]

/-- **Eq. (87)**: `|z⟩_{C_I} ⊗ |+⟩ = 2^{n/2} P^{(C_I)}_{Z,z} |+⟩_V`. -/
lemma readIn_ket (z : Qubits n) :
    readIn g (ket z) = ((Real.sqrt 2 : ℝ) : ℂ) ^ n • vact (g.zProj z) plusV := by
  ext x
  rw [readIn_apply g, PiLp.smul_apply, zProj, VLocal.vact_diagonal_apply,
    VLocal.prodState_plus_apply, ket_apply, smul_eq_mul]
  by_cases h : g.inpLab x = z
  · rw [ite_eq_left h, one_mul, one_mul, sqrt_two_pow_mul _ _ g.card_le]
  · rw [ite_eq_right h, zero_mul, zero_mul, mul_zero]

lemma readIn_ones : readIn g ones = ((Real.sqrt 2 : ℝ) : ℂ) ^ n • plusV := by
  ext x
  rw [readIn_apply g, PiLp.smul_apply, VLocal.prodState_plus_apply, smul_eq_mul,
    sqrt_two_pow_mul _ _ g.card_le]
  show (1 : ℂ) * _ = _
  rw [one_mul]

omit [DecidableEq V] in
lemma readIn_eq_sum (ψ : State n) : readIn g ψ = ∑ z, ψ z • readIn g (ket z) := by
  ext x
  simp only [readIn_apply g, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    ket_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

end GateCluster

end

end QCertBench.GADGETTHM
