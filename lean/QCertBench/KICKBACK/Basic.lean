import QCertBench.KICKBACK.Statement
import QCertBench.CIRCUIT.Gates

/-!
# KICKBACK: the conditional operator and linearity of product states

Lemmas that later items can reuse:
* `tensor u v` is linear in `u` (`tensor_sum_left`);
* `condOp V = ∑_x |x⟩⟨x| ⊗ V_x` acts as `|x⟩|v⟩ ↦ |x⟩V_x|v⟩`, is multiplicative and commutes
  with `ᴴ`, so it is unitary when every `V_x` is; for one control qubit and `V_a = U^a` it is
  CIRCUIT's `controlled U`.

It proves the claim `CondOpModel` of `QCertBench.KICKBACK.Statement`.
-/

namespace QCertBench.KICKBACK

open QCertBench.CIRCUIT Matrix
open scoped Kronecker

noncomputable section

variable {k m n : ℕ}

/-! ## Product states -/

/-- `u ↦ u ⊗ v` as a linear map. -/
def tensorLeft (v : State n) : State m →ₗ[ℂ] State (m + n) where
  toFun u := tensor u v
  map_add' u u' := tensor_add_left u u' v
  map_smul' c u := tensor_smul_left c u v

lemma tensor_sum_left {ι : Type*} (s : Finset ι) (f : ι → State m) (v : State n) :
    tensor (∑ i ∈ s, f i) v = ∑ i ∈ s, tensor (f i) v :=
  map_sum (tensorLeft v) f s

lemma tensor_sub_left (u u' : State m) (v : State n) :
    tensor (u - u') v = tensor u v - tensor u' v :=
  map_sub (tensorLeft v) u u'

lemma tensor_add_right (u : State m) (v v' : State n) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.add_apply]
  ring

/-- `v ↦ u ⊗ v` as a linear map. -/
def tensorRight (u : State m) : State n →ₗ[ℂ] State (m + n) where
  toFun v := tensor u v
  map_add' v v' := tensor_add_right u v v'
  map_smul' c v := tensor_smul_right c u v

lemma tensor_sub_right (u : State m) (v v' : State n) :
    tensor u (v - v') = tensor u v - tensor u v' :=
  map_sub (tensorRight u) v v'

/-! ## The conditional operator -/

lemma condOp_eq (V : Qubits n → Op k) :
    condOp V = reindex (Fin.appendEquiv n k) (Fin.appendEquiv n k) (∑ x, proj x ⊗ₖ V x) :=
  rfl

lemma reindex_sum {α β ι : Type*} [Fintype ι] (e : α ≃ β) (A : ι → Matrix α α ℂ) :
    reindex e e (∑ i, A i) = ∑ i, reindex e e (A i) := by
  ext i j
  simp [reindex_apply, Matrix.sum_apply]

/-- CEMM Eq. (7.1): `|x⟩|v⟩ ↦ |x⟩V_x|v⟩`. -/
lemma act_condOp_tensor (V : Qubits n → Op k) (x : Qubits n) (v : State k) :
    act (condOp V) (tensor (ket x) v) = tensor (ket x) (act (V x) v) := by
  rw [condOp_eq, reindex_sum, act_sum, _root_.sum_apply]
  rw [Finset.sum_eq_single x]
  · rw [act_reindex_kronecker, act_proj_ket, ite_eq_left rfl]
  · intro y _ hy
    rw [act_reindex_kronecker, act_proj_ket, ite_eq_right (Ne.symm hy), tensor_zero_left]
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma condOp_conjTranspose (V : Qubits n → Op k) :
    (condOp V)ᴴ = condOp fun x => (V x)ᴴ := by
  rw [condOp_eq, condOp_eq, conjTranspose_reindex, conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_kronecker, proj_conjTranspose]

lemma condOp_mul (A B : Qubits n → Op k) :
    condOp A * condOp B = condOp fun x => A x * B x := by
  rw [condOp_eq, condOp_eq, condOp_eq, reindex_mul_reindex, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [← mul_kronecker_mul, proj_mul_self]
  · intro y _ hy
    rw [← mul_kronecker_mul, proj_mul_proj_of_ne (Ne.symm hy), zero_kronecker]
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma sum_kronecker_one {ι : Type*} [Fintype ι] (A : ι → Op n) :
    (∑ i, A i) ⊗ₖ (1 : Op k) = ∑ i, A i ⊗ₖ (1 : Op k) := by
  ext i j
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

lemma condOp_one : condOp (fun _ : Qubits n => (1 : Op k)) = 1 := by
  rw [condOp_eq, ← sum_kronecker_one, sum_proj, one_kronecker_one, reindex_apply,
    submatrix_one_equiv]

lemma condOp_mem_unitaryGroup {V : Qubits n → Op k}
    (hV : ∀ x, V x ∈ unitaryGroup (Qubits k) ℂ) :
    condOp V ∈ unitaryGroup (Qubits (n + k)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, condOp_conjTranspose, condOp_mul]
  have h : (fun x => V x * (V x)ᴴ) = fun _ => (1 : Op k) := by
    funext x
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 (hV x)
  rw [h, condOp_one]

/-- With one control qubit and `V_a = U^a`, `condOp` is CIRCUIT's controlled-`U`. -/
lemma condOp_pow_eq_controlled (U : Op k) :
    condOp (fun x : Qubits 1 => U ^ (x 0 : ℕ)) = controlled U := by
  rw [condOp_eq, controlled_eq]
  congr 1
  rw [← qubit1Equiv.sum_comp, Fin.sum_univ_two, qubit1Equiv_apply, qubit1Equiv_apply]
  simp

theorem condOp_model : CondOpModel :=
  ⟨fun _ _ V x v => act_condOp_tensor V x v, fun _ _ _ hV => condOp_mem_unitaryGroup hV,
    fun _ U => condOp_pow_eq_controlled U⟩

end

end QCertBench.KICKBACK
