import QCertBench.UNCOMPUTE.Statement
import QCertBench.ARITH.Construction
import QCertBench.AA.Iterate

/-!
# UNCOMPUTE: lemmas on registers and programs

* `U ⊗ I` on a product state (`act_embed_castAdd_tensor`), and `U†U = 1` for a unitary `U`.
* Sums of states and `tensor`: a product state with a basis state on both sides of a middle
  register is the sum over the middle register's labels (`tensor_tensor_ket_mid`).
* Labels of joined registers: `Fin.append` is injective (`append_inj`).
* The wires of the copy form: output wire `j` and ancilla wire `j` are distinct
  (`outWire_ne_ancWire`), and the ancilla wires are distinct (`ancWire_injective`).
-/

namespace QCertBench.UNCOMPUTE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.ARITH QCertBench.AA Matrix
open scoped InnerProductSpace

noncomputable section

variable {a b c : ℕ}

/-! ## Unitaries and `U ⊗ I` -/

lemma conjTranspose_mul_self_of_mem {U : Op a} (hU : U ∈ unitaryGroup (Qubits a) ℂ) :
    Uᴴ * U = 1 := by
  rw [← star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.1 hU

/-- `U ⊗ I` on a product state: `U` on the first register. -/
lemma act_embed_castAdd_tensor (U : Op a) (φ : State a) (τ : State b) :
    act (embed (Fin.castAddEmb b) U) (tensor φ τ) = tensor (act U φ) τ := by
  rw [embed_castAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]

/-- `U†U φ = φ` for a unitary `U`. -/
lemma act_conjTranspose_act {U : Op a} (hU : U ∈ unitaryGroup (Qubits a) ℂ) (φ : State a) :
    act Uᴴ (act U φ) = φ := by
  rw [← act_mul_apply, conjTranspose_mul_self_of_mem hU, act_one, one_apply_eq_self]

/-! ## Sums of states -/

lemma tensor_sum_left {ι : Type*} (s : Finset ι) (f : ι → State a) (v : State b) :
    tensor (∑ i ∈ s, f i) v = ∑ i ∈ s, tensor (f i) v := by
  ext z
  simp [tensor_apply, Finset.sum_mul]

lemma tensor_sum_right {ι : Type*} (s : Finset ι) (u : State a) (f : ι → State b) :
    tensor u (∑ i ∈ s, f i) = ∑ i ∈ s, tensor u (f i) := by
  ext z
  simp [tensor_apply, Finset.mul_sum]

/-- A state is the sum of its amplitudes times the basis states. -/
lemma sum_smul_ket (γ : State a) : ∑ y, γ y • ket y = γ := by
  ext z
  simp [ket_apply]

/-- `|u⟩ ⊗ γ ⊗ |v⟩ = ∑_y γ_y |u, y, v⟩`. -/
lemma tensor_tensor_ket_mid (u : Qubits a) (γ : State b) (v : Qubits c) :
    tensor (tensor (ket u) γ) (ket v) = ∑ y, γ y • ket (Fin.append (Fin.append u y) v) := by
  have h : tensor (tensor (ket u) γ) (ket v) =
      tensor (tensor (ket u) (∑ y, γ y • ket y)) (ket v) := by
    rw [sum_smul_ket]
  rw [h, tensor_sum_right, tensor_sum_left]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [tensor_smul_right, tensor_smul_left, tensor_ket, tensor_ket]

/-- `(∑ᵢ cᵢ |uᵢ⟩) ⊗ |v⟩ = ∑ᵢ cᵢ |uᵢ, v⟩`. -/
lemma tensor_sum_smul_ket {ι : Type*} (s : Finset ι) (c' : ι → ℂ) (u : ι → Qubits a)
    (v : Qubits b) :
    tensor (∑ i ∈ s, c' i • ket (u i)) (ket v) = ∑ i ∈ s, c' i • ket (Fin.append (u i) v) := by
  rw [tensor_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensor_smul_left, tensor_ket]

/-- A sum of states, read at a label. -/
lemma sum_state_apply {ι : Type*} (s : Finset ι) (f : ι → State a) (z : Qubits a) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  simp

lemma inner_ket_ket (u v : Qubits a) : ⟪ket u, ket v⟫_ℂ = if u = v then 1 else 0 := by
  rw [inner_ket_left, ket_apply]

/-! ## Query counts of programs -/

section Programs

variable {ι : Type} {size : ι → ℕ} {acc : ι → Access} {N : ℕ}

lemma calls_append [DecidableEq ι] (i : ι) (c : Call) (P Q : Program ι size acc N) :
    (P ++ Q).calls i c = P.calls i c + Q.calls i c :=
  List.countP_append

lemma queries_append (P Q : Program ι size acc N) : (P ++ Q).queries = P.queries + Q.queries :=
  List.countP_append

/-- A circuit of elementary gates calls no box. -/
lemma calls_ofCircuit [DecidableEq ι] (i : ι) (c : Call) (C : Circuit Gate N) :
    (Program.ofCircuit C : Program ι size acc N).calls i c = 0 := by
  rw [Program.calls, Circuit.count, Program.ofCircuit, List.countP_eq_zero]
  intro j hj
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 hj
  simp

lemma queries_ofCircuit (C : Circuit Gate N) :
    (Program.ofCircuit C : Program ι size acc N).queries = 0 := by
  rw [Program.queries, Circuit.count, Program.ofCircuit, List.countP_eq_zero]
  intro j hj
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 hj
  simp

end Programs

/-! ## Labels of joined registers -/

lemma append_inj (x x' : Qubits a) (y y' : Qubits b) :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  rw [eq_append_iff]
  simp only [Fin.append_left, Fin.append_right]

/-! ## The wires of the copy form -/

variable {n m w : ℕ}

lemma outWire_ne_ancWire (i j : Fin m) : outWire n m w i ≠ ancWire n m w j :=
  castAdd_ne_natAdd _ _

lemma ancWire_injective : Function.Injective (ancWire n m w) := by
  intro i j h
  have h' := congrArg Fin.val h
  simp only [ancWire, Fin.val_natAdd] at h'
  exact Fin.ext (by omega)

lemma outWire_injective : Function.Injective (outWire n m w) := by
  intro i j h
  have h' := congrArg Fin.val h
  simp only [outWire, Fin.val_castAdd, Fin.val_natAdd] at h'
  exact Fin.ext (by omega)

lemma pairWires_zero (j : Fin m) : pairWires n m w j 0 = outWire n m w j :=
  rfl

lemma pairWires_one (j : Fin m) : pairWires n m w j 1 = ancWire n m w j :=
  rfl

end

end QCertBench.UNCOMPUTE
