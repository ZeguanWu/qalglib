import QCertBench.VREG.Statement
import QCertBench.CIRCUIT.Gates

/-!
# VREG: sanity checks

Direct computations, not part of the proof. They show that the definitions are the intended
objects on three small vertex sets, and that the statements later MBQC items need can be written
on this model.

* `V = Fin 1`: the register is CIRCUIT's one-qubit register and `X^0 |0⟩ = |1⟩`.
* `V = Fin 2` with the partition `{0} ∪ {1}`: the split puts each vertex where it belongs;
  measuring vertex `0` of the Bell state `(|00⟩ + |11⟩)/√2` with outcome `0` leaves `|0⟩/√2` on
  vertex `1` (DKP07's unnormalized state: `‖·‖² = 1/2` is the probability); the reduced state of
  the Bell state on one vertex is `1/2` (maximally mixed).
* `V = Bool`, a vertex set that is not a `Fin n`: `σ_z^U` for the two-element `U = {false, true}`
  has the diagonal `(-1)^{x_false + x_true}`, and the relabelling along `Bool ≃ Fin 2` gives PAULI's
  `Z ⊗ Z`.
* The forms of later statements: a Pauli measurement at a vertex with the rest of the graph state
  on `{b // b ≠ a}` (blocks `pauliyz`, `paulix`), and a pattern's preparation `N_i` and
  measurement `M_i` between the registers of `Finset`s of qubits (block `patternsem`).
-/

namespace QCertBench.VREG

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY

noncomputable section

/-- Entries of `vact`. -/
private lemma vact_apply' {V : Type*} [Fintype V] [DecidableEq V] (U : VOp V) (ψ : VState V)
    (x : VQubits V) : vact U ψ x = ∑ y, U x y * ψ y := by
  simp [vact, Matrix.mulVec, dotProduct]

/-- Entries of a relabelled state. -/
private lemma relabel_apply' {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (ψ : VState V) (z : VQubits W) : relabel e ψ z = ψ fun a => z (e a) :=
  rfl

/-- Entries of a relabelled operator. -/
private lemma relabelOp_apply' {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (e : V ≃ W) (U : VOp V) (z z' : VQubits W) :
    relabelOp e U z z' = U (fun a => z (e a)) fun a => z' (e a) :=
  rfl

/-! ## One vertex: `V = Fin 1` -/

example : VState (Fin 1) = State 1 := rfl
example : VOp (Fin 1) = Op 1 := rfl

/-- On one vertex, `A^0` is the one-qubit operator `A`. -/
lemma onSite_fin1 (A : Matrix (Fin 2) (Fin 2) ℂ) : onSite (0 : Fin 1) A = op1 A := by
  ext x y
  simp only [onSite, place, Matrix.of_apply]
  rw [ite_eq_left fun b hb => absurd (Subsingleton.elim _ _) (hb 0)]
  rfl

/-- `X^0 |0⟩ = |1⟩` on one vertex. -/
lemma onSite_fin1_X : vact (onSite (0 : Fin 1) pauliXMat) (vket ![0]) = vket ![1] := by
  rw [onSite_fin1]
  show act (op1 pauliXMat) (ket ![0]) = ket ![1]
  rw [act_op1_ket]
  simp [pauliXMat]

/-! ## Two vertices with a partition: `V = Fin 2`, `S = {0}` -/

/-- The split of `Fin 2` by `S = {0}` puts vertex `0` on the left and vertex `1` on the right. -/
lemma splitEquiv_fin2 :
    splitEquiv ({0} : Finset (Fin 2)) (Sum.inl ⟨0, by simp⟩) = 0 ∧
    splitEquiv ({0} : Finset (Fin 2)) (Sum.inr ⟨1, by simp⟩) = 1 :=
  ⟨rfl, rfl⟩

/-- The Bell state `(|00⟩ + |11⟩)/√2` on two vertices. -/
def bell : VState (Fin 2) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (vket ![0, 0] + vket ![1, 1])

private lemma bell_apply (z : VQubits (Fin 2)) :
    bell z = if z 0 = z 1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  have hz : z = ![z 0, z 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hz]
  generalize z 0 = a
  generalize z 1 = b
  fin_cases a <;> fin_cases b <;> simp [bell, vket]

/-- The partition `{0} ∪ {1}` of `Fin 2` as two one-vertex registers (`Fin 1 ⊕ Fin 1 ≃ Fin 2`, vertex
`0` on the left). -/
abbrev split2 : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv

private lemma bell_split_apply (x y : VQubits (Fin 1)) :
    bell (fun i => Sum.elim x y (split2.symm i)) =
      if x 0 = y 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [bell_apply]
  rfl

/-- **Measuring vertex `0` of the Bell state with outcome `0`** leaves the unnormalized state
`|0⟩/√2` on vertex `1`: probability `1/2`, state `|0⟩`. -/
lemma bell_measure_zero :
    braL (vket ![0]) (relabel split2.symm bell) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • vket ![0] := by
  ext y
  have hy : y = ![y 0] := by
    funext i
    fin_cases i
    rfl
  simp only [braL, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ![0]]
  · rw [relabel_apply', hy, bell_split_apply]
    generalize y 0 = b
    fin_cases b <;> simp [vket]
  · intro x _ hx
    simp [vket, hx]
  · simp

/-- **The reduced state of the Bell state on one vertex is maximally mixed**: `tr_B |Φ⟩⟨Φ| = 1/2`. -/
lemma bell_reduced : ptraceR (relabelOp split2.symm (ketbra bell)) = (1 / 2 : ℂ) • 1 := by
  ext x x'
  have hx : x = ![x 0] := by
    funext i
    fin_cases i
    rfl
  have hx' : x' = ![x' 0] := by
    funext i
    fin_cases i
    rfl
  simp only [ptraceR, relabelOp_apply', Matrix.of_apply, ketbra, Matrix.smul_apply, smul_eq_mul,
    bell_split_apply]
  rw [← qubit1Equiv.sum_comp]
  simp only [qubit1Equiv_apply, Fin.sum_univ_two, Matrix.cons_val_zero]
  rw [hx, hx']
  generalize x 0 = a
  generalize x' 0 = b
  fin_cases a <;> fin_cases b <;> simp [inv_sqrt_two_mul_self]

/-! ## A vertex set that is not `Fin n`: `V = Bool` -/

/-- **`σ_z^U` for the two-element `U = {false, true}`** has the diagonal `(-1)^{x_false + x_true}`:
here on the basis state with `x_false = 1`, `x_true = 0` it is `-1`, and with both bits `1` it is
`1`. -/
lemma onSet_bool_Z :
    onSet ({false, true} : Finset Bool) pauliZMat (fun b => if b then 0 else 1)
        (fun b => if b then 0 else 1) = -1 ∧
    onSet ({false, true} : Finset Bool) pauliZMat (fun _ => 1) (fun _ => 1) = 1 := by
  simp [onSet, siteProd, pauliZMat]

/-- **A relabelling of `Bool`.** Along `Bool ≃ Fin 2` (`false ↦ 0`, `true ↦ 1`), `σ_z^{{false, true}}`
becomes PAULI's `Z ⊗ Z`, the Pauli string `![3, 3]`. -/
lemma relabel_bool_Z :
    relabelOp finTwoEquiv.symm (onSet ({false, true} : Finset Bool) pauliZMat) =
      pauliString ![3, 3] := by
  ext z z'
  simp [relabelOp_apply', onSet, siteProd, pauliString, Fin.prod_univ_two, pauliMat, finTwoEquiv]
  rw [mul_comm]

/-! ## The forms of later statements -/

section Forms

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The form of a Pauli measurement rule at a vertex `a` (blocks `pauliyz`, `paulix`):
`P^a ψ = φ_a ⊗ χ`, with the remaining state `χ` on the other vertices `{b // b ≠ a}`. -/
def PauliRuleForm (a : V) (P : Matrix (Fin 2) (Fin 2) ℂ) (ψ : VState V) (φ : State 1)
    (χ : VState {b // b ≠ a}) : Prop :=
  vact (onSite a P) ψ = relabel (vertexSplit a) (vtensor χ φ)

/-- The preparation `N_i` of a pattern on the register of the live set `S` (DKP07 §3.1:
`q ↦ q ⊗ |+⟩_i`), into the register of `insert i S`. -/
def prepareForm {S : Finset V} {i : V} (hi : i ∉ S) (plus : State 1)
    (q : VState {a // a ∈ S}) : VState {a // a ∈ insert i S} :=
  relabel (addQubitEquiv hi rfl) (vtensor q plus)

/-- The measurement `M_i` of a pattern on the register of the live set `T ∋ i` (DKP07 §3.1: the
unnormalized `⟨±_α|_i q`), into the register of `T.erase i`. -/
def measureForm {T : Finset V} {i : V} (hi : i ∈ T) (bra : State 1)
    (q : VState {a // a ∈ T}) : VState {a // a ∈ T.erase i} :=
  braR bra (relabel (addQubitEquiv (Finset.notMem_erase i T) (Finset.insert_erase hi).symm).symm q)

end Forms

end

end QCertBench.VREG
