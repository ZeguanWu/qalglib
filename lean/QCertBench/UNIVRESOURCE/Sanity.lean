import QCertBench.UNIVRESOURCE.Statement

/-!
# UNIVRESOURCE: sanity checks

Not part of the proof. They show that the hypotheses of each claim can hold together:

* **A universal resource exists** (`allStates_universal`): the family of all states on at least one qubit, each
  `≥_LOCC` itself (`ge_self`, through `pad_refl` and the empty protocol).
* **A type II monotone exists, with `E* = ∞`** (`qubitCount_typeII`, `supAll_qubitCount`): the number of qubits,
  since `|ψ⟩ ≥_LOCC |φ⟩` needs an injection of the qubits of `|φ⟩` into those of `|ψ⟩`.
* **Corollary 2's hypotheses hold together** (`cor2_hyps`): the one-state family `{|0⟩}` with the qubit count has
  `E(Ψ) = 1 < ∞ = E*`; and **Theorem 1's** (`thm1_hyps`): `allStates` with the qubit count.
* **The bridge's hypothesis holds** (`transforms_self`): every vector is transformed into itself by the empty
  protocol.
-/

namespace QCertBench.UNIVRESOURCE.Sanity

open QCertBench.CIRCUIT QCertBench.VREG QCertBench.UNIVRESOURCE

noncomputable section

/-- `|φ⟩_A|0⟩_Ā` with `A` all the qubits, in their order, is `|φ⟩`. -/
lemma pad_refl {n : ℕ} (φ : State n) : pad (Function.Embedding.refl (Fin n)) φ = φ := by
  ext x
  simp only [pad, PiLp.toLp_apply]
  rw [ite_eq_left fun j hj => absurd rfl (hj j)]
  rfl

/-- The empty protocol transforms every vector into itself. -/
lemma transforms_self {V : Type} [Fintype V] [DecidableEq V] (ψ : VState V) : LOCCTransforms ψ ψ :=
  ⟨.done, trivial, 1, (one_smul _ _).symm⟩

/-- Every state is `≥_LOCC` itself. -/
theorem ge_self {n : ℕ} (φ : State n) : GeLOCC φ φ :=
  ⟨Function.Embedding.refl _, by rw [pad_refl]; exact transforms_self φ⟩

/-! ## A universal resource -/

/-- The family of all states on at least one qubit. -/
def allStates : {p : Σ N : ℕ, State N // 1 ≤ p.1 ∧ ‖p.2‖ = 1} → Σ N : ℕ, State N := fun i => i.1

/-- **`allStates` is a universal resource of states on at least one qubit.** -/
theorem allStates_universal :
    IsUniversal allStates ∧ ∀ i, 1 ≤ (allStates i).1 ∧ ‖(allStates i).2‖ = 1 :=
  ⟨fun n hn φ hφ => ⟨⟨⟨n, φ⟩, hn, hφ⟩, ge_self φ⟩, fun i => i.2⟩

/-! ## A type II monotone with `E* = ∞` -/

/-- The number of qubits. -/
def qubitCount : ∀ n : ℕ, State n → ℝ := fun n _ => n

/-- **The number of qubits is a type II monotone.** -/
theorem qubitCount_typeII : IsTypeII qubitCount := by
  intro N n ψ φ _ _ _ ⟨e, _⟩
  have h := Fintype.card_le_of_embedding e
  simp only [Fintype.card_fin] at h
  simpa [qubitCount] using h

lemma le_supAll_qubitCount (n : ℕ) (hn : 1 ≤ n) : ((n : ℝ) : EReal) ≤ supAll qubitCount :=
  le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le ⟨ket fun _ => 0, norm_ket _⟩ le_rfl))

/-- **`E* = ∞` for the qubit count.** -/
theorem supAll_qubitCount : supAll qubitCount = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have h1 := le_supAll_qubitCount (⌈y⌉₊ + 1) (by omega)
  refine lt_of_lt_of_le ?_ h1
  rw [EReal.coe_lt_coe_iff]
  push_cast
  linarith [Nat.le_ceil y]

/-! ## The hypotheses of Theorem 1 and Corollary 2 -/

/-- The one-state family `{|0⟩}`. -/
def oneQubit : Unit → Σ N : ℕ, State N := fun _ => ⟨1, ket fun _ => 0⟩

/-- **Corollary 2's hypotheses hold together**: `{|0⟩}` and the qubit count, `E(Ψ) = 1 < ∞ = E*`. -/
theorem cor2_hyps :
    (∀ i, 1 ≤ (oneQubit i).1 ∧ ‖(oneQubit i).2‖ = 1) ∧ IsTypeII qubitCount ∧
      supOn qubitCount oneQubit < supAll qubitCount := by
  refine ⟨fun _ => ⟨le_rfl, norm_ket _⟩, qubitCount_typeII, ?_⟩
  rw [supAll_qubitCount, supOn]
  simp only [oneQubit, qubitCount, ciSup_const]
  exact EReal.coe_lt_top _

/-- **Theorem 1's hypotheses hold together**: `allStates` and the qubit count. -/
theorem thm1_hyps :
    (∀ i, 1 ≤ (allStates i).1 ∧ ‖(allStates i).2‖ = 1) ∧ IsUniversal allStates ∧ IsTypeII qubitCount :=
  ⟨allStates_universal.2, allStates_universal.1, qubitCount_typeII⟩

end

end QCertBench.UNIVRESOURCE.Sanity
