import QCertBench.LATTICEUNIV.Statement
import QCertBench.UNIVRESOURCE.Sanity
import QCertBench.GRAPHSTATE.Graph
import QCertBench.CIRCUIT.Basic

/-!
# LATTICEUNIV: sanity checks

Not part of the proof. They show that the hypotheses of each claim can hold together and that the definitions are
not vacuous:

* **The four resources are families of states on at least one qubit** (`families_states`), the form item
  UNIVRESOURCE's Theorem 1 asks for.
* **The conversions' hypothesis `1 ≤ d`** holds for every side `d ≥ 1`; there is nothing else to check.
* **Definition 2 is satisfiable and not trivial**: `|0…0⟩` (the empty circuits) is a family obtained by poly-sized
  circuits (`zeros_polyCircuit`); the family of all vectors is an efficient universal resource
  (`allVectors_effUniversal`); the empty family is not (`empty_not_effUniversal`).
* **`IsPauliYZ` is satisfiable** (`pauliLOCC_self`): every vector is transformed into itself by the empty protocol.

The hypothesis of `Theorem2FromSquare` and `Theorem11FromSquare`, that the square-lattice resource is an (efficient) universal resource,
is the result VDMB07 and VMDB06 cite (RB01, RBB03); this item does not prove it (`ITEM.md`, scope exclusion).
-/

namespace QCertBench.LATTICEUNIV.Sanity

open QCertBench.CIRCUIT QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.UNIVRESOURCE
  QCertBench.UNIVRESOURCE.Sanity QCertBench.EXACTUNIV

noncomputable section

lemma one_le_sq {d : ℕ} (hd : 1 ≤ d) : 1 ≤ d * d := Nat.one_le_iff_ne_zero.2 (by positivity)

/-- **The four resources are families of unit states on at least one qubit.** -/
theorem families_states (d : {d : ℕ // 1 ≤ d}) :
    (1 ≤ (hexFamily d).1 ∧ ‖(hexFamily d).2‖ = 1) ∧ (1 ≤ (triFamily d).1 ∧ ‖(triFamily d).2‖ = 1) ∧
      (1 ≤ (kagFamily d).1 ∧ ‖(kagFamily d).2‖ = 1) ∧ (1 ≤ (sqFamily d).1 ∧ ‖(sqFamily d).2‖ = 1) := by
  have h := one_le_sq d.2
  refine ⟨⟨?_, norm_graphState _⟩, ⟨h, norm_graphState _⟩, ⟨?_, norm_graphState _⟩, ⟨h, norm_graphState _⟩⟩
  · show 1 ≤ 2 * (d.1 * d.1); omega
  · show 1 ≤ 3 * (d.1 * d.1); omega

/-- The family `|0…0⟩` (`n` qubits). -/
def zeros : ∀ n : ℕ, State n := fun _ => ket fun _ => 0

/-- **`|0…0⟩` is obtained by poly-sized circuits**: the empty circuits. -/
theorem zeros_polyCircuit : PolyCircuitFamily zeros := by
  refine ⟨0, 0, fun n _ => ⟨[], by simp [Circuit.size], ?_⟩⟩
  simp [zeros, Circuit.eval, act_one]

/-- The family of all vectors on any number of qubits. -/
def allVectors : (Σ N : ℕ, State N) → Σ N : ℕ, State N := id

/-- **The family of all vectors is an efficient universal resource**: `|φ_n⟩` itself, `|φ_n⟩ ≥_LOCC |φ_n⟩` by the
empty protocol (depth `0`). -/
theorem allVectors_effUniversal : IsEffUniversal allVectors := by
  intro φ _
  refine ⟨1, 1, fun n _ => ?_⟩
  refine ⟨⟨n, φ n⟩, ?_, Function.Embedding.refl _, .done, trivial, ⟨1, ?_⟩, ?_⟩
  · show n ≤ 1 * n ^ 1 + 1
    rw [pow_one]
    omega
  · show φ n = (1 : ℂ) • pad (Function.Embedding.refl (Fin n)) (φ n)
    rw [pad_refl, one_smul]
  · show pdepth (Protocol.done : Protocol (Fin n)) ≤ 1 * n ^ 1 + 1
    simp [pdepth]

/-- **The empty family is not an efficient universal resource.** -/
theorem empty_not_effUniversal : ¬ IsEffUniversal (Empty.elim : Empty → Σ N : ℕ, State N) := by
  intro h
  obtain ⟨c, k, hck⟩ := h zeros zeros_polyCircuit
  obtain ⟨i, _⟩ := hck 1 le_rfl
  exact i.elim

/-- **`PauliLOCC` is satisfiable**: the empty protocol transforms every vector into itself. -/
theorem pauliLOCC_self {N : ℕ} (ψ : State N) : PauliLOCC ψ ψ :=
  ⟨.done, trivial, trivial, 1, (one_smul _ _).symm⟩

end

end QCertBench.LATTICEUNIV.Sanity
