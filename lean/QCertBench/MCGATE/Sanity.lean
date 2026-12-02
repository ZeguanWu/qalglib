import QCertBench.MCGATE.Statement
import QCertBench.CIRCUIT.Main

/-!
# MCGATE: sanity checks

The hypotheses of the claims in `QCertBench.MCGATE.Statement` can hold together, and the
definitions are not trivial:

* (1): three distinct wires exist (`toffoli_hyps`).
* (4): a circuit of two-qubit gates exists (`twoQubit_hadamard`), and `TwoQubit` rejects a Toffoli
  instruction (`not_twoQubit_toffoli`).
* (5): clean implementations to compose exist (`cleanImpl_nil`), and the hypotheses of the inverse
  claim hold for `CIRCUIT`'s gates (`inverse_hyps`). `CleanImpl` is not trivial: the empty circuit
  cleanly implements the identity and nothing else (`cleanImpl_nil_iff`).
* `mctrl 1` is `CIRCUIT`'s `controlled` (`mctrl_one`), so `C^k(U)` agrees with the shared model for
  one control.
-/

namespace QCertBench.MCGATE

open Matrix QCertBench.CIRCUIT

noncomputable section

/-- (1): three distinct wires exist. -/
theorem toffoli_hyps : ∃ a b t : Fin 3, a ≠ b ∧ a ≠ t ∧ b ≠ t :=
  ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- (4): a circuit of two-qubit gates, one Hadamard. -/
theorem twoQubit_hadamard : TwoQubit (MBU.oneC Gate.H (0 : Fin 1)) := by
  intro i hi
  simp only [MBU.oneC, List.mem_singleton] at hi
  subst hi
  show (1 : ℕ) ≤ 2
  omega

/-- `TwoQubit` is not trivial: a Toffoli instruction acts on three qubits. -/
theorem not_twoQubit_toffoli :
    ¬ TwoQubit ([⟨Gate.ctrl (Gate.ctrl Gate.X), Function.Embedding.refl (Fin 3)⟩] :
      Circuit Gate 3) := by
  intro h
  exact (by decide : ¬ (3 ≤ 2)) (h _ List.mem_cons_self)

/-- (5): the empty circuit cleanly implements the identity. -/
theorem cleanImpl_nil {G : ℕ → Type} (I : ∀ k, G k → Op k) (m w : ℕ) :
    CleanImpl I ([] : Circuit G (m + w)) 1 := by
  intro ψ
  show act (1 : Op (m + w)) _ = tensor (act (1 : Op m) ψ) _
  rw [act_one, act_one, one_apply_eq_self, one_apply_eq_self]

/-- `CleanImpl` is not trivial: the empty circuit cleanly implements `U` only for `U = 1`. -/
theorem cleanImpl_nil_iff {G : ℕ → Type} (I : ∀ k, G k → Op k) (m w : ℕ) (U : Op m) :
    CleanImpl I ([] : Circuit G (m + w)) U ↔ U = 1 := by
  constructor
  · intro h
    ext x y
    have h2 := congrArg (fun φ : State (m + w) => φ (Fin.append x 0)) (h (ket y))
    have e : Circuit.eval I ([] : Circuit G (m + w)) = 1 := rfl
    simp only [e, act_one, one_apply_eq_self, tensor_apply, Fin.append_left,
      Fin.append_right, act_ket, ket_apply] at h2
    simpa [Matrix.one_apply, eq_comm] using h2.symm
  · rintro rfl
    exact cleanImpl_nil I m w

/-- (5)'s inverse claim: its hypotheses hold for `CIRCUIT`'s gates with `U = 1`. -/
theorem inverse_hyps :
    (∀ (k : ℕ) (g : Gate k), gateI k g ∈ unitaryGroup (Qubits k) ℂ) ∧
      (∀ (k : ℕ) (g : Gate k), gateI k g.adjoint = (gateI k g)ᴴ) ∧
      (1 : Op 1) ∈ unitaryGroup (Qubits 1) ℂ :=
  ⟨fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).1,
    fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).2, one_mem _⟩

/-- `mctrl 1 U` is `CIRCUIT`'s `controlled U`. -/
theorem mctrl_one {m : ℕ} (U : Op m) : mctrl 1 U = controlled U := by
  have h1 : (fun _ => (1 : Fin 2) : Qubits 1) = ![1] := funext fun i => by
    rw [Fin.fin_one_eq_zero i]
    rfl
  have h2 : (1 : Op 1) - proj ![1] = proj ![0] := by
    rw [← proj_zero_add_proj_one, add_sub_cancel_right]
  unfold mctrl mctrlOn controlled
  rw [h1, h2]

end

end QCertBench.MCGATE
