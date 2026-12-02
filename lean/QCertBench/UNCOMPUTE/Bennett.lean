import QCertBench.UNCOMPUTE.Basic

/-!
# UNCOMPUTE: Bennett's garbage-free reversible computation

For a Boolean circuit `c` (item `ARITH`), on input (`n` wires), output (`m`) and workspace (`g`):
* `compile c.gates (nodeW n m g)`, item `ARITH`'s first stage, is the computation `U_f`: it writes
  the bit of every node into the workspace, `|x, y, 0⟩ ↦ |x, y, garbage(x)⟩`, for every content
  `y` of the output register (`act_compile_lab`); the output nodes are among the nodes.
* `copyOut`, item `ARITH`'s second stage, is the use: one CNOT per output XORs the output node into
  the output register, `|x, y, garbage(x)⟩ ↦ |x, y ⊕ f(x), garbage(x)⟩` (`act_copyOut_lab`).
* The inverse circuit of the first stage (reversed adjoint gates, item `CIRCUIT`) returns the
  workspace to `|0⟩` (`act_inverse_compile`), because `U_f† U_f = I` (Lin Lin (1.79)).

`bennett c` is these three stages; it has at most `3g + m + 3g ≤ 6(g + m)` gates, all of them `X`,
CNOT or Toffoli, since the three gates are their own adjoints.
-/

namespace QCertBench.UNCOMPUTE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.ARITH QCertBench.AA Matrix

noncomputable section

variable {N n m g : ℕ}

/-- The adjoint of an `X`, CNOT or Toffoli instruction is the same gate. -/
lemma inGateSet_adjoint {i : Instr Gate N} (h : InGateSet i) :
    InGateSet (⟨i.gate.adjoint, i.wires⟩ : Instr Gate N) := by
  have key : ∀ p q : Σ k, Gate k, p = q →
      (⟨p.1, p.2.adjoint⟩ : Σ k, Gate k) = ⟨q.1, q.2.adjoint⟩ := by
    rintro p q rfl
    rfl
  rcases h with h | h | h
  · exact Or.inl (key _ _ h)
  · exact Or.inr (Or.inl (key _ _ h))
  · exact Or.inr (Or.inr (key _ _ h))

/-- Bennett's circuit: compute every node into the workspace, XOR the outputs into the output
register, and run the first stage backwards. -/
def bennett (c : BoolCircuit n m g) : Circuit Gate (n + m + g) :=
  revCircuit c ++ Circuit.inverse (fun _ s => s.adjoint) (compile c.gates (nodeW n m g))

/-- The first stage on `|x, y, 0⟩` fills the workspace with the gate nodes' bits. -/
lemma extend_nodeW (c : BoolCircuit n m g) (x : Qubits n) (y : Qubits m) :
    Function.extend (nodeW n m g) (c.gates.values x) (Fin.append (Fin.append x y) (0 : Qubits g)) =
      Fin.append (Fin.append x y) (garbage c x) := by
  funext z
  induction z using Fin.addCases with
  | left z =>
    induction z using Fin.addCases with
    | left i =>
      rw [← nodeW_castAdd, nodeW_injective.extend_apply, BoolGates.values_castAdd, nodeW_castAdd]
      simp only [Fin.append_left]
    | right j =>
      rw [Function.extend_apply' _ _ _ fun ⟨j', hj'⟩ => nodeW_ne_outW j' j hj']
      simp only [Fin.append_left, Fin.append_right]
  | right k =>
    rw [← nodeW_natAdd, nodeW_injective.extend_apply, nodeW_natAdd]
    simp only [Fin.append_right]
    rfl

lemma act_compile_lab (c : BoolCircuit n m g) (x : Qubits n) (y : Qubits m) :
    act (Circuit.eval (fun _ s => s.mat) (compile c.gates (nodeW n m g)))
        (ket (Fin.append (Fin.append x y) (0 : Qubits g))) =
      ket (Fin.append (Fin.append x y) (garbage c x)) := by
  have hx : ∀ i : Fin n,
      Fin.append (Fin.append x y) (0 : Qubits g) (nodeW n m g (Fin.castAdd g i)) = x i := by
    intro i
    rw [nodeW_castAdd]
    simp only [Fin.append_left]
  have hz : ∀ k : Fin g,
      Fin.append (Fin.append x y) (0 : Qubits g) (nodeW n m g (Fin.natAdd n k)) = 0 := by
    intro k
    rw [nodeW_natAdd]
    simp only [Fin.append_right, Pi.zero_apply]
  rw [act_compile c.gates _ nodeW_injective x _ hx hz, extend_nodeW]

lemma act_copyOut_lab (c : BoolCircuit n m g) (x : Qubits n) (y : Qubits m) :
    act (Circuit.eval (fun _ s => s.mat)
        (copyOut (fun j => nodeW n m g (c.out j)) (outW n m g) (List.finRange m)))
        (ket (Fin.append (Fin.append x y) (garbage c x))) =
      ket (Fin.append (Fin.append x (y + c.eval x)) (garbage c x)) := by
  rw [act_copyOut _ _ outW_injective (fun i j => nodeW_ne_outW _ j) _ (List.nodup_finRange m)]
  have hν : ∀ j,
      Fin.append (Fin.append x y) (garbage c x) (nodeW n m g j) = c.gates.values x j := by
    intro j
    rw [← extend_nodeW c x y]
    exact nodeW_injective.extend_apply _ _ j
  congr 1
  funext z
  induction z using Fin.addCases with
  | left z =>
    induction z using Fin.addCases with
    | left i =>
      rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => outW_ne_castAdd j i hj, Pi.zero_apply,
        add_zero]
      simp only [Fin.append_left]
    | right j =>
      have hout : Function.extend (outW n m g)
          (fun j => if j ∈ List.finRange m then
            Fin.append (Fin.append x y) (garbage c x) (nodeW n m g (c.out j)) else 0) 0
          (Fin.castAdd g (Fin.natAdd n j)) =
            if j ∈ List.finRange m then
              Fin.append (Fin.append x y) (garbage c x) (nodeW n m g (c.out j)) else 0 :=
        outW_injective.extend_apply _ _ j
      rw [hout, ite_eq_left (List.mem_finRange j), hν]
      simp only [Fin.append_left, Fin.append_right, Pi.add_apply]
      rfl
  | right k =>
    rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => outW_ne_natAdd j k hj, Pi.zero_apply,
      add_zero]
    simp only [Fin.append_right]

lemma act_inverse_compile (c : BoolCircuit n m g) (x : Qubits n) (y : Qubits m) :
    act (Circuit.eval (fun _ s => s.mat)
        (Circuit.inverse (fun _ s => s.adjoint) (compile c.gates (nodeW n m g))))
        (ket (Fin.append (Fin.append x y) (garbage c x))) =
      ket (Fin.append (Fin.append x y) (0 : Qubits g)) := by
  rw [Circuit.eval_inverse _ _ (fun k s => (gates_unitary k s).2), ← act_compile_lab c x y,
    act_conjTranspose_act (Circuit.eval_mem_unitaryGroup _ (fun k s => (gates_unitary k s).1) _)]

lemma act_bennett (c : BoolCircuit n m g) (x : Qubits n) (y : Qubits m) :
    act (Circuit.eval (fun _ s => s.mat) (bennett c))
        (ket (Fin.append (Fin.append x y) (0 : Qubits g))) =
      ket (Fin.append (Fin.append x (y + c.eval x)) (0 : Qubits g)) := by
  rw [bennett, act_append_ket, revCircuit, act_append_ket, act_compile_lab, act_copyOut_lab,
    act_inverse_compile]

lemma length_bennett_le (c : BoolCircuit n m g) : (bennett c).length ≤ 6 * (g + m) := by
  rw [bennett, List.length_append, Circuit.inverse, List.length_reverse, List.length_map]
  have h1 := length_revCircuit_le c
  have h2 := length_compile_le c.gates (nodeW n m g)
  omega

lemma inGateSet_of_mem_bennett (c : BoolCircuit n m g) {i : Instr Gate (n + m + g)}
    (hi : i ∈ bennett c) : InGateSet i := by
  rcases List.mem_append.1 hi with hi | hi
  · exact inGateSet_of_mem_revCircuit c hi
  · rw [Circuit.inverse, List.mem_reverse, List.mem_map] at hi
    obtain ⟨i', hi', rfl⟩ := hi
    exact inGateSet_adjoint (inGateSet_of_mem_compile _ _ hi')

/-- **Claim `GarbageFreeSimulation`**, with the constant `C = 6` and a workspace of `g` qubits. -/
theorem garbage_free_simulation : GarbageFreeSimulation :=
  ⟨6, fun _ _ g c => ⟨g, bennett c, fun _ hi => inGateSet_of_mem_bennett c hi,
    length_bennett_le c, act_bennett c⟩⟩

end

end QCertBench.UNCOMPUTE
