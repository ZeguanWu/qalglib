import QCertBench.KITAEVCHAIN.Statement
import QCertBench.GRAPHSTATE.Graph
import QCertBench.VREG.Sites
import QCertBench.CIRCUIT.Basic

/-!
# KITAEVCHAIN: idle wires (proof)

The claim `Idle`: qubits with no edges, each the input and the output of its wire, realize the
identity. Every qubit is an output, so nothing is measured; there is no edge, so nothing is
entangled; and the prepared state is the input.
-/

namespace QCertBench.KITAEVCHAIN

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

universe u

variable {Q : Type u} [DecidableEq Q] {n : ℕ}

lemma readIn_apply (P : OPat Q n) (ψ : State n) (x : VQubits P.C) :
    P.readIn ψ x = ψ (fun i => x (P.inp i)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (P.C.card - n) :=
  rfl

lemma idle_measured (w : Fin n ↪ Q) : Finset.univ \ (OPat.idle w).CO = ∅ := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
  obtain ⟨i, -, hi⟩ := Finset.mem_map.1 a.2
  exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, Subtype.ext hi⟩

lemma idle_graph_edgeFinset (w : Fin n ↪ Q) : (OPat.idle w).graph.edgeFinset = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun e =>
    Sym2.ind (f := fun e => e ∉ (OPat.idle w).graph.edgeFinset) (fun a b he => ?_) e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
  exact Finset.notMem_empty _ he.2

lemma idle_card (w : Fin n ↪ Q) : (OPat.idle w).C.card = n := by
  simp [OPat.idle]

/-- **The claim `Idle`.** -/
theorem idleWires : Idle.{u} := by
  intro Q _ n w r s
  refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h fun _ => 0), fun ψ x => ?_⟩
  have hP : GADGETTHM.measProj (Finset.univ \ (OPat.idle w).CO) (fun a => r a) (fun a => s a) = 1 := by
    rw [idle_measured, GADGETTHM.measProj]
    simpa using siteProd_one
  rw [OPat.output, hP, czProd_of_edgeFinset_empty _ (idle_graph_edgeFinset w), Matrix.one_mul,
    vact_one_apply, readIn_apply, idle_card, Nat.sub_self, pow_zero, mul_one, one_mul, act_one]
  rfl

end

end QCertBench.KITAEVCHAIN
