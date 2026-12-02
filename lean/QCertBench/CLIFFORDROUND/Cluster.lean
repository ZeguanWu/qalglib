import QCertBench.CLIFFORDROUND.Statement
import QCertBench.CLUSTERGATES.Main
import QCertBench.CLUSTER2DUNIV.Main

/-!
# CLIFFORDROUND: the cluster version (RBB03 §II I, Eq. (77); RB02 §5.1)

* `cliffordGadgetsPauli`: the patterns of the three Clifford gadgets measure along `x̂` or `ŷ` (by
  their definitions); the gadgets are item CLUSTERGATES's claims; the redundant qubits are measured
  along `ẑ` and the Clifford gates are not adapted (item CLUSTER2DUNIV's definitions, Eq. (77)).
* `cliffordOneRound`: by induction, a network of Clifford gate simulations realizes `fixedOp L`
  whatever byproduct precedes it; item CLUSTER2DUNIV's `propagation` (Eqs. (75)–(76)) then gives the
  accumulated byproduct after the network.
-/

namespace QCertBench.CLIFFORDROUND

open Matrix QCertBench.CIRCUIT QCertBench.GADGETTHM QCertBench.CLUSTERGATES QCertBench.CLUSTER2DUNIV

lemma dir_xy (P : Prop) [Decidable P] :
    (if P then yDir else xDir) = xDir ∨ (if P then yDir else xDir) = yDir := by
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **Eq. (77)**: a Clifford gate is not adapted to the byproduct before it. -/
lemma adapt_clifford {n : ℕ} (g : Sym n) (b : (Fin n → Fin 2) × (Fin n → Fin 2))
    (hg : IsCliffordSym g) : adapt g b = g := by
  cases g with
  | rot i ξ η ζ => exact absurd rfl (hg i ξ η ζ)
  | cnot c t h => rfl
  | had i => rfl
  | phaseS i => rfl

/-- **The Clifford gadgets measure Pauli operators fixed in advance.** -/
theorem cliffordGadgetsPauli : CliffordGadgetsPauli := by
  refine ⟨fun a _ => ?_, fun a _ => ?_, fun a _ => ?_, cnotGadget, hadamardGadget, phaseGadget,
    fun d C N hN r a ha => ?_, fun n g b hg => adapt_clifford g b hg⟩
  · unfold rCNOT; exact dir_xy _
  · unfold rH; exact dir_xy _
  · unfold rS; exact dir_xy _
  · unfold extendZ
    simp only [ha, dite_false]

/-- A network of Clifford gate simulations realizes `fixedOp L`, whatever byproduct precedes it. -/
lemma stepsOp_clifford {n : ℕ} :
    ∀ (L : List (Sym n × ((Fin n → Fin 2) × (Fin n → Fin 2)))), (∀ p ∈ L, IsCliffordSym p.1) →
      ∀ b, stepsOp L b = fixedOp L
  | [], _, _ => rfl
  | (g, B) :: L, hL, b => by
    rw [stepsOp, fixedOp, adapt_clifford g b (hL _ List.mem_cons_self),
      stepsOp_clifford L (fun p hp => hL p (List.mem_cons_of_mem _ hp))]

/-- **A Clifford circuit has logical depth 1.** -/
theorem cliffordOneRound : CliffordOneRound := by
  intro n L hL b
  refine ⟨stepsOp_clifford L hL b, ?_⟩
  rw [← stepsOp_clifford L hL b]
  exact statement.2.2.2.2.2.1.2.1 n L b

end QCertBench.CLIFFORDROUND
