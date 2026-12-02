import QCertBench.CLUSTERGATES.Defs

/-!
# CLUSTERGATES: the cluster-state gadgets (statement)

Item `CLUSTERGATES` (`items/CLUSTERGATES/ITEM.md`), library block `clustergates`. The definitions are
in `QCertBench.CLUSTERGATES.Defs`; this file states the item's claims and proves nothing.
`QCertBench.CLUSTERGATES.Main` proves `statement : Statement`.

## What is claimed (reading choice R1)

For each gadget and **every** outcome string `s` of the measured qubits, the output of item
GADGETTHM's Scheme 1 (`gadgetOut`: the input read in, the cluster entangled by `S^{(C)}`, the inputs
measured in `σ_x` and the body as the procedure lists) is

  `|Ψ_out⟩(x) = μ(x restricted to C ∖ C_O) · (U_{Σ,g} U_g |ψ_in⟩)(x ∘ out)`

for a nonzero `μ` that does not depend on the input, with the printed byproduct `U_{Σ,g}`: the gadget
realizes `U'_g = U_{Σ,g} U_g` on the output qubits up to a factor (a global phase and a
normalization), and a nonzero input gives a nonzero output.
* `CNOTGadget`: Procedure 1, Eqs. (23)–(24) (proof: Eqs. (134)–(136));
* `RotationGadget`: Procedure 2, Eqs. (28)–(30), for all Euler angles and on every branch, with the
  bases chosen from the earlier outcomes (proof: a direct local derivation, `ITEM.md` R12; the
  source's route through §II D is not available in the library's order);
* `HadamardGadget`: Procedure 3 for `H`, Eq. (31) (proof: Eqs. (128), (130)–(131));
* `PhaseGadget`: Procedure 3 for `U_z[π/2]`, Eq. (31) (proof: Eqs. (129), (132)–(133)).

The claims hold for every outcome string, with no hypothesis `P^{(C_M)}|φ⟩ ≠ 0` (issue MBU-1): the
proof shows it (a step the source omits).

Not claimed (`ITEM.md`, R1): RB01's gadgets (stated without proof); RB02's gadgets for its non-CZ
entangler; the `z`-rotation of Fig. 2 (c) (not in the block).
-/

namespace QCertBench.CLUSTERGATES

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM

/-- **The CNOT gadget** (RBB03 Procedure 1, Eqs. (23)–(24)): for every outcome string, the output is
`μ ⊗ U_{Σ,CNOT} CNOT(c,t) |ψ_in⟩` on the output qubits `7` (control) and `15` (target). -/
def CNOTGadget : Prop :=
  ∀ s : cnot15 → Fin 2, ∃ μ : ({a // a ∉ gCNOT.CO} → Fin 2) → ℂ, μ ≠ 0 ∧
    (∀ (ψ : State 2) (x : VQubits cnot15),
      gadgetOut cnot15 gCNOT rCNOT s ψ x =
        μ (fun a => x a.1) * act (byprodCNOT s * Gate.mat Gate.CNOT) ψ (fun i => x (gCNOT.out i))) ∧
    ∀ ψ : State 2, ψ ≠ 0 → gadgetOut cnot15 gCNOT rCNOT s ψ ≠ 0

/-- **The general rotation gadget** (RBB03 Procedure 2, Eqs. (28)–(30)): for all Euler angles
`ξ, η, ζ` and every outcome string, with qubits `2, 3, 4` measured in the bases of Eq. (28) chosen
from the earlier outcomes, the output is `μ ⊗ σ_x^{s_2+s_4} σ_z^{s_1+s_3} U_Rot[ξ, η, ζ] |ψ_in⟩` on
qubit `5`. -/
def RotationGadget : Prop :=
  ∀ (ξ η ζ : ℝ) (s : chain5 → Fin 2), ∃ μ : ({a // a ∉ gChain.CO} → Fin 2) → ℂ, μ ≠ 0 ∧
    (∀ (ψ : State 1) (x : VQubits chain5),
      gadgetOut chain5 gChain (rRot ξ η ζ s) s ψ x =
        μ (fun a => x a.1) * act (byprodRot s * op1 (uRot ξ η ζ)) ψ (fun i => x (gChain.out i))) ∧
    ∀ ψ : State 1, ψ ≠ 0 → gadgetOut chain5 gChain (rRot ξ η ζ s) s ψ ≠ 0

/-- **The Hadamard gadget** (RBB03 Procedure 3, Eq. (31)): for every outcome string, the output is
`μ ⊗ σ_x^{s_1+s_3+s_4} σ_z^{s_2+s_3} H |ψ_in⟩` on qubit `5`. -/
def HadamardGadget : Prop :=
  ∀ s : chain5 → Fin 2, ∃ μ : ({a // a ∉ gChain.CO} → Fin 2) → ℂ, μ ≠ 0 ∧
    (∀ (ψ : State 1) (x : VQubits chain5),
      gadgetOut chain5 gChain rH s ψ x =
        μ (fun a => x a.1) * act (byprodH s * op1 hadamardMat) ψ (fun i => x (gChain.out i))) ∧
    ∀ ψ : State 1, ψ ≠ 0 → gadgetOut chain5 gChain rH s ψ ≠ 0

/-- **The `π/2`-phase gadget** (RBB03 Procedure 3, Eq. (31)): for every outcome string, the output is
`μ ⊗ σ_x^{s_2+s_4} σ_z^{s_1+s_2+s_3+1} U_z[π/2] |ψ_in⟩` on qubit `5`. -/
def PhaseGadget : Prop :=
  ∀ s : chain5 → Fin 2, ∃ μ : ({a // a ∉ gChain.CO} → Fin 2) → ℂ, μ ≠ 0 ∧
    (∀ (ψ : State 1) (x : VQubits chain5),
      gadgetOut chain5 gChain rS s ψ x =
        μ (fun a => x a.1) * act (byprodS s * op1 (uzMat (Real.pi / 2))) ψ
          (fun i => x (gChain.out i))) ∧
    ∀ ψ : State 1, ψ ≠ 0 → gadgetOut chain5 gChain rS s ψ ≠ 0

/-- **The statement of item `CLUSTERGATES`**: the CNOT, general rotation, Hadamard and `π/2`-phase
gadgets of RBB03 §II B, unconditionally (every outcome string). -/
def Statement : Prop :=
  CNOTGadget ∧ RotationGadget ∧ HadamardGadget ∧ PhaseGadget

end QCertBench.CLUSTERGATES
