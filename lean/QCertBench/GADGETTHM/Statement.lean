import QCertBench.GADGETTHM.Model

/-!
# GADGETTHM: RBB03 Theorem 1 (statement)

Item `GADGETTHM` (`items/GADGETTHM/ITEM.md`), library block `gadgetthm`. The definitions are in
`QCertBench.GADGETTHM.Model`, whose header quotes the source and lists the model. This file states;
it proves nothing. `QCertBench.GADGETTHM.Main` proves `statement : Statement`.

## What is claimed (reading choice R1)

`Theorem1` (RBB03 Theorem 1, p. 13, with its proof, pp. 14–15). Let `C ⊆ ℤ^d` be a finite cluster,
`g` a gate cluster on it with `n` logical qubits, `U` an `n`-qubit unitary, `r⃗` a measurement
pattern with `r⃗_a ∈ S²` on `C_M` and `s` outcomes. Let `|ψ⟩ = P^{(C_M)}_{{s}}(M) |φ⟩_C`. If
`|ψ⟩ ≠ 0` (issue MBU-1: the proof needs it) and `|ψ⟩` obeys the `2n` eigenvalue equations (82)
with bits `λ_{x,i}, λ_{z,i}`, then there is a nonzero function `μ` of the labels of the qubits
outside `C_O`, the same for every input, such that for every input `|ψ_in⟩` the output of Scheme 1
with the `σ_x`-measurements on `C_I` is

  `|Ψ_out⟩(x) = μ(x restricted to C ∖ C_O) · (U U_Σ |ψ_in⟩)(x ∘ out)`,

with `U_Σ` of Eq. (84). That is, `|Ψ_out⟩ = |μ⟩ ⊗ U U_Σ |ψ_in⟩_{C_O}` (Eqs. (45), (83)): the output
qubits hold `U U_Σ |ψ_in⟩` up to a factor that does not depend on the input (a global phase and a
normalization). Moreover a nonzero input gives a nonzero output (the proof's Eq. (91)).

RBB03's remark before the proof (Eq. (85): the state is "uniquely defined … a product of Bell
states") and the values of the norm factors ("one finds `n'_O(z) = 1/2^n` and `n_O(z) = 1/2^{n/2}`",
p. 15) are not claimed (R10).
-/

namespace QCertBench.GADGETTHM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.CLUSTER

/-- **RBB03 Theorem 1** (p. 13; proof pp. 14–15), with the hypothesis `P^{(C_M)}_{{s}}(M)|φ⟩_C ≠ 0`
that the proof uses (issue MBU-1). -/
def Theorem1 : Prop :=
  ∀ (d n : ℕ) (C : Finset (Site d)) (g : GateCluster C n) (U : Op n)
    (r : C → EuclideanSpace ℝ (Fin 3)) (s : C → Fin 2) (lx lz : Fin n → Fin 2),
    U ∈ Matrix.unitaryGroup (Qubits n) ℂ →
    (∀ a ∈ g.CM, ‖r a‖ = 1) →
    vact (measProj g.CM r s) (clusterState C) ≠ 0 →
    (∀ i, vact (corrX g U i) (vact (measProj g.CM r s) (clusterState C)) =
      (-1 : ℂ) ^ (lx i : ℕ) • vact (measProj g.CM r s) (clusterState C)) →
    (∀ i, vact (corrZ g U i) (vact (measProj g.CM r s) (clusterState C)) =
      (-1 : ℂ) ^ (lz i : ℕ) • vact (measProj g.CM r s) (clusterState C)) →
    ∃ μ : ({a // a ∉ g.CO} → Fin 2) → ℂ, μ ≠ 0 ∧
      (∀ (ψ : State n) (x : VQubits C),
        gadgetOut C g r s ψ x =
          μ (fun a => x a.1) * act (U * byproduct g s lx lz) ψ (fun i => x (g.out i))) ∧
      ∀ ψ : State n, ψ ≠ 0 → gadgetOut C g r s ψ ≠ 0

/-- The item's statement. -/
def Statement : Prop :=
  Theorem1

end QCertBench.GADGETTHM
