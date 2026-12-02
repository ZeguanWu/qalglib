import QCertBench.CLUSTER2DUNIV.Model

/-!
# CLUSTER2DUNIV: concatenating gate simulations on a cluster, removing qubits, propagating
# byproducts (statement)

Item `CLUSTER2DUNIV` (`items/CLUSTER2DUNIV/ITEM.md`), library block `cluster2duniv`, the calculus
part. The definitions are in `QCertBench.CLUSTER2DUNIV.Model`; this file states the claims and
proves nothing. `QCertBench.CLUSTER2DUNIV.Main` proves `statement : Statement`.

## What is claimed (reading choices R1–R6 in `ITEM.md`)

* `Concatenation`: RBB03 Eq. (67), `P₂ S₂ P₁ S₁ = P^{(C_I(g) ∪ C_M(g))} S^{(C(g))}`, for two
  sub-clusters of one cluster with the induced edges (A2), overlapping only in outputs of the first
  that are inputs of the second, with no edge among the inputs of the second (A3) and every edge of
  `C(g₁) ∪ C(g₂)` inside one of them (49); the sections of the composite are those of Eq. (53).
* `ConcatOutput`: RBB03 Eq. (68) for two gates on all logical qubits: if `g₁` realizes `U₁` and
  `g₂` realizes `U₂` on their branches, the concatenation realizes `U₂ U₁`.
* `SideBySide`: two gate simulations on disjoint clusters with no lattice edge between them realize
  `U₁ ⊗ U₂` (Eq. (53) with no shared qubit).
* `Removal`: RBB03 Eqs. (32)–(39): measuring the redundant qubits `C ∖ C_N` along `ẑ` leaves the
  simulation on `C_N` with the outcomes relabelled by the flip bits of Eq. (36) and a `σ_z`
  byproduct on the outputs, when `C_N` is measured in the `x`-`y` plane.
* `PrintedRelations`: RBB03 Eqs. (72)–(74) as printed.
* `Propagation`: RBB03 Eqs. (75)–(78): one step, a whole sequence, the Clifford gates unchanged
  (77), and the adapted rotation as the rotation conjugated by the earlier byproduct (78); all up to
  a global phase.
* `Readout`: RBB03 Eqs. (70)–(71): a `σ_z` readout of `U_Σ |ψ_out⟩` with outcomes `s` is that of
  `|ψ_out⟩` with outcomes `s + x`.

Not claimed (`ITEM.md`): App. A's closing sentence as printed (false for (49), issue R2), the layout
and universality (item CLUSTERLAYOUT), the resource bounds (137)–(140) and RB02 Eq. (104) (issue
MBU-3), the long-range CNOT of §IV C, round counts, the single Clifford round (block cliffordround).
-/

namespace QCertBench.CLUSTER2DUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.CLUSTERGATES

/-- **RBB03 Eq. (67)** (§II D, with the decomposition conditions (49)–(51) and App. A's (A2)–(A3)):
for sub-clusters `T₁ = C(g₁)` and `T₂ = C(g₂)` of a cluster `C`, with outputs `O₁ ⊆ T₁`, inputs
`I₂ ⊆ T₂` and outputs `O₂ ⊆ T₂` (disjoint from `I₂`), overlapping only in `O₁ ∩ I₂`, with no
lattice edge inside `I₂` (A3), and every lattice edge of `T₁ ∪ T₂` inside `T₁` or inside `T₂` (49):
the sequential procedure `P₂ S₂ P₁ S₁` (Eq. (58)) equals Scheme 1 on `C(g) = T₁ ∪ T₂` (Eq. (61)),
whose measured qubits are `C(g) ∖ C_O(g)` with `C_O(g) = O₂ ∪ (O₁ ∖ I₂)` (Eq. (53)), for every
pattern `r` and every outcome string `s`. -/
def Concatenation : Prop :=
  ∀ (d : ℕ) (C : Finset (Site d)) (T₁ T₂ O₁ I₂ O₂ : Finset C)
    (r : C → EuclideanSpace ℝ (Fin 3)) (s : C → Fin 2),
    O₁ ⊆ T₁ → I₂ ⊆ T₂ → O₂ ⊆ T₂ → Disjoint I₂ O₂ →
    T₁ ∩ T₂ ⊆ O₁ ∩ I₂ →
    (∀ p ∈ latticePairs C, p.1 ∈ I₂ → p.2 ∉ I₂) →
    (∀ p ∈ latticePairs C, p.1 ∈ T₁ ∪ T₂ → p.2 ∈ T₁ ∪ T₂ →
      (p.1 ∈ T₁ ∧ p.2 ∈ T₁) ∨ (p.1 ∈ T₂ ∧ p.2 ∈ T₂)) →
    measProj (T₂ \ O₂) r s * subEntangler C T₂ * measProj (T₁ \ O₁) r s * subEntangler C T₁ =
      measProj ((T₁ ∪ T₂) \ (O₂ ∪ (O₁ \ I₂))) r s * subEntangler C (T₁ ∪ T₂)

/-- **RBB03 Eq. (68)** for two gates on all `n` logical qubits (Eqs. (52)–(53), (58)–(60)): `g₁`
on `C₁` and `g₂` on `C₂ ⊆ ℤ^d`, the outputs of `g₁` the inputs of `g₂` wire by wire, the clusters
sharing only these qubits, with no lattice edge between two of them (A3) and none between
`C₁ ∖ C₂` and `C₂ ∖ C₁` (49). If `g₁` realizes `U₁` on the branch `s₁` and `g₂` realizes `U₂` on the
branch `s₂`, their concatenation realizes `U₂ U₁` on the joined branch. -/
def ConcatOutput : Prop :=
  ∀ (d n : ℕ) (C₁ C₂ : Finset (Site d)) (g₁ : GateCluster C₁ n) (g₂ : GateCluster C₂ n)
    (hov : ∀ a ∈ C₁, a ∈ C₂ → ∃ i, ((g₁.out i : C₁) : Site d) = a)
    (r₁ : C₁ → EuclideanSpace ℝ (Fin 3)) (r₂ : C₂ → EuclideanSpace ℝ (Fin 3))
    (s₁ : C₁ → Fin 2) (s₂ : C₂ → Fin 2) (U₁ U₂ : Op n),
    (∀ i, ((g₁.out i : C₁) : Site d) = (g₂.inp i : C₂)) →
    (∀ i j, ((g₁.out j : C₁) : Site d) - (g₁.out i : C₁) ∉ gamma d) →
    (∀ a ∈ C₁, a ∉ C₂ → ∀ b ∈ C₂, b ∉ C₁ → b - a ∉ gamma d ∧ a - b ∉ gamma d) →
    Realizes C₁ g₁ r₁ s₁ U₁ → Realizes C₂ g₂ r₂ s₂ U₂ →
    Realizes (C₁ ∪ C₂) (seqGate g₁ g₂ hov) (seqDir g₂ r₁ r₂) (glue s₁ s₂) (U₂ * U₁)

/-- **Two gate simulations side by side** (RBB03 Eq. (53) with no shared qubit, and Eq. (66)): on
disjoint clusters with no lattice edge between them, if `g₁` realizes `U₁` and `g₂` realizes `U₂`,
the two together realize `U₁ ⊗ U₂` (item DENSITY's `kron`, the logical qubits of `g₁` first). -/
def SideBySide : Prop :=
  ∀ (d n₁ n₂ : ℕ) (C₁ C₂ : Finset (Site d)) (g₁ : GateCluster C₁ n₁) (g₂ : GateCluster C₂ n₂)
    (h : Disjoint C₁ C₂) (r₁ : C₁ → EuclideanSpace ℝ (Fin 3)) (r₂ : C₂ → EuclideanSpace ℝ (Fin 3))
    (s₁ : C₁ → Fin 2) (s₂ : C₂ → Fin 2) (U₁ : Op n₁) (U₂ : Op n₂),
    (∀ a ∈ C₁, ∀ b ∈ C₂, b - a ∉ gamma d ∧ a - b ∉ gamma d) →
    Realizes C₁ g₁ r₁ s₁ U₁ → Realizes C₂ g₂ r₂ s₂ U₂ →
    Realizes (C₁ ∪ C₂) (parGate g₁ g₂ h) (glue r₁ r₂) (glue s₁ s₂) (QCertBench.DENSITY.kron U₁ U₂)

/-- **Removing the redundant qubits** (RBB03 Eqs. (32)–(39)): a gate simulation `g` on `C_N ⊆ C`
whose body is measured in the `x`-`y` plane (the bases of Eqs. (27)–(31) and `σ_x`, `σ_y`), read on
`C` with the qubits of `C ∖ C_N` measured along `ẑ`: if `g` realizes `U` on `C_N` with the
outcomes relabelled by the flip bits `λ` of Eq. (36), it realizes `σ_z^{λ_out} U` on `C` with the
original outcomes. -/
def Removal : Prop :=
  ∀ (d n : ℕ) (C N : Finset (Site d)) (hN : N ⊆ C) (g : GateCluster N n)
    (r : N → EuclideanSpace ℝ (Fin 3)) (s : C → Fin 2) (U : Op n),
    (∀ a ∈ g.CM, r a 2 = 0) →
    Realizes N g r (shiftOut hN s) U →
    Realizes C (liftGate hN g) (extendZ hN r) s (outFlip g (flipBits hN s) * U)

/-- **RBB03 Eqs. (72)–(74)** as printed: for CNOT (control on the first of its two qubits)
`CNOT σ_x^{(t)} = σ_x^{(t)} CNOT`, `CNOT σ_x^{(c)} = σ_x^{(c)} σ_x^{(t)} CNOT`,
`CNOT σ_z^{(t)} = σ_z^{(c)} σ_z^{(t)} CNOT`, `CNOT σ_z^{(c)} = σ_z^{(c)} CNOT`; for the general
rotation `U_Rot[ξ, η, ζ] σ_x = σ_x U_Rot[ξ, −η, ζ]`, `U_Rot[ξ, η, ζ] σ_z = σ_z U_Rot[−ξ, η, −ζ]`;
`H σ_x = σ_z H`, `H σ_z = σ_x H`, `U_z[π/2] σ_x = σ_y U_z[π/2]`, `U_z[π/2] σ_z = σ_z U_z[π/2]`. -/
def PrintedRelations : Prop :=
  Gate.mat Gate.CNOT * byp (![0, 1], 0) = byp (![0, 1], 0) * Gate.mat Gate.CNOT ∧
  Gate.mat Gate.CNOT * byp (![1, 0], 0) = byp (![1, 1], 0) * Gate.mat Gate.CNOT ∧
  Gate.mat Gate.CNOT * byp (0, ![0, 1]) = byp (0, ![1, 1]) * Gate.mat Gate.CNOT ∧
  Gate.mat Gate.CNOT * byp (0, ![1, 0]) = byp (0, ![1, 0]) * Gate.mat Gate.CNOT ∧
  (∀ ξ η ζ : ℝ, uRot ξ η ζ * pauliXMat = pauliXMat * uRot ξ (-η) ζ ∧
    uRot ξ η ζ * pauliZMat = pauliZMat * uRot (-ξ) η (-ζ)) ∧
  hadamardMat * pauliXMat = pauliZMat * hadamardMat ∧
  hadamardMat * pauliZMat = pauliXMat * hadamardMat ∧
  uzMat (Real.pi / 2) * pauliXMat = pauliYMat * uzMat (Real.pi / 2) ∧
  uzMat (Real.pi / 2) * pauliZMat = pauliZMat * uzMat (Real.pi / 2)

/-- **Propagating the byproducts** (RBB03 Eqs. (75)–(78)), up to a global phase:
* one step: the gate adapted to the byproduct `b` before it, applied after `b`, is the propagated
  byproduct after the gate;
* a sequence (Eqs. (75)–(76)): the operator realized by the steps, each with its gate adapted to the
  byproduct accumulated before it and followed by its own byproduct, is the accumulated byproduct
  after the network `U_{g_N} ⋯ U_{g_1}`;
* Eq. (77): the gates of the Clifford group (CNOT, `H`, `U_z[π/2]`) are not adapted;
* Eq. (78): the adapted rotation is the rotation conjugated by the earlier byproduct. -/
def Propagation : Prop :=
  (∀ (n : ℕ) (g : Sym n) (b : (Fin n → Fin 2) × (Fin n → Fin 2)), ∃ c : ℂ, ‖c‖ = 1 ∧
    symOp (adapt g b) * byp b = c • (byp (propagate g b) * symOp g)) ∧
  (∀ (n : ℕ) (L : List (Sym n × ((Fin n → Fin 2) × (Fin n → Fin 2))))
      (b : (Fin n → Fin 2) × (Fin n → Fin 2)), ∃ c : ℂ, ‖c‖ = 1 ∧
    stepsOp L b * byp b = c • (byp (accByp L b) * symsOp (L.map Prod.fst))) ∧
  (∀ (n : ℕ) (g : Sym n) (b : (Fin n → Fin 2) × (Fin n → Fin 2)),
    (∀ i ξ η ζ, g ≠ .rot i ξ η ζ) → adapt g b = g) ∧
  ∀ (n : ℕ) (i : Fin n) (ξ η ζ : ℝ) (b : (Fin n → Fin 2) × (Fin n → Fin 2)),
    symOp (adapt (.rot i ξ η ζ) b) = byp b * symOp (.rot i ξ η ζ) * (byp b)ᴴ

/-- **The readout** (RBB03 Eqs. (70)–(71)): projecting `U_Σ |ψ⟩`, with `U_Σ = σ_x^x σ_z^z`, on the
computational basis state `|s⟩` is `U_Σ` after projecting `|ψ⟩` on `|s + x⟩`; so the outcome `s`
of a `σ_z` readout of `U_Σ |ψ⟩` has the probability of the outcome `s′ = s + x` for `|ψ⟩`. -/
def Readout : Prop :=
  ∀ (n : ℕ) (b : (Fin n → Fin 2) × (Fin n → Fin 2)) (s : Fin n → Fin 2),
    proj s * byp b = byp b * proj (s + b.1) ∧
    ∀ φ : State n, ‖act (proj s) (act (byp b) φ)‖ = ‖act (proj (s + b.1)) φ‖

/-- **The statement of item `CLUSTER2DUNIV`**. -/
def Statement : Prop :=
  Concatenation ∧ ConcatOutput ∧ SideBySide ∧ Removal ∧ PrintedRelations ∧ Propagation ∧ Readout

end QCertBench.CLUSTER2DUNIV
