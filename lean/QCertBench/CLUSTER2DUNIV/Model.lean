import QCertBench.CLUSTERGATES.Defs
import QCertBench.DENSITY.Model

/-!
# CLUSTER2DUNIV: concatenating gate simulations on a cluster, removing qubits, propagating
# byproducts (definitions)

Item `CLUSTER2DUNIV` (`items/CLUSTER2DUNIV/ITEM.md`), library block `cluster2duniv` (family MBUNIV),
the "calculus" part (the layout and the universality theorem are item `CLUSTERLAYOUT`). This file
only defines; `QCertBench.CLUSTER2DUNIV.Statement` states the claims. Every definition below is part
of the frozen statement.

## Source

R. Raussendorf, D. E. Browne, H. J. Briegel, *Measurement-based quantum computation with cluster
states*, arXiv:quant-ph/0301052v2 (library source `RBB03`):
* §II C, pp. 6–7, Eqs. (32)–(39): removing the redundant qubits by `σ_z` measurements;
* §II D, pp. 7–10, Eqs. (40)–(68), and App. A, pp. 35–37, Eqs. (A1)–(A5): concatenating gate
  simulations (Scheme 1, the decomposition conditions (48)–(51), the composite (52)–(53), the
  identity (67) and the composed output (68));
* §II E, pp. 10–12, Eqs. (69)–(78): the readout (70)–(71) and the propagation of byproducts
  (72)–(78).

Formulas checked against rendered PDF pages on 2026-11-12 (RBB03 pp. 6–12, 35–37).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Clusters and gate simulations** are items CLUSTER's and GADGETTHM's: a finite `C ⊆ ℤ^d`, the
  entangler `S^{(C)}` (Eq. (42)), a gate cluster with ordered input and output qubits, the projector
  `P^{(T)}` of a measurement pattern (Eq. (43)), and Scheme 1's output `gadgetOut` (Eq. (44)), with
  the inputs measured along `x̂` (Theorem 1's measurements).
* **`Realizes`**: on a branch, a gate simulation outputs `μ(x|_{C∖C_O}) · (U |ψ_in⟩)(x ∘ out)`
  for a nonzero `μ` that does not depend on the input (Eqs. (45)–(46), item CLUSTERGATES's form);
  `U` is the gate with its byproduct, `U_{Σ,g} U_g`.
* **Sub-clusters** inside one cluster `C` are sets `T ⊆ C`; the entangler of `T` is the product of
  `S^{ab}` over the lattice pairs of `C` inside `T` (assignment (A2): the edges of `C(g)` are those
  of the induced subgraph).
* **Concatenation** of two gate simulations on `C₁` and `C₂` with `C₁ ∩ C₂` the outputs of the
  first, which are the inputs of the second, wire by wire (Eqs. (52)–(53) for gates on all logical
  qubits): the composite on `C₁ ∪ C₂` has the inputs of the first and the outputs of the second;
  its pattern is the first's on `C₁ ∖ C₂`, `x̂` on the shared qubits (the second's inputs) and the
  second's on `C₂ ∖ C_I(g₂)`. **Placement side by side** (Eq. (53) with no shared qubit): gates on
  disjoint clusters, the logical qubits of the first then those of the second.
* **Removal** (Eqs. (32)–(39)): the qubits of `C ∖ C_N` are measured along `ẑ`; the flips
  `σ_z^{λ_a}` of Eq. (38) are carried by relabelling the outcomes of `C_N` (rule 2 of Eq. (39))
  and, on the outputs, by a `σ_z` byproduct.
* **Byproducts** are Pauli operators `⊗_i σ_x^{x_i} σ_z^{z_i}` on the logical qubits (Eq. (69));
  the gates are CNOT, the rotation `U_Rot[ξ, η, ζ]` (Eq. (25)), `H` and `U_z[π/2]` (item
  CLUSTERGATES's matrices).
-/

namespace QCertBench.CLUSTER2DUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GRAPHSTATE QCertBench.GADGETTHM QCertBench.CLUSTERGATES

noncomputable section

variable {d : ℕ}

/-! ## Gate simulations -/

/-- **A gate simulation realizes `U` on a branch** (RBB03 Eqs. (45)–(46)): with the measurement
pattern `r` and the outcomes `s`, Scheme 1's output (item GADGETTHM's `gadgetOut`) is
`μ(x|_{C∖C_O}) · (U |ψ_in⟩)(x ∘ out)` for every input `ψ_in`, with `μ ≠ 0` the same for every
input. -/
def Realizes {n : ℕ} (C : Finset (Site d)) (g : GateCluster C n) (r : C → EuclideanSpace ℝ (Fin 3))
    (s : C → Fin 2) (U : Op n) : Prop :=
  ∃ μ : ({a // a ∉ g.CO} → Fin 2) → ℂ, μ ≠ 0 ∧
    ∀ (ψ : State n) (x : VQubits C),
      gadgetOut C g r s ψ x = μ (fun a => x a.1) * act U ψ (fun i => x (g.out i))

/-! ## Sub-clusters of one cluster (RBB03 Eqs. (42), (49)–(51), (A2)) -/

/-- The lattice pairs of `C` with both ends in `T`: the edges of the induced subgraph `G[T]`
(assignment (A2)). -/
def pairsIn (C : Finset (Site d)) (T : Finset C) : Finset (C × C) :=
  (latticePairs C).filter fun p => p.1 ∈ T ∧ p.2 ∈ T

/-- **`S^{(T)}`** for `T ⊆ C` (RBB03 Eqs. (42), (54), (56)): the product of `S^{ab}` over the lattice
pairs of `C` inside `T`. -/
def subEntangler (C : Finset (Site d)) (T : Finset C) : VOp C :=
  (pairsIn C T).noncommProd (fun p => cz p.1 p.2) (cz_pairs_pairwise _)

/-! ## Two clusters joined -/

/-- `C₁` inside `C₁ ∪ C₂`. -/
def inclL (C₁ C₂ : Finset (Site d)) : C₁ ↪ (C₁ ∪ C₂ : Finset (Site d)) :=
  ⟨fun a => ⟨a.1, Finset.mem_union_left _ a.2⟩,
    fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩

/-- `C₂` inside `C₁ ∪ C₂`. -/
def inclR (C₁ C₂ : Finset (Site d)) : C₂ ↪ (C₁ ∪ C₂ : Finset (Site d)) :=
  ⟨fun a => ⟨a.1, Finset.mem_union_right _ a.2⟩,
    fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩

/-- A function on `C₁ ∪ C₂` from one on `C₁` and one on `C₂`: the second on `C₂`, the first on
`C₁ ∖ C₂`. -/
def glue {α : Type*} {C₁ C₂ : Finset (Site d)} (f₁ : C₁ → α) (f₂ : C₂ → α) :
    (C₁ ∪ C₂ : Finset (Site d)) → α :=
  fun a => if h : a.1 ∈ C₂ then f₂ ⟨a.1, h⟩ else
    f₁ ⟨a.1, (Finset.mem_union.1 a.2).resolve_right h⟩

/-- **The concatenation `g₂ ∘ g₁`** (RBB03 Eqs. (52)–(53)) of gate simulations on all `n` logical
qubits, on `C₁ ∪ C₂`: the inputs of `g₁` and the outputs of `g₂`. The hypothesis `hov` (the clusters
share only outputs of `g₁`) makes them disjoint. -/
def seqGate {n : ℕ} {C₁ C₂ : Finset (Site d)} (g₁ : GateCluster C₁ n) (g₂ : GateCluster C₂ n)
    (hov : ∀ a ∈ C₁, a ∈ C₂ → ∃ i, ((g₁.out i : C₁) : Site d) = a) :
    GateCluster (C₁ ∪ C₂ : Finset (Site d)) n where
  inp := g₁.inp.trans (inclL C₁ C₂)
  out := g₂.out.trans (inclR C₁ C₂)
  disj i j h := by
    have h' : ((g₁.inp i : C₁) : Site d) = ((g₂.out j : C₂) : Site d) := congrArg Subtype.val h
    obtain ⟨k, hk⟩ := hov _ (g₁.inp i).2 (h' ▸ (g₂.out j).2)
    exact g₁.disj i k (Subtype.ext hk.symm)

/-- **The pattern of `g₂ ∘ g₁`**: `g₂`'s on `C₂`, with `x̂` on the inputs of `g₂` (measured as inputs
of the second gate, Scheme 1), and `g₁`'s on `C₁ ∖ C₂`. -/
def seqDir {n : ℕ} {C₁ C₂ : Finset (Site d)} (g₂ : GateCluster C₂ n)
    (r₁ : C₁ → EuclideanSpace ℝ (Fin 3)) (r₂ : C₂ → EuclideanSpace ℝ (Fin 3)) :
    (C₁ ∪ C₂ : Finset (Site d)) → EuclideanSpace ℝ (Fin 3) :=
  glue r₁ fun b => if b ∈ g₂.CI then xDir else r₂ b

/-- **Two gate simulations side by side** on disjoint clusters (RBB03 Eq. (53) with no shared
qubit), on `C₁ ∪ C₂` with `n₁ + n₂` logical qubits: those of `g₁` first. -/
def parGate {n₁ n₂ : ℕ} {C₁ C₂ : Finset (Site d)} (g₁ : GateCluster C₁ n₁)
    (g₂ : GateCluster C₂ n₂) (h : Disjoint C₁ C₂) :
    GateCluster (C₁ ∪ C₂ : Finset (Site d)) (n₁ + n₂) where
  inp := ⟨fun i => Sum.elim (fun a => inclL C₁ C₂ (g₁.inp a)) (fun b => inclR C₁ C₂ (g₂.inp b))
      (finSumFinEquiv.symm i),
    (Function.Injective.sumElim ((inclL C₁ C₂).injective.comp g₁.inp.injective)
      ((inclR C₁ C₂).injective.comp g₂.inp.injective)
      (fun a b hab => Finset.disjoint_left.1 h (g₁.inp a).2
        ((congrArg Subtype.val hab : ((g₁.inp a : C₁) : Site d) = (g₂.inp b : C₂)) ▸
          (g₂.inp b).2))).comp finSumFinEquiv.symm.injective⟩
  out := ⟨fun i => Sum.elim (fun a => inclL C₁ C₂ (g₁.out a)) (fun b => inclR C₁ C₂ (g₂.out b))
      (finSumFinEquiv.symm i),
    (Function.Injective.sumElim ((inclL C₁ C₂).injective.comp g₁.out.injective)
      ((inclR C₁ C₂).injective.comp g₂.out.injective)
      (fun a b hab => Finset.disjoint_left.1 h (g₁.out a).2
        ((congrArg Subtype.val hab : ((g₁.out a : C₁) : Site d) = (g₂.out b : C₂)) ▸
          (g₂.out b).2))).comp finSumFinEquiv.symm.injective⟩
  disj i j hij := by
    simp only [Function.Embedding.coeFn_mk] at hij
    rcases hi : finSumFinEquiv.symm i with a | a <;> rcases hj : finSumFinEquiv.symm j with b | b <;>
      rw [hi, hj] at hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
    · exact g₁.disj a b ((inclL C₁ C₂).injective hij)
    · exact Finset.disjoint_left.1 h (g₁.inp a).2
        ((congrArg Subtype.val hij : ((g₁.inp a : C₁) : Site d) = (g₂.out b : C₂)) ▸ (g₂.out b).2)
    · exact Finset.disjoint_left.1 h (g₁.out b).2
        ((congrArg Subtype.val hij : ((g₂.inp a : C₂) : Site d) = (g₁.out b : C₁)) ▸ (g₂.inp a).2)
    · exact g₂.disj a b ((inclR C₁ C₂).injective hij)

/-! ## Removing qubits by `σ_z` measurements (RBB03 Eqs. (32)–(39)) -/

/-- The direction `ẑ = (0, 0, 1)`: measuring `ẑ·σ⃗ = σ_z`. -/
def zDir : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 2 1

/-- `C_N` inside `C`. -/
def inclSub {N C : Finset (Site d)} (hN : N ⊆ C) : N ↪ C :=
  ⟨fun a => ⟨a.1, hN a.2⟩,
    fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩

/-- A gate simulation on `C_N ⊆ C`, read on `C`: the same input and output qubits. -/
def liftGate {n : ℕ} {N C : Finset (Site d)} (hN : N ⊆ C) (g : GateCluster N n) :
    GateCluster C n where
  inp := g.inp.trans (inclSub hN)
  out := g.out.trans (inclSub hN)
  disj i j h := g.disj i j ((inclSub hN).injective h)

/-- **The pattern on `C`**: the pattern `r` on `C_N`, and `σ_z` on the redundant qubits `C ∖ C_N`
(RBB03 p. 6: "it suffices to measure each of them in the `z`-eigenbasis"). -/
def extendZ {N C : Finset (Site d)} (_hN : N ⊆ C) (r : N → EuclideanSpace ℝ (Fin 3)) :
    C → EuclideanSpace ℝ (Fin 3) :=
  fun a => if h : a.1 ∈ N then r ⟨a.1, h⟩ else zDir

/-- **The flip bits** `λ_a = Σ_{b ∈ nbgh(a) ∩ (C∖C_N)} s_b mod 2` of RBB03 Eq. (36) (with all
`κ = 0`), for `a ∈ C_N`: the outcomes of the redundant lattice neighbours of `a`. -/
def flipBits {N C : Finset (Site d)} (_hN : N ⊆ C) (s : C → Fin 2) (a : N) : Fin 2 :=
  ∑ b ∈ Finset.univ.filter (fun b : C => b.1 ∉ N ∧ (lattice d).Adj a.1 b.1), s b

/-- **The relabelled outcomes on `C_N`** (rule 2 of RBB03 Eq. (39) made exact): the outcome of
`a ∈ C_N` plus its flip bit. -/
def shiftOut {N C : Finset (Site d)} (hN : N ⊆ C) (s : C → Fin 2) (a : N) : Fin 2 :=
  s (inclSub hN a) + flipBits hN s a

/-- **The flips left on the outputs** (RBB03 Eq. (38) on `C_O`): `⊗_i σ_z^{λ_{out i}}` on the
logical qubits. -/
def outFlip {n : ℕ} {N : Finset (Site d)} (g : GateCluster N n) (l : N → Fin 2) : Op n :=
  siteProd fun i : Fin n => pauliZMat ^ (l (g.out i) : ℕ)

/-! ## Byproducts and their propagation (RBB03 Eqs. (69), (72)–(78)) -/

/-- **A byproduct operator** `U_Σ = ⊗_{i=1}^n (σ_x^{[i]})^{x_i} (σ_z^{[i]})^{z_i}` (RBB03 Eq. (69))
on `n` logical qubits, with exponents `b = (x, z)`. -/
def byp {n : ℕ} (b : (Fin n → Fin 2) × (Fin n → Fin 2)) : Op n :=
  siteProd fun i : Fin n => pauliXMat ^ (b.1 i : ℕ) * pauliZMat ^ (b.2 i : ℕ)

/-- **The gates of a network** (RBB03 §II B, §II E): CNOT with control `c` and target `t`, the
general rotation `U_Rot[ξ, η, ζ]` (Eq. (25)), the Hadamard gate and the `π/2`-phase gate
`U_z[π/2]`, each on given logical qubits. -/
inductive Sym (n : ℕ) : Type
  /-- `CNOT(c, t)`. -/
  | cnot (c t : Fin n) (h : c ≠ t)
  /-- `U_Rot[ξ, η, ζ]` on qubit `i`. -/
  | rot (i : Fin n) (ξ η ζ : ℝ)
  /-- `H` on qubit `i`. -/
  | had (i : Fin n)
  /-- `U_z[π/2]` on qubit `i`. -/
  | phaseS (i : Fin n)

/-- The operator of a gate on the `n` logical qubits (item CIRCUIT's `embed`). -/
def symOp {n : ℕ} : Sym n → Op n
  | .cnot c t h => embed (sitePair c t h) (Gate.mat Gate.CNOT)
  | .rot i ξ η ζ => embed (site i) (op1 (uRot ξ η ζ))
  | .had i => embed (site i) (op1 hadamardMat)
  | .phaseS i => embed (site i) (op1 (uzMat (Real.pi / 2)))

/-- The operator of a sequence of gates, the first gate acting first: `U_{g_N} ⋯ U_{g_1}`. -/
def symsOp {n : ℕ} : List (Sym n) → Op n
  | [] => 1
  | g :: L => symsOp L * symOp g

/-- **Propagating a byproduct through a gate** (RBB03 Eqs. (72)–(74)): the exponents of the
byproduct after the gate. CNOT maps `σ_x^{(c)}` to `σ_x^{(c)}σ_x^{(t)}` and `σ_z^{(t)}` to
`σ_z^{(c)}σ_z^{(t)}`; the rotation leaves the byproduct unchanged (its angles change instead);
`H` exchanges `σ_x` and `σ_z`; `U_z[π/2]` maps `σ_x` to `σ_y ∝ σ_x σ_z`. -/
def propagate {n : ℕ} : Sym n → (Fin n → Fin 2) × (Fin n → Fin 2) → (Fin n → Fin 2) × (Fin n → Fin 2)
  | .cnot c t _, b => (Function.update b.1 t (b.1 t + b.1 c), Function.update b.2 c (b.2 c + b.2 t))
  | .rot _ _ _ _, b => b
  | .had i, b => (Function.update b.1 i (b.2 i), Function.update b.2 i (b.1 i))
  | .phaseS i, b => (b.1, Function.update b.2 i (b.2 i + b.1 i))

/-- **The gate realized in place of `g` when the byproduct `b` precedes it** (RBB03 Eqs. (73),
(77), (78)): a rotation on qubit `i` with the angles `((−1)^{z_i} ξ, (−1)^{x_i} η, (−1)^{z_i} ζ)`;
the gates of the Clifford group are unchanged. -/
def adapt {n : ℕ} : Sym n → (Fin n → Fin 2) × (Fin n → Fin 2) → Sym n
  | .rot i ξ η ζ, b =>
      .rot i ((-1) ^ (b.2 i : ℕ) * ξ) ((-1) ^ (b.1 i : ℕ) * η) ((-1) ^ (b.2 i : ℕ) * ζ)
  | g, _ => g

/-- **The byproduct after a sequence of gate simulations** (RBB03 Eqs. (75)–(76)): starting from the
byproduct `b`, each step propagates it through its gate and adds the byproduct `B` of the step's
simulation. -/
def accByp {n : ℕ} :
    List (Sym n × ((Fin n → Fin 2) × (Fin n → Fin 2))) →
      (Fin n → Fin 2) × (Fin n → Fin 2) → (Fin n → Fin 2) × (Fin n → Fin 2)
  | [], b => b
  | (g, B) :: L, b => accByp L (propagate g b + B)

/-- **The operator realized by a sequence of gate simulations** (RBB03 Eq. (68) with the angles
adapted, Eq. (78)): each step realizes `U_{Σ} U'_g`, the gate adapted to the byproduct accumulated
before it, followed by the step's byproduct `B`; the first step acts first. -/
def stepsOp {n : ℕ} :
    List (Sym n × ((Fin n → Fin 2) × (Fin n → Fin 2))) → (Fin n → Fin 2) × (Fin n → Fin 2) → Op n
  | [], _ => 1
  | (g, B) :: L, b => stepsOp L (propagate g b + B) * (byp B * symOp (adapt g b))

end

end QCertBench.CLUSTER2DUNIV
