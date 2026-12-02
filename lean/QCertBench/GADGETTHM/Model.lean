import QCertBench.CLUSTER.Model

/-!
# GADGETTHM: gate simulation from stabilizer correlations (definitions)

Item `GADGETTHM` (`items/GADGETTHM/ITEM.md`), library block `gadgetthm` (the first block of family
MBUNIV; block `clustergates` uses it). This file only defines. `QCertBench.GADGETTHM.Statement`
states the item's claim. Later items build on these definitions, so they are part of the frozen
statement.

## Source

R. Raussendorf, D. E. Browne, H. J. Briegel, *Measurement-based quantum computation with cluster
states*, arXiv:quant-ph/0301052v2 (library source `RBB03`):
* §II D, Scheme 1, p. 7: the gate cluster `C(g) = C_I(g) ∪ C_M(g) ∪ C_O(g)`, pairwise disjoint
  (Eq. (40)); prepare `|Ψ_in⟩ = |ψ_in⟩_{C_I} ⊗ ⊗_{k∈C_M∪C_O} |+⟩_k` (Eq. (41)); entangle by
  `S^{(C(g))} = ∏_{a,b∈C(g) | b−a∈γ_d} S^{ab}` (Eq. (42)); measure `C_I ∪ C_M` with the projector
  `⊗_k (1 + (−1)^{s_k} r⃗_k·σ⃗^{(k)})/2`, `r⃗_k ∈ S²` (Eq. (43)), so `|Ψ_out⟩ = P S |Ψ_in⟩`
  (Eq. (44)), of the form `(⊗_k |s_k⟩_{k,r⃗_k}) ⊗ |ψ_out⟩_{C_O}` (Eq. (45)).
* §II F, p. 13: Definition 1 (a measurement pattern `M^{(C)} = {r⃗_a ∈ S² | a ∈ C}`, outcomes
  `{s}_C = {s_a ∈ {0,1}}`, the projector `P^{(C)}_{{s}}(M) = ⊗_{k∈C} (1 + (−1)^{s_k} r⃗_k·σ⃗^{(k)})/2`,
  Eqs. (79)–(81)); the labelling conventions (`|C_I(g)| = |C_O(g)| = n`, the qubits of `C_I` and
  `C_O` "ordered from 1 to n in the same way as the logical qubits"); Theorem 1 (Eqs. (82)–(84)).

Formulas checked against rendered PDF pages on 2026-11-12 (RBB03 pp. 7–9, 12–15).

## Model (each point is a reading choice listed in `ITEM.md`)

* **The cluster** is item CLUSTER's: a finite set `C ⊆ ℤ^d` of lattice sites, the qubits are the
  elements of `C`, `|φ⟩_C` is `clusterState C`, and `S^{(C)}` is `entangler C` (RBB03 Eq. (5) =
  Eq. (42)). As in item CLUSTER, connectedness of `C` is not required.
* **A gate cluster** (`GateCluster`): the input and output qubits as two embeddings
  `inp, out : Fin n ↪ C` with disjoint images (their order is the order of the logical qubits);
  `C_I` and `C_O` are their images, and `C_M` is the rest of `C`.
* **Measurement directions** are vectors `r⃗_a ∈ ℝ³` (`EuclideanSpace ℝ (Fin 3)`); `r⃗·σ⃗` is
  `r_1 σ_x + r_2 σ_y + r_3 σ_z` (`blochOp`). The one-qubit projector of outcome `s` is
  `(1 + (−1)^s r⃗·σ⃗)/2` (`blochProj`), and `measProj T r s` is the tensor product of these over the
  qubits of `T`, the identity elsewhere (Eqs. (43), (81)). The `σ_x`-measurements of `C_I` are the
  direction `x̂ = (1, 0, 0)` (`xDir`). Outcomes are one bit per qubit, `s : C → Fin 2` (Eq. (80)).
* **The input** `|ψ_in⟩` is a vector of item CIRCUIT's `n`-qubit register. `readIn g ψ_in` is
  Eq. (41) in coordinates: the entry at a label `x` of `C` is `ψ_in(x ∘ inp)` times the `|+⟩`
  amplitude `(1/√2)^{|C|−n}` of the other qubits.
* **The output** `gadgetOut` is Eq. (44) with Theorem 1's measurements:
  `P^{(C_I)}_{{s}}(X) P^{(C_M)}_{{s}}(M) S^{(C)} |Ψ_in⟩`, the unnormalized post-measurement vector of
  `C` (the source's convention, "modulo norm factor", Eq. (81) and p. 14).
* **Correlation operators** (Eq. (82)): `σ^{(C_I,i)} (U σ^{(i)} U†)^{(C_O)}` is item VREG's `onSite`
  of `σ` on `inp i` times item VREG's `place` of the `n`-qubit operator `U σ^{(i)} U†` on the outputs
  `out` (`corrX`, `corrZ`).
* **The byproduct** `U_Σ = ⊗_{i=1}^n (σ_z^{[i]})^{s_i + λ_{x,i}} (σ_x^{[i]})^{λ_{z,i}}` (Eq. (84)), with
  `s_i` the outcome of the input qubit `inp i`, as an `n`-qubit operator (`byproduct`).
-/

namespace QCertBench.GADGETTHM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.CLUSTER

noncomputable section

universe u

/-! ## Gate clusters (RBB03 Eq. (40) and p. 13) -/

/-- **A gate cluster** on the qubits `V` with `n` logical qubits (RBB03 Eq. (40), p. 13): the input
qubits `C_I` and the output qubits `C_O`, each ordered from `1` to `n` as the logical qubits, as
embeddings of `Fin n`, with `C_I ∩ C_O = ∅`. The body `C_M` is the rest (`C_M`). -/
structure GateCluster (V : Type u) (n : ℕ) where
  /-- The input qubits `C_I`, in the order of the logical qubits. -/
  inp : Fin n ↪ V
  /-- The output qubits `C_O`, in the order of the logical qubits. -/
  out : Fin n ↪ V
  /-- `C_I ∩ C_O = ∅`. -/
  disj : ∀ i j, inp i ≠ out j

namespace GateCluster

variable {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ} (g : GateCluster V n)

/-- The input qubits `C_I(g)`. -/
def CI : Finset V :=
  Finset.univ.map g.inp

/-- The output qubits `C_O(g)`. -/
def CO : Finset V :=
  Finset.univ.map g.out

/-- The body `C_M(g)`: the qubits that are neither inputs nor outputs, so that
`C(g) = C_I ∪ C_M ∪ C_O` with the three parts pairwise disjoint (RBB03 Eq. (40)). -/
def CM : Finset V :=
  Finset.univ \ (g.CI ∪ g.CO)

end GateCluster

/-! ## Measurements (RBB03 Definition 1, Eqs. (43), (79)–(81)) -/

/-- `r⃗·σ⃗ = r_1 σ_x + r_2 σ_y + r_3 σ_z` for `r⃗ ∈ ℝ³` (item PAULI's Pauli matrices). -/
def blochOp (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((r 0 : ℝ) : ℂ) • pauliXMat + ((r 1 : ℝ) : ℂ) • pauliYMat + ((r 2 : ℝ) : ℂ) • pauliZMat

/-- The one-qubit projector of the outcome `s` of the measurement of `r⃗·σ⃗`:
`(1 + (−1)^s r⃗·σ⃗)/2` (a factor of RBB03 Eqs. (43), (81)). -/
def blochProj (r : EuclideanSpace ℝ (Fin 3)) (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ (s : ℕ) • blochOp r)

/-- **The projector of a measurement pattern** on the qubits `T` (RBB03 Eqs. (43), (81)):
`P^{(T)}_{{s}} = ⊗_{k∈T} (1 + (−1)^{s_k} r⃗_k·σ⃗^{(k)})/2`, the identity on the other qubits. -/
def measProj {V : Type u} [Fintype V] [DecidableEq V] (T : Finset V)
    (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2) : VOp V :=
  siteProd fun a => if a ∈ T then blochProj (r a) (s a) else 1

/-- The direction `x̂ = (1, 0, 0)`: measuring `x̂·σ⃗ = σ_x`. -/
def xDir : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

/-! ## Scheme 1 and Theorem 1 (RBB03 Eqs. (41)–(44), (82)–(84)) -/

variable {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}

/-- **The prepared state** (RBB03 Eq. (41)): `|Ψ_in⟩ = |ψ_in⟩_{C_I} ⊗ ⊗_{k∈C_M∪C_O} |+⟩_k`, in
coordinates: the entry at the label `x` is `ψ_in(x ∘ inp) · (1/√2)^{|V|−n}`. -/
def readIn (g : GateCluster V n) (ψ : State n) : VState V :=
  WithLp.toLp 2 fun x =>
    ψ (fun i => x (g.inp i)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (Fintype.card V - n)

/-- **The output of the gate simulation** (RBB03 Eq. (44) with Theorem 1's measurements): the input
read in, entangled by `S^{(C)}`, and projected by the `σ_x`-measurements of `C_I` and the pattern
`r⃗` on `C_M` with the outcomes `s`: `P^{(C_I)}_{{s}}(X) P^{(C_M)}_{{s}}(M) S^{(C)} |Ψ_in⟩` (unnormalized). -/
def gadgetOut {d : ℕ} (C : Finset (Site d)) (g : GateCluster C n) (r : C → EuclideanSpace ℝ (Fin 3))
    (s : C → Fin 2) (ψ : State n) : VState C :=
  vact (measProj g.CI (fun _ => xDir) s * measProj g.CM r s * entangler C) (readIn g ψ)

/-- **The correlation operator** `σ_x^{(C_I,i)} (U σ_x^{(i)} U†)^{(C_O)}` of RBB03 Eq. (82). -/
def corrX (g : GateCluster V n) (U : Op n) (i : Fin n) : VOp V :=
  onSite (g.inp i) pauliXMat * place g.out (U * onSite i pauliXMat * Uᴴ)

/-- **The correlation operator** `σ_z^{(C_I,i)} (U σ_z^{(i)} U†)^{(C_O)}` of RBB03 Eq. (82). -/
def corrZ (g : GateCluster V n) (U : Op n) (i : Fin n) : VOp V :=
  onSite (g.inp i) pauliZMat * place g.out (U * onSite i pauliZMat * Uᴴ)

/-- **The byproduct operator** (RBB03 Eq. (84)):
`U_Σ = ⊗_{i=1}^n (σ_z^{[i]})^{s_i + λ_{x,i}} (σ_x^{[i]})^{λ_{z,i}}`, with `s_i` the outcome of the input
qubit `inp i` and the exponents added modulo 2. -/
def byproduct (g : GateCluster V n) (s : V → Fin 2) (lx lz : Fin n → Fin 2) : Op n :=
  siteProd fun i : Fin n =>
    pauliZMat ^ ((s (g.inp i) + lx i : Fin 2) : ℕ) * pauliXMat ^ ((lz i : Fin 2) : ℕ)

end

end QCertBench.GADGETTHM
