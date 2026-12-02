import QCertBench.ZZPATTERN.Model
import QCertBench.PAULIYZ.Defs

/-!
# COMPACTIFY: the compactified cluster for `R_zz` (definitions)

Item `COMPACTIFY` (`items/COMPACTIFY/ITEM.md`), library block `compactify` (family MBSIM). This file
only defines; `QCertBench.COMPACTIFY.Statement` states the item's claims. Later MBSIM items
(`kitaevmbqc`, `hubbardmbqc`) count measurements on compactified clusters, so every definition below
is part of the frozen statement.

## Sources

* S. Lee, J. Qin, R. Raussendorf, E. Sela, V. W. Scarola, *Measurement-based time evolution for
  quantum simulation of fermionic systems*, arXiv:2110.14642v2 (library source `LQRSS22`):
  Supplemental Material §II, Eqs. (S25)–(S29), Fig. S2 and Steps 1–7 (SM pp. 4–6, PDF pp. 11–13;
  SM page `k` is PDF page `k + 7`); main text p. 2, Fig. 1(c) and "12(10) to 5(3)".
* M. Hein, J. Eisert, H. J. Briegel, arXiv:quant-ph/0307130v7 (library source `HEB04`),
  Proposition 1, the SM's theorem [5]: items PAULIYZ (blocks `pauliyz`, `paulix`) and LOCALCOMP.

Formulas checked against rendered PDF pages on 2026-11-16 (LQRSS22 PDF pp. 2, 11–13; (S27)–(S29)
at 300 dpi; every panel of Fig. S2 at 300 dpi).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Sites and the 12-qubit pattern** are item ZZPATTERN's: the sites `(c, r)` of Fig. S1(a) and
  Fig. S2 are `sq c r`, the cluster is `sites₂` with item CLUSTER's graph, the gate cluster `g₂`
  (inputs `(1,1), (1,3)`, outputs `(5,1), (5,3)`), the first round `round1₂` and the central qubit
  `(2,2)`. The SM's projected sites are `j₁ = (2,1)`, `j₂ = (2,3)`, `j₃ = (3,1)`, `j₄ = (3,3)`,
  `j₅ = (4,1)`, `j₆ = (4,3)`, `j₇ = (3,2)`, exactly `round1₂`, with the special neighbours
  `k₁ = (3,1)`, `k₂ = (3,3)`, `k₅ = (5,1)`, `k₆ = (5,3)`, `k₇ = (2,2)`.
* **Outcomes** are bits, `0` for the eigenvalue `+1` (`m = +`) and `1` for `−1`; an outcome string is
  `s : sites₂ → Fin 2`, as in item ZZPATTERN. The SM's `m_t` is the bit `s j_t`.
* **The graph steps of (S26)** are written on the fixed vertex type `sites₂`: removing a measured
  vertex `j` (`G − {j}`) is `isolate G j`, which deletes the edges at `j` and leaves `j` as an
  isolated vertex; the remaining vertices are the ones not yet measured. A `σ_x` step with special
  neighbour `k` is `xStep G j k = τ_k(τ_j ∘ τ_k(G) − {j})` with item LOCALCOMP's `localComp` as `τ`;
  the effective `σ_z` steps 3 and 4 are `zStep G j = G − {j}`. The steps of SM pp. 5–6 give
  `G₁, …, G₇`.
* **The compactified cluster** (Fig. 1(c) right, Fig. S2 (7d)) has the five sites `(1,1), (1,3),
  (2,2), (5,1), (5,3)` (`ccs₂`) and the four edges `(1,1)–(2,2)`, `(1,3)–(2,2)`, `(1,1)–(5,3)`,
  `(1,3)–(5,1)` (`ccsGraph₂`; `ccsLift` is the same graph on `sites₂` with the measured vertices
  isolated). Its gate cluster `gc₂` has the inputs and outputs of `g₂`; its body is the centre.
* **The local unitaries** of (S25), (S27) are those of the seven steps, propagated as the SM says
  ("a Pauli `Z` flips the sign"; the quarter turns `√(±iσ) = e^{±iπσ/4}` of (S28)–(S29), item
  LOCALCOMP's `expPauli`), with the two printed signs of (S28)–(S29) corrected (issue MBS-12): the
  effective outcomes are `−m₁m₃`, `−m₂m₄` (steps 3, 4, `σ_z`) and `m₁m₅`, `m₂m₆`, `m₁m₂m₇` (steps
  5, 6, 7, `σ_x`). On the five remaining qubits they multiply to `ccsLU s = ⊗_v ccsFactor s v`.
  Each exponent of `ccsFactor` is written as the sum of the contributions of the steps, in the
  order `U^{(j₁)} ⋯ U^{(j₇)}` of the successive applications of (S25).
* **The compactified state**: after the seven projectors, the measured qubits are in the
  eigenvectors `|x, m_t⟩` (item PAULIYZ's `xKet`) and the remaining five in a state `χ` of `ccs₂`
  (`compactState s χ`).
* **The pattern on the compactified cluster** (`luOut`): Scheme 1 of RBB03 (item GADGETTHM's
  `gadgetOut`) on the graph state of a graph `G` with the local unitary `L` of (S25) after the
  entangling: the input `ψ` read in, `∏ CZ` of `G` (item GRAPHSTATE's `czProd`), then `L`, then
  the inputs measured along `x̂` and the body along `r⃗`. `LURealizes` is item CLUSTER2DUNIV's
  `Realizes` for this output.
-/

namespace QCertBench.COMPACTIFY

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GRAPHSTATE QCertBench.LOCALCOMP QCertBench.GADGETTHM QCertBench.ZZPATTERN

noncomputable section

universe u

/-! ## Graph steps of (S26) on a fixed vertex type -/

section Steps

variable {V : Type u}

/-- **`G − {j}` on the vertex type of `G`**: the edges at `j` are deleted and `j` stays as an
isolated vertex. -/
def isolate (G : SimpleGraph V) (j : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ≠ j ∧ v ≠ j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    DecidableRel (isolate G j).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u v ∧ u ≠ j ∧ v ≠ j))

/-- **The `σ_x` step of (S26)**: `τ_k(τ_j ∘ τ_k(G) − {j})` for the measured vertex `j` and the special
neighbour `k` (item LOCALCOMP's `localComp` as `τ`). -/
def xStep (G : SimpleGraph V) (j k : V) : SimpleGraph V :=
  localComp (isolate (localComp (localComp G k) j) j) k

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (j k : V) :
    DecidableRel (xStep G j k).Adj := fun u v =>
  inferInstanceAs (Decidable ((localComp (isolate (localComp (localComp G k) j) j) k).Adj u v))

/-- **The `σ_z` step of (S26)**: `G − {j}`. -/
def zStep (G : SimpleGraph V) (j : V) : SimpleGraph V :=
  isolate G j

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (j : V) :
    DecidableRel (zStep G j).Adj := fun u v =>
  inferInstanceAs (Decidable ((isolate G j).Adj u v))

end Steps

/-! ## The seven steps of SM pp. 5–6 (Fig. S2) -/

/-- **Step 1** (Fig. S2 (1d)): `σ_x` at `j₁ = (2,1)`, special neighbour `k₁ = (3,1)`. -/
def G₁ : SimpleGraph sites₂ :=
  xStep (clusterGraph sites₂) (q2 2 1) (q2 3 1)

/-- **Step 2** (Fig. S2 (2d)): `σ_x` at `j₂ = (2,3)`, special neighbour `k₂ = (3,3)`. -/
def G₂ : SimpleGraph sites₂ :=
  xStep G₁ (q2 2 3) (q2 3 3)

/-- **Step 3** (Fig. S2 (3)): effectively `σ_z` at `j₃ = (3,1)`. -/
def G₃ : SimpleGraph sites₂ :=
  zStep G₂ (q2 3 1)

/-- **Step 4** (Fig. S2 (4)): effectively `σ_z` at `j₄ = (3,3)`. -/
def G₄ : SimpleGraph sites₂ :=
  zStep G₃ (q2 3 3)

/-- **Step 5** (Fig. S2 (5d)): `σ_x` at `j₅ = (4,1)`, special neighbour `k₅ = (5,1)`. -/
def G₅ : SimpleGraph sites₂ :=
  xStep G₄ (q2 4 1) (q2 5 1)

/-- **Step 6** (Fig. S2 (6d)): `σ_x` at `j₆ = (4,3)`, special neighbour `k₆ = (5,3)`. -/
def G₆ : SimpleGraph sites₂ :=
  xStep G₅ (q2 4 3) (q2 5 3)

/-- **Step 7** (Fig. S2 (7d)): `σ_x` at `j₇ = (3,2)`, special neighbour `k₇ = (2,2)`. -/
def G₇ : SimpleGraph sites₂ :=
  xStep G₆ (q2 3 2) (q2 2 2)

instance : DecidableRel G₁.Adj := fun u v =>
  inferInstanceAs (Decidable ((xStep (clusterGraph sites₂) (q2 2 1) (q2 3 1)).Adj u v))
instance : DecidableRel G₂.Adj := fun u v =>
  inferInstanceAs (Decidable ((xStep G₁ (q2 2 3) (q2 3 3)).Adj u v))
instance : DecidableRel G₃.Adj := fun u v =>
  inferInstanceAs (Decidable ((zStep G₂ (q2 3 1)).Adj u v))
instance : DecidableRel G₄.Adj := fun u v =>
  inferInstanceAs (Decidable ((zStep G₃ (q2 3 3)).Adj u v))
instance : DecidableRel G₅.Adj := fun u v =>
  inferInstanceAs (Decidable ((xStep G₄ (q2 4 1) (q2 5 1)).Adj u v))
instance : DecidableRel G₆.Adj := fun u v =>
  inferInstanceAs (Decidable ((xStep G₅ (q2 4 3) (q2 5 3)).Adj u v))
instance : DecidableRel G₇.Adj := fun u v =>
  inferInstanceAs (Decidable ((xStep G₆ (q2 3 2) (q2 2 2)).Adj u v))

/-! ## The compactified cluster (Fig. 1(c) right, Fig. S2 (7d)) -/

/-- **The five sites of the compactified cluster**: `(1,1), (1,3), (2,2), (5,1), (5,3)`. -/
def ccs₂ : Finset (Site 2) :=
  {sq 1 1, sq 1 3, sq 2 2, sq 5 1, sq 5 3}

/-- The qubit at the printed site `(c, r)` of the compactified cluster. -/
def qc (c r : ℤ) (h : sq c r ∈ ccs₂ := by decide) : ccs₂ :=
  ⟨sq c r, h⟩

/-- The compactified sites are sites of Fig. S1(a). -/
theorem ccs₂_subset : ccs₂ ⊆ sites₂ := by
  decide

/-- A qubit of the compactified cluster as a qubit of Fig. S1(a). -/
def toSLCS (v : ccs₂) : sites₂ :=
  ⟨v.1, ccs₂_subset v.2⟩

/-- **The four edges of Fig. S2 (7d)**: `(1,1)–(2,2)`, `(1,3)–(2,2)`, `(1,1)–(5,3)`, `(1,3)–(5,1)`, in one
orientation. -/
def ccsEdge (u v : Site 2) : Prop :=
  (u = sq 1 1 ∧ v = sq 2 2) ∨ (u = sq 1 3 ∧ v = sq 2 2) ∨ (u = sq 1 1 ∧ v = sq 5 3) ∨
    (u = sq 1 3 ∧ v = sq 5 1)

instance : DecidableRel ccsEdge := fun u v =>
  inferInstanceAs (Decidable ((u = sq 1 1 ∧ v = sq 2 2) ∨ (u = sq 1 3 ∧ v = sq 2 2) ∨
    (u = sq 1 1 ∧ v = sq 5 3) ∨ (u = sq 1 3 ∧ v = sq 5 1)))

/-- Adjacency of the compactified graph: one of the four edges, in either orientation. -/
def ccsAdj (u v : Site 2) : Prop :=
  ccsEdge u v ∨ ccsEdge v u

instance : DecidableRel ccsAdj := fun u v =>
  inferInstanceAs (Decidable (ccsEdge u v ∨ ccsEdge v u))

/-- No site is adjacent to itself (the four edges join distinct sites). -/
theorem ccsAdj_irrefl (u : Site 2) : ¬ ccsAdj u u := by
  rintro (h | h) <;>
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> revert h <;> decide

/-- **The compactified graph `G_CCS`** (Fig. 1(c) right; Fig. S2 (7d)) on the five sites. -/
def ccsGraph₂ : SimpleGraph ccs₂ where
  Adj u v := ccsAdj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => ccsAdj_irrefl u.1 h⟩

instance : DecidableRel ccsGraph₂.Adj := fun u v =>
  inferInstanceAs (Decidable (ccsAdj u.1 v.1))

/-- **`G_CCS` on the 12 sites**: the four edges, the seven measured sites isolated. -/
def ccsLift : SimpleGraph sites₂ where
  Adj u v := ccsAdj u.1 v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => ccsAdj_irrefl u.1 h⟩

instance : DecidableRel ccsLift.Adj := fun u v =>
  inferInstanceAs (Decidable (ccsAdj u.1 v.1))

/-- **The gate cluster of the compactified pattern**: the inputs `(1,1), (1,3)` and outputs `(5,1),
(5,3)` of `g₂`, in the same logical order. -/
def gc₂ : GateCluster ccs₂ 2 where
  inp := ⟨![qc 1 1, qc 1 3], by decide⟩
  out := ⟨![qc 5 1, qc 5 3], by decide⟩
  disj := by decide

/-- The central qubit `(2,2)` of the compactified cluster (the star of Fig. 1(c) right). -/
def centerC : ccs₂ :=
  qc 2 2

/-- The outcome bits of a string on Fig. S1(a), read on the compactified cluster. -/
def restrictC (s : sites₂ → Fin 2) (v : ccs₂) : Fin 2 :=
  s (toSLCS v)

/-- **The measurement directions on the compactified cluster** with the central angle `φ̄_{1,2}`:
`𝓑(φ̄)` (item CLUSTERGATES' `xyDir`) on `(2,2)`, `x̂` elsewhere (only the centre is a body qubit; the
inputs are measured along `x̂` by `luOut`). -/
def dirC (φ : ℝ) (a : ccs₂) : EuclideanSpace ℝ (Fin 3) :=
  if a = centerC then QCertBench.CLUSTERGATES.xyDir φ else xDir

/-! ## The local unitaries (S27), propagated (S28)–(S29) -/

/-- `σ_z^k` for a bit `k`. -/
def zPow (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat ^ (k : ℕ)

/-- **`√(±iσ_y) = e^{±iπσ_y/4}`** (SM p. 4; item LOCALCOMP's `expPauli`), `+` for the bit `0`: the
quarter turn of `U^{(j)}_{x,±}` in (S27) (item PAULIYZ's `uX`). -/
def qY (t : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  expPauli (if t = 0 then Real.pi / 4 else -(Real.pi / 4)) 2

/-- **Effective outcome of step 3**: `σ_z` at `j₃` with outcome `−m₁m₃` (issue MBS-12: the SM prints
`m₃`), as a bit: `1 + s j₁ + s j₃`. -/
def eff₃ (s : sites₂ → Fin 2) : Fin 2 :=
  1 + s (q2 2 1) + s (q2 3 1)

/-- **Effective outcome of step 4**: `σ_z` at `j₄` with outcome `−m₂m₄` (MBS-12; printed `m₄`). -/
def eff₄ (s : sites₂ → Fin 2) : Fin 2 :=
  1 + s (q2 2 3) + s (q2 3 3)

/-- **Effective outcome of step 5**: `σ_x` at `j₅` with outcome `m₁m₅` (the `Z_{j₅}` of `U^{(j₁)}_{x,−}`
flips it). -/
def eff₅ (s : sites₂ → Fin 2) : Fin 2 :=
  s (q2 2 1) + s (q2 4 1)

/-- **Effective outcome of step 6**: `σ_x` at `j₆` with outcome `m₂m₆` (`Z_{j₆}` of `U^{(j₂)}_{x,−}`). -/
def eff₆ (s : sites₂ → Fin 2) : Fin 2 :=
  s (q2 2 3) + s (q2 4 3)

/-- **Effective outcome of step 7**: `σ_x` at `j₇` with outcome `m₁m₂m₇` (`Z_{j₇}` of `U^{(j₁)}_{x,−}` and of
`U^{(j₂)}_{x,−}`). -/
def eff₇ (s : sites₂ → Fin 2) : Fin 2 :=
  s (q2 2 1) + s (q2 2 3) + s (q2 3 2)

/-- **The local unitary on each compactified qubit**, the product of the factors of
`U^{(j₁)}_{x,m₁} U^{(j₂)}_{x,m₂} U^{(j₃)}_{z,−m₁m₃} U^{(j₄)}_{z,−m₂m₄} U^{(j₅)}_{x,m₁m₅} U^{(j₆)}_{x,m₂m₆}
U^{(j₇)}_{x,m₁m₂m₇}` ((S27), each on the graph of its step) that act on it. A bit `1 + e` is `1`
exactly when `e = +`.
* `(1,1)`: `Z` from `U^{(j₁)}_{x,+}`, `U^{(j₃)}_{z,−}`, `U^{(j₅)}_{x,+}`, `U^{(j₇)}_{x,+}`;
* `(1,3)`: `Z` from `U^{(j₂)}_{x,+}`, `U^{(j₄)}_{z,−}`, `U^{(j₆)}_{x,+}`, `U^{(j₇)}_{x,+}`;
* `(2,2)`: `Z` from `U^{(j₁)}_{x,+}`, `U^{(j₂)}_{x,+}`, `U^{(j₃)}_{z,−}`, `U^{(j₄)}_{z,−}`, `U^{(j₅)}_{x,+}`,
  `U^{(j₆)}_{x,+}`, then `√(±iY)` of step 7 (special neighbour `k₇`);
* `(5,1)`: `√(±iY)` of step 5 (special neighbour `k₅`), then `Z` from `U^{(j₇)}_{x,−}`;
* `(5,3)`: `√(±iY)` of step 6 (special neighbour `k₆`), then `Z` from `U^{(j₇)}_{x,−}`. -/
def ccsFactor (s : sites₂ → Fin 2) (v : ccs₂) : Matrix (Fin 2) (Fin 2) ℂ :=
  if v = qc 1 1 then zPow ((1 + s (q2 2 1)) + eff₃ s + (1 + eff₅ s) + (1 + eff₇ s))
  else if v = qc 1 3 then zPow ((1 + s (q2 2 3)) + eff₄ s + (1 + eff₆ s) + (1 + eff₇ s))
  else if v = qc 2 2 then
    zPow ((1 + s (q2 2 1)) + (1 + s (q2 2 3)) + eff₃ s + eff₄ s + (1 + eff₅ s) + (1 + eff₆ s)) *
      qY (eff₇ s)
  else if v = qc 5 1 then qY (eff₅ s) * zPow (eff₇ s)
  else qY (eff₆ s) * zPow (eff₇ s)

/-- **The local unitary of the compactified cluster**: `⊗_v ccsFactor s v` (item VREG's `siteProd`). -/
def ccsLU (s : sites₂ → Fin 2) : VOp ccs₂ :=
  siteProd (ccsFactor s)

/-! ## States and patterns -/

/-- **`|m⟩_{round 1} ⊗ χ`**: the seven measured qubits of Fig. S1(a) in the eigenvectors `|x, m_t⟩`
(item PAULIYZ's `xKet`) of their outcomes, the five remaining qubits in the state `χ`. -/
def compactState (s : sites₂ → Fin 2) (χ : VState ccs₂) : VState sites₂ :=
  WithLp.toLp 2 fun x =>
    (∏ j ∈ round1₂, QCertBench.PAULIYZ.xKet (s j) ![x j]) * χ (fun v => x (toSLCS v))

section Pattern

variable {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}

/-- **Scheme 1 on a graph state with local unitaries** (item GADGETTHM's `gadgetOut` with
`∏ CZ` of a graph `G` and the local unitary `L` of (S25)): the input `ψ` read in, the `CZ`s of `G`,
then `L`, then the inputs measured along `x̂` and the body along `r⃗`, with the outcomes `s`
(unnormalized). -/
def luOut (G : SimpleGraph V) [DecidableRel G.Adj] (g : GateCluster V n) (L : VOp V)
    (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2) (ψ : State n) : VState V :=
  vact (measProj g.CI (fun _ => xDir) s * measProj g.CM r s * L * czProd G) (readIn g ψ)

/-- **The pattern realizes `U` on a branch** (item CLUSTER2DUNIV's `Realizes` for `luOut`): for every
input, the output is `μ(x|_{V∖C_O}) · (U ψ)(x ∘ out)` with `μ ≠ 0` the same for every input. -/
def LURealizes (G : SimpleGraph V) [DecidableRel G.Adj] (g : GateCluster V n) (L : VOp V)
    (r : V → EuclideanSpace ℝ (Fin 3)) (s : V → Fin 2) (U : Op n) : Prop :=
  ∃ μ : ({a // a ∉ g.CO} → Fin 2) → ℂ, μ ≠ 0 ∧
    ∀ (ψ : State n) (x : VQubits V),
      luOut G g L r s ψ x = μ (fun a => x a.1) * act U ψ (fun i => x (g.out i))

end Pattern

end

end QCertBench.COMPACTIFY
