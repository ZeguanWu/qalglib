import QCertBench.COMPACTIFY.Model

/-!
# COMPACTIFY: statement

Item `COMPACTIFY` (`items/COMPACTIFY/ITEM.md`), library block `compactify`. The definitions are in
`QCertBench.COMPACTIFY.Model`, whose header records the model. This file states; it proves nothing.
`QCertBench.COMPACTIFY.Main` proves `statement : Statement`.

Source: LQRSS22 = arXiv:2110.14642v2, Supplemental Material §II (SM pp. 4–6, PDF pp. 11–13) and main
text p. 2 (Fig. 1(c), "the number of qubits (measurements) reduces from 12(10) to 5(3)").

## What is stated (reading choices in `ITEM.md`)

* `Propagation`: the Pauli propagation rules of SM p. 4, `P_{x,±}Z = ZP_{x,∓}`, `P_{y,±}Z = ZP_{y,∓}`
  and (S28)–(S29), with the first identity of (S28) and the last of (S29) corrected (issue MBS-12):
  `P_{x,±}√(iY) = √(iY)P_{z,∓}` and `P_{z,±}√(−iY) = √(−iY)P_{x,∓}` (printed with `±` on the right).
* `Procedure`: the seven steps of SM pp. 5–6 by (S26), with the printed special neighbours (each a
  neighbour of its measured vertex in the current graph), steps 3–4 as `σ_z` steps, end at the
  compactified graph of Fig. S2 (7d).
* `Compactify`: (S25) applied seven times, the later projectors propagated through the local
  unitaries of the earlier steps: for every first-round outcome string,
  `P_{round 1}|G_SLCS⟩ = c |m⟩_{round 1} ⊗ L|G_CCS⟩`, `|c| = (1/√2)^7`, with the local unitary `L` of
  the seven steps (`ccsLU`, unitary on each qubit). (S25) prints an equality without the factor;
  the factor `1/√2` per step is that of items PAULIYZ and LOCALCOMP (MBS-12).
* `Equivalence`: on every branch, the output of the 12-qubit pattern (item ZZPATTERN, 10
  measurements) is `c |m⟩_{round 1} ⊗` the output of the 5-qubit pattern on `L|G_CCS⟩` that measures
  the inputs along `x̂` and the centre in `𝓑(φ̄)` (3 measurements), for every central angle and input.
* `RzzCCS`: with the adaptive angle (S15), the 5-qubit pattern realizes
  `U'_Σ R_zz^{(1,2)}(θ) U_swap^{(1,2)}`, the same operator as the 12-qubit pattern (ZZPATTERN's
  `RzzGate`): "an equivalent execution of `R_zz^{(1,2)}(θ)`" (main text p. 2).
* `Counts`: 5 qubits and 3 measurements against 12 and 10 ("12(10) to 5(3)"); the compactified sites
  are the sites outside the first round.

Not stated (`ITEM.md`): the general theorem (S25)–(S27) itself (items PAULIYZ and LOCALCOMP); the
claim that other choices of special neighbours give LC-equivalent results (SM p. 6, asserted without
proof; rule 5); the `O(N²)` saving of a CCS and `N_m/N_g = 1` (issue MBS-5, rule 5).
-/

namespace QCertBench.COMPACTIFY

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GRAPHSTATE QCertBench.LOCALCOMP QCertBench.GADGETTHM QCertBench.ZZPATTERN
  QCertBench.PAULIYZ

noncomputable section

/-- **Pauli propagation** (SM p. 4): for the Clifford `Z`, `P_{x,±}Z = ZP_{x,∓}` and `P_{y,±}Z = ZP_{y,∓}`;
for the quarter turns `√(±iσ) = e^{±iπσ/4}` (item LOCALCOMP's `expPauli`), Eqs. (S28)–(S29) with
item PAULIYZ's `P_{j,±} = (1 ± σ_j)/2` (`pauliProj j s`, the bit `s = 0` for `+`):
(S28) `P_{x,±}√(iY) = √(iY)P_{z,∓}` (corrected, MBS-12), `P_{x,±}√(−iY) = √(−iY)P_{z,±}`,
`P_{x,±}√(iZ) = √(iZ)P_{y,±}`, `P_{x,±}√(−iZ) = √(−iZ)P_{y,∓}`;
(S29) `P_{y,±}√(iZ) = √(iZ)P_{x,∓}`, `P_{y,±}√(−iZ) = √(−iZ)P_{x,±}`, `P_{z,±}√(iY) = √(iY)P_{x,±}`,
`P_{z,±}√(−iY) = √(−iY)P_{x,∓}` (corrected, MBS-12). -/
def Propagation : Prop :=
  ∀ s : Fin 2,
    pauliProj 1 s * pauliZMat = pauliZMat * pauliProj 1 (s + 1) ∧
    pauliProj 2 s * pauliZMat = pauliZMat * pauliProj 2 (s + 1) ∧
    pauliProj 1 s * expPauli (Real.pi / 4) 2 = expPauli (Real.pi / 4) 2 * pauliProj 3 (s + 1) ∧
    pauliProj 1 s * expPauli (-(Real.pi / 4)) 2 = expPauli (-(Real.pi / 4)) 2 * pauliProj 3 s ∧
    pauliProj 1 s * expPauli (Real.pi / 4) 3 = expPauli (Real.pi / 4) 3 * pauliProj 2 s ∧
    pauliProj 1 s * expPauli (-(Real.pi / 4)) 3 = expPauli (-(Real.pi / 4)) 3 * pauliProj 2 (s + 1) ∧
    pauliProj 2 s * expPauli (Real.pi / 4) 3 = expPauli (Real.pi / 4) 3 * pauliProj 1 (s + 1) ∧
    pauliProj 2 s * expPauli (-(Real.pi / 4)) 3 = expPauli (-(Real.pi / 4)) 3 * pauliProj 1 s ∧
    pauliProj 3 s * expPauli (Real.pi / 4) 2 = expPauli (Real.pi / 4) 2 * pauliProj 1 s ∧
    pauliProj 3 s * expPauli (-(Real.pi / 4)) 2 = expPauli (-(Real.pi / 4)) 2 * pauliProj 1 (s + 1)

/-- **The procedure of Fig. S2** (SM pp. 5–6, (S26)): each special neighbour `k_t` is a neighbour of
`j_t` in the graph of the previous step (`k₁ = (3,1)` of `j₁ = (2,1)`, `k₂ = (3,3)` of `j₂ = (2,3)`,
`k₅ = (5,1)` of `j₅ = (4,1)`, `k₆ = (5,3)` of `j₆ = (4,3)`, `k₇ = (2,2)` of `j₇ = (3,2)`), and the seven steps
turn the 12-qubit square-lattice cluster into the compactified graph of Fig. 1(c) right / Fig. S2 (7d),
with edges `(1,1)–(2,2)`, `(1,3)–(2,2)`, `(1,1)–(5,3)`, `(1,3)–(5,1)` and the seven measured sites
isolated. -/
def Procedure : Prop :=
  (clusterGraph sites₂).Adj (q2 2 1) (q2 3 1) ∧ G₁.Adj (q2 2 3) (q2 3 3) ∧
    G₄.Adj (q2 4 1) (q2 5 1) ∧ G₅.Adj (q2 4 3) (q2 5 3) ∧ G₆.Adj (q2 3 2) (q2 2 2) ∧
    G₇ = ccsLift

/-- **The compactification** (SM §II, (S25) applied seven times with propagation): for every outcome
string `s` (the first-round bits `m_t = s j_t`), the first-round projected SLCS of Fig. S1(a) is
`c |m⟩_{round 1} ⊗ L|G_CCS⟩` with `|c| = (1/√2)^7`, `|G_CCS⟩` the graph state of the compactified graph
(item GRAPHSTATE) and `L = ccsLU s` the local unitary of the seven steps, unitary on each qubit. -/
def Compactify : Prop :=
  ∀ s : sites₂ → Fin 2,
    (∀ v, ccsFactor s v * (ccsFactor s v)ᴴ = 1) ∧
    ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ^ 7 ∧
      vact (measProj round1₂ (fun _ => xDir) s) (clusterState sites₂) =
        c • compactState s (vact (ccsLU s) (graphState ccsGraph₂))

/-- **The two patterns agree** (SM §II, "the equivalence of the results of measurements depicted on
left and right sides"): for every outcome string `s` there is `c` with `|c| = (1/√2)^7` such that, for
every central angle `φ̄` and every input `ψ`, the output of the 12-qubit pattern (item ZZPATTERN: Scheme 1
on Fig. S1(a), 10 measurements) is `c |m⟩_{round 1} ⊗` the output of the 5-qubit pattern on
`L|G_CCS⟩` with the inputs along `x̂` and the centre in `𝓑(φ̄)`, with the same outcomes. -/
def Equivalence : Prop :=
  ∀ s : sites₂ → Fin 2, ∃ c : ℂ, ‖c‖ = (Real.sqrt 2)⁻¹ ^ 7 ∧
    ∀ (φ : ℝ) (ψ : State 2),
      gadgetOut sites₂ g₂ (dir₂ φ) s ψ =
        c • compactState s (luOut ccsGraph₂ gc₂ (ccsLU s) (dirC φ) (restrictC s) ψ)

/-- **`R_zz` on the compactified cluster** (main text p. 2: "the right side of Fig. 1(c) shows an
equivalent execution of `R_zz^{(1,2)}(θ)`"): for every `θ` and every outcome string, the 5-qubit pattern
on `L|G_CCS⟩` with the adaptive angle (S15) `φ̄_{1,2} = −(−1)^{s(2,1)+s(2,3)+s(3,2)} θ` (item ZZPATTERN's
`angle₂`, read from the first-round bits) realizes `U'_Σ R_zz^{(1,2)}(θ) U_swap^{(1,2)}`, the operator of
item ZZPATTERN's `RzzGate`, with `U'_Σ` of (S14) after the swap (`byprodOut₂`). -/
def RzzCCS : Prop :=
  ∀ (θ : ℝ) (s : sites₂ → Fin 2),
    LURealizes ccsGraph₂ gc₂ (ccsLU s) (dirC (angle₂ θ s)) (restrictC s)
      (byprodOut₂ s * rzz θ * swapMat)

/-- **The counts** (main text p. 2: "the number of qubits (measurements) reduces from 12(10) to 5(3)"):
the compactified pattern has 5 qubits and measures 3 (the inputs and the centre, its only body
qubit); the 12-qubit pattern measures 10; the compactified sites are the sites of Fig. S1(a)
outside the first round. -/
def Counts : Prop :=
  ccs₂.card = 5 ∧ gc₂.CM = {centerC} ∧ (gc₂.CI ∪ gc₂.CM).card = 3 ∧
    sites₂.card = 12 ∧ (g₂.CI ∪ g₂.CM).card = 10 ∧
    (Finset.univ.filter fun a : sites₂ => a ∉ round1₂).map (Function.Embedding.subtype _) = ccs₂

/-- The statement of item `COMPACTIFY` (block `compactify`). -/
def Statement : Prop :=
  Propagation ∧ Procedure ∧ Compactify ∧ Equivalence ∧ RzzCCS ∧ Counts

end

end QCertBench.COMPACTIFY
