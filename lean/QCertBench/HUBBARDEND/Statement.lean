import QCertBench.HUBBARDMBQC.Model

/-!
# HUBBARDEND: the statement

Item `HUBBARDEND` (`items/HUBBARDEND/ITEM.md`), library block `hubbardmbqc` (family MBSIM), second of three
parts (scope option C, decided by the coordinating session on 2026-11-16,
`items/HUBBARDMBQC/SCOPE_2026-11-16.md`): the measurement pattern of Fig. S5(b) for `W_g^{(N−1)}`, and
Eq. (S57) as an operator identity for every `N ≥ 2`. Panel Fig. S5(a) is item 234 (HUBBARDMBQC), which
froze the shared definitions used here (`QCertBench.HUBBARDMBQC.Model`); the chain for every `N` and `M`,
with (S91)–(S97), the step-to-step propagation, the rounds and the counts, is item 239 (HUBBARDGEN). This
file defines one product (`vProd`) and states; it proves nothing.

Source: S. Lee, J. Qin, R. Raussendorf, E. Sela, V. W. Scarola, arXiv:2110.14642v2 (`LQRSS22`), SM §III.B
(SM pp. 9–13, PDF pp. 16–20): Eq. (S57) with (S58), (S59) (SM pp. 9–10); "The same strategy is applied to
`W_g^{(N−1)}` [Figure S5(b)]. Due to structural similarity, most of the results for `V_g^{(j)}` can be held
only with the index `j` replaced by `N − 1`. The exceptions occur for Eqs. (S79)–(S82)" (S83)–(S86); "three
measurement angles … are introduced" (S87) with (S88)–(S90) (SM pp. 12–13). Checked on rendered pages on
2026-11-16: (S57)–(S59), Fig. S5 (b) at 150 dpi and 400 dpi (PDF p. 17), (S72)–(S89) at 150 dpi (PDF p. 19),
(S90) at 150 dpi (PDF p. 20).

## Model (each point is a reading choice in `ITEM.md`)

* **Panel W** is item HUBBARDMBQC's `panelPat true` (Fig. S5(b): the 179 drawn sites with their lattice
  edges, joined at the three red arrows, MBS-15), measured by `hDir true`: the boxes with symbols in the
  `x`–`y` plane at (S60) and (S87), with the sums (S61)–(S73) read for `j = N − 1` and (S88)–(S90), (S89)
  with the prefix `S_{ψ̄^{−3}_{2N}}` (MBS-13); every other qubit along `x̂`. The gate is (S59) (`wGate 4 0`),
  the byproduct after the panel (S75)–(S78) on wires 0, 1 and (S83)–(S86) on wires 2, 3
  (`panelOut true`), the entering byproduct `f` added by Pauli propagation (HUBBARDMBQC's R6).
* **What "realizes" means** is item KITAEVCHAIN's `OPat.Realizes` (RBB03 Eqs. (45)–(46)), with the gate
  `U_Σ W_g^{(N−1)} f†`, as for panel V (HUBBARDMBQC's R9).
* **Eq. (S57)**: the Trotter step Eq. (6) (item HUBBARDMBQC's `hubbardStep`: the hopping factors in the
  time order `k = 1, …, 2N − 2`, then the on-site factors; its R10) equals `W_g^{(1)}` for `N = 2` and
  `W_g^{(N−1)} ∏_{j=1}^{N−2} V_g^{(j)}` for `N ≥ 3`, with `φ = φ_M = wt/M`, `g = g_U = U/(2w)`. Panel `j`
  acts on the paper's qubits `2j − 1, …, 2j + 2`, the wires `2j − 2, …, 2j + 1` of `2N`; `W_g^{(N−1)}` on the
  wires `2N − 4, …, 2N − 1`. The product over `j` is in time order, `V_g^{(1)}` first (`vProd`; MBS-8 (b),
  MBS-17: the hopping factors `k` and `k + 2` anticommute). The identity is exact: `hubbardStep` is Eq. (6),
  which already leaves out the global phase `e^{−iτNU/4}` of the on-site identity terms (HUBBARDMBQC's R10).
-/

namespace QCertBench.HUBBARDEND

open Matrix QCertBench.CIRCUIT QCertBench.CLUSTER QCertBench.KITAEVMBQC QCertBench.KITAEVGEN
  QCertBench.HUBBARDMBQC

noncomputable section

/-- **`∏_{j=1}^{N−2} V_g^{(j)}` of Eq. (S57)** on `2N` wires, in the time order `V_g^{(N−2)} ⋯ V_g^{(1)}`
(`V_g^{(1)}` acts first; MBS-8 (b), MBS-17), panel `j` (`= i + 1`) on the wires `2j − 2, …, 2j + 1`; the
empty product `1` for `N ≤ 2`. -/
def vProd (N : ℕ) (φ g : ℝ) : Op (2 * N) :=
  ((List.range (N - 2)).reverse.map fun i => HUBBARDMBQC.vGate (2 * N) (2 * i) φ g).prod

/-- **The measurement pattern of Fig. S5(b) for `W_g^{(N−1)}`** (SM §III.B, Eqs. (S59), (S60), (S83)–(S90)):
for every `φ` (`= φ_M`), `g` (`= g_U`), every byproduct `f` that enters the panel (`Z^{f.z w} X^{f.x w}` on its
wire `w`) and every outcome string `s` on its qubits, the panel (`panelPat true`: the drawn sites of
Fig. S5(b) with their lattice edges, joined at the three red arrows), measured along `x̂` except at its
boxes with symbols, which are measured in the `x`–`y` plane at the angles (S60), (S87) with the sums
(S61)–(S73), (S88)–(S90) ((S89) corrected, MBS-13) (`hDir true`), realizes `U_Σ W_g^{(N−1)} f†`: the gate (S59)
(`wGate`), after the entering byproduct and followed by the byproduct (S75)–(S78), (S83)–(S86)
(`panelOut true`), up to a factor independent of the input. Every nonzero input gives a nonzero output
(issue MBS-9). -/
def PanelW : Prop :=
  ∀ (φ g : ℝ) (f : ExpsN) (s : Site 2 → Fin 2),
    (panelPat true).Realizes (hDir true φ g f fun p => s (hMerge p)) s
        (uSigmaN 4 (panelOut true f fun p => s (hMerge p)) * HUBBARDMBQC.wGate 4 0 φ g * (uSigmaN 4 f)ᴴ) ∧
      ∀ ψ : State 4, ψ ≠ 0 →
        (panelPat true).output (hDir true φ g f fun p => s (hMerge p)) s ψ ≠ 0

/-- **Eq. (S57)** (SM p. 9), for every `N ≥ 2`: with `φ = φ_M = wt/M` and `g = g_U = U/(2w)`, the Trotter step
`U_g` of Eq. (6)/(S54) (item HUBBARDMBQC's `hubbardStep`) is `W_g^{(1)}` for `N = 2`, and
`W_g^{(N−1)} ∏_{j=1}^{N−2} V_g^{(j)}` for `N ≥ 3`, the product over `j` in the time order `V_g^{(1)}` first
(`vProd`), with `V_g^{(j)}` (S58) and `W_g^{(N−1)}` (S59) on their four wires. -/
def TrotterStep : Prop :=
  ∀ (w U t : ℝ) (M : ℕ),
    hubbardStep 2 w U t M = HUBBARDMBQC.wGate (2 * 2) 0 (phiM w t M) (gU w U) ∧
    ∀ N : ℕ, 3 ≤ N →
      hubbardStep N w U t M =
        HUBBARDMBQC.wGate (2 * N) (2 * N - 4) (phiM w t M) (gU w U) * vProd N (phiM w t M) (gU w U)

/-- The statement of item `HUBBARDEND` (block `hubbardmbqc`, second part). -/
def Statement : Prop :=
  PanelW ∧ TrotterStep

end

end QCertBench.HUBBARDEND
