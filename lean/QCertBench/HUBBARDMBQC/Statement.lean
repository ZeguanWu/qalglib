import QCertBench.HUBBARDMBQC.Model

/-!
# HUBBARDMBQC: the statement

Item `HUBBARDMBQC` (`items/HUBBARDMBQC/ITEM.md`), library block `hubbardmbqc` (family MBSIM), first of
three parts (scope option C, decided by the coordinating session on 2026-11-16,
`items/HUBBARDMBQC/SCOPE_2026-11-16.md`): the measurement pattern of Fig. S5(a) for `V_g^{(j)}`. Panel
Fig. S5(b) with (S83)–(S90) and (S57) are item 238 (HUBBARDEND); the chain for every `N` and `M`, with
(S91)–(S97), the step-to-step propagation, the rounds and the counts, is item 239 (HUBBARDGEN). The
definitions are in `QCertBench.HUBBARDMBQC.Model`.

Source: S. Lee, J. Qin, R. Raussendorf, E. Sela, V. W. Scarola, arXiv:2110.14642v2 (`LQRSS22`), SM §III.B
(SM pp. 9–12, PDF pp. 16–19): "First, we build two types of measurement patterns for `V_g^{(j)}`,
`W_g^{(N−1)}` [Eqs. (S58), (S59)] (Figure S5)"; "Regarding the measurement pattern for `V_g^{(j)}`
[Figure S5(a)], it turns out that the measurement angles have the form" (S60), with the sums (S61)–(S73)
and "the total byproduct operator" (S74)–(S82).
-/

namespace QCertBench.HUBBARDMBQC

open Matrix QCertBench.CIRCUIT QCertBench.CLUSTER QCertBench.KITAEVCHAIN QCertBench.KITAEVGEN

noncomputable section

/-- **The measurement pattern of Fig. S5(a) for `V_g^{(j)}`** (SM §III.B, Eqs. (S58), (S60)–(S82)): for every
`φ` (`= φ_M`), `g` (`= g_U`), every byproduct `f` that enters the panel (`Z^{f.z w} X^{f.x w}` on its wire `w`)
and every outcome string `s` on its qubits, the panel (`panelPat false`: the drawn sites of Fig. S5(a) with
their lattice edges, joined at the three red arrows), measured along `x̂` except at its boxes with symbols,
which are measured in the `x`–`y` plane at the angles (S60) with the sums (S61)–(S73) (`hDir`), realizes
`U_Σ V_g^{(j)} f†`: the gate (S58) (`vGate`), after the entering byproduct and followed by the byproduct
(S74)–(S82) (`panelOut`), up to a factor independent of the input. Every nonzero input gives a nonzero
output (issue MBS-9). -/
def PanelV : Prop :=
  ∀ (φ g : ℝ) (f : ExpsN) (s : Site 2 → Fin 2),
    (panelPat false).Realizes (hDir false φ g f fun p => s (hMerge p)) s
        (uSigmaN 4 (panelOut false f fun p => s (hMerge p)) * vGate 4 0 φ g * (uSigmaN 4 f)ᴴ) ∧
      ∀ ψ : State 4, ψ ≠ 0 →
        (panelPat false).output (hDir false φ g f fun p => s (hMerge p)) s ψ ≠ 0

/-- The statement of item `HUBBARDMBQC` (block `hubbardmbqc`, first part). -/
def Statement : Prop :=
  PanelV

end

end QCertBench.HUBBARDMBQC
