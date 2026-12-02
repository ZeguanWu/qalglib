import QCertBench.HUBBARDEND.PanelW
import QCertBench.HUBBARDEND.Trotter

/-!
# HUBBARDEND: the statement, proved

`statement : Statement` for item `HUBBARDEND` (`items/HUBBARDEND/ITEM.md`, block `hubbardmbqc`, part C2):
panel W realizes `U_Σ W_g^{(N−1)} f†` (`panelW_realizes`), and since that gate is unitary, every nonzero
input gives a nonzero output (item KITAEVCHAIN's `nonzeroOutput`, issue MBS-9); and (S57) holds for every
`N ≥ 2` (`trotterStep`).
-/

namespace QCertBench.HUBBARDEND

open Matrix QCertBench.CIRCUIT QCertBench.CLUSTER QCertBench.JORDANWIGNER QCertBench.EXACTUNIV
  QCertBench.KITAEVCHAIN QCertBench.KITAEVGEN QCertBench.HUBBARDMBQC

noncomputable section

/-- **(S59) is unitary.** -/
lemma wGateH_mem (n i : ℕ) (φ g : ℝ) : HUBBARDMBQC.wGate n i φ g ∈ unitaryGroup (Qubits n) ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (rzzW_mem n i _)
    (onW_mem n i (rzMat_unit _))) (eulW_mem n _ _ _ _)) (Submonoid.mul_mem _ (Submonoid.mul_mem _
      (rzzW_mem n _ _) (onW_mem n _ (rzMat_unit _))) (eulW_mem n _ _ _ _))) (hopPart_mem n i φ)

/-- **The claim `PanelW`** (Fig. S5(b)): panel W realizes `U_Σ W_g^{(N−1)} f†`, and nonzero inputs give
nonzero outputs. -/
theorem panelW : PanelW := by
  intro φ g f s
  have hR := panelW_realizes φ g f s
  refine ⟨hR, fun ψ hψ => nonzeroOutput (Site 2) 4 (panelPat true) _ s _ ?_ hR ψ hψ⟩
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (uSigmaN_mem 4 _) (wGateH_mem 4 0 φ g))
    (Unitary.star_mem (uSigmaN_mem 4 f))

/-- **The statement of item `HUBBARDEND`.** -/
theorem statement : Statement :=
  ⟨panelW, trotterStep⟩

end

end QCertBench.HUBBARDEND
