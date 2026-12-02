import QCertBench.SSOORACLE.StatementWalk
import QCertBench.SSOORACLE.Ux
import QCertBench.SSOORACLE.Start

/-!
# SSOORACLE part 1: the main theorem

`statementWalk : StatementWalk`. The programs are `Y = yProg` (`Y.lean`) and `C_x = cProg M_x`,
`C_y = cProg M_y` (`Cx.lean`); their operators are `yOp`, `cOp`. Eq. (37) is `isUx`, Eq. (38) is `isUy`, the
padding is `isPad` (`Ux.lean`); unitarity comes from the clean implementations (`isU_yOp`, `isU_cOp`). The
start program is `startProgram` (`Start.lean`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

lemma stMat_eq (n : ℕ) : stMat n = stOp n := by
  rw [stOp, tSwap, show SSOLCU.S n = EXACTUNIV.perm SSOLCU.swapLab from rfl, MCGATE.perm_mul_perm]
  rfl

/-- **The walk operators from the oracles.** -/
theorem walkOperators : WalkOperators := by
  intro n d p w CM code s Mx My hd hdn hMx hMy
  refine ⟨n + 1, WC p w, yProg n p d, cProg n p Mx, cProg n p My, ?_⟩
  intro A pos O hA hO hP hUb
  have hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ := by
    intro i
    cases i
    · exact hO.1
    · exact hP.1
    · exact hUb
  refine ⟨yOp d pos (O .pos : Op (n + n)), cOp hMx hO, cOp hMy hO, cleanImpl_yProg hd hP,
    cleanImpl_cProg hMx hO, cleanImpl_cProg hMy hO, mul_mem (isU_cOp hMx hU hO) (isU_yOp hd hU hP), ?_,
    isPad hdn hP s, isUx hd hdn hMx hO hP, ?_⟩
  · rw [stMat_eq]
    exact mul_mem (mul_mem (mul_mem isU_stOp (isU_cOp hMy hU hO)) (isU_yOp hd hU hP)) isU_stOp
  · rw [stMat_eq, mul_assoc, mul_assoc]
    exact isUy hd hdn hMy hA hO hP

/-- **The main theorem of part 1 of item `SSOORACLE`.** -/
theorem statementWalk : StatementWalk :=
  ⟨walkOperators, startProgram⟩

end

end QCertBench.SSOORACLE
