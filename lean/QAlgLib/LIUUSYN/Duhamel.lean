import QAlgLib.LIUUSYN.StatementPart1
import QAlgLib.DUHAMEL.Main
import QAlgLib.LIUQDRIFT.ExpBounds

/-!
# LIUUSYN, part 1: Duhamel's bound

`expLipschitz : ExpLipschitz` (App. E2, in (E9) and after (E11): "Duhamel's formula").

For Hermitian `X` and `Y`, `U(t) = e^{itX}` solves `i∂ₜU = (−X)U` and `V(t) = e^{itY}` solves
`i∂ₜV = (−X)V + (X − Y)V`, both with value `I` at `t = 0`. Duhamel's principle (item DUHAMEL,
LL Proposition 1.13, Eq. (1.71)) gives `‖V(1) − U(1)‖ ≤ ∫₀¹ ‖(X − Y)V(s)‖ ds ≤ ‖X − Y‖`, since
`‖V(s)‖ ≤ 1`.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ}

/-- `e^{iX} = e^{−i·1·(−X)}`, item DUHAMEL's free evolution of `−X` at time `1`. -/
lemma expI_one_eq_evol (X : Op n) : QDRIFT.expI X 1 = DUHAMEL.evol (-X) 1 := by
  rw [QDRIFT.expI_eq_evol]
  unfold DUHAMEL.evol
  congr 1
  rw [neg_smul, one_smul, one_smul, smul_neg]

/-- **Duhamel's bound** `‖e^{iX} − e^{iY}‖ ≤ ‖X − Y‖` for Hermitian `X` and `Y`. -/
theorem expLipschitz : ExpLipschitz := by
  intro n X Y hX hY
  let U : ℝ → Op n := DUHAMEL.evol (-X)
  let V : ℝ → Op n := DUHAMEL.evol (-Y)
  let B : ℝ → Op n := fun s => (X - Y) * V s
  have hUs : DUHAMEL.SolvesOn 1 (-X) 0 U := by
    intro t _
    have h := (DUHAMEL.hasDerivAt_evol (-X) t).hasDerivWithinAt (s := Set.Icc 0 1)
    convert h using 1
    simp only [Pi.zero_apply, add_zero, neg_mul, smul_mul_assoc, U]
  have hVs : DUHAMEL.SolvesOn 1 (-X) B V := by
    intro t _
    have h := (DUHAMEL.hasDerivAt_evol (-Y) t).hasDerivWithinAt (s := Set.Icc 0 1)
    convert h using 1
    have hsum : -X * V t + B t = -Y * V t := by
      simp only [B]
      noncomm_ring
    rw [hsum]
    simp only [V, neg_mul, smul_mul_assoc, smul_neg, neg_neg]
  have hcont : Continuous B := continuous_const.mul (DUHAMEL.continuous_evol _)
  have hint : IntervalIntegrable B volume 0 1 := hcont.intervalIntegrable 0 1
  obtain ⟨-, hle⟩ := DUHAMEL.statement (Qubits n) (-X) U V B 1 hX.neg hUs hVs
    (DUHAMEL.evol_zero _) (DUHAMEL.evol_zero _) hint 1 ⟨zero_le_one, le_rfl⟩
  have hbound : ∫ s in (0 : ℝ)..1, ‖B s‖ ≤ ‖X - Y‖ := by
    calc ∫ s in (0 : ℝ)..1, ‖B s‖ ≤ ∫ _s in (0 : ℝ)..1, ‖X - Y‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont.norm.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
            fun s _ => ?_
          calc ‖B s‖ ≤ ‖X - Y‖ * ‖V s‖ := norm_mul_le _ _
            _ ≤ ‖X - Y‖ * 1 :=
              mul_le_mul_of_nonneg_left (DUHAMEL.norm_evol_le_one hY.neg s) (norm_nonneg _)
            _ = ‖X - Y‖ := mul_one _
      _ = ‖X - Y‖ := by simp
  rw [expI_one_eq_evol, expI_one_eq_evol, norm_sub_rev]
  exact hle.trans hbound

end

end QAlgLib.LIUUSYN
