import QCertBench.HUBBARDEND.Statement

/-!
# HUBBARDEND: sanity checks of the statement

Neither claim has a hypothesis, so neither is vacuous. These checks show that the parts of the shared
definitions that only Fig. S5(b) uses are the printed ones: the W-only angles (S87), the W-only sums
(S83)–(S86), (S88)–(S90) with no entering byproduct, and the entering byproduct by Pauli propagation; and
that `vProd` is the product of (S57) for small `N`. HUBBARDMBQC's `Sanity.lean` checks the panel's sites,
symbols, arrows, inputs and outputs, and MBS-13's branch.
-/

namespace QCertBench.HUBBARDEND

open QCertBench.CLUSTER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC QCertBench.KITAEVGEN
  QCertBench.HUBBARDMBQC

/-! ## The angles that only Fig. S5(b) has (S87) -/

/-- On the branch with no outcome and no entering byproduct, the three W-only boxes are measured at the
printed angles (S87): `φ̄_{2N−1,2N} = −g_Uφ_M` at `(44,6)`, `φ̄^−_{2N−1} = −g_Uφ_M` at `(41,5)` and
`φ̄^+_{2N} = g_Uφ_M + γ` at `(40,7)`, where Fig. S5(a) has `ψ̄^3_{2j+2} = γ`. -/
example (φ g : ℝ) :
    hAngle true φ g 0 0 (sq 44 6) = -(g * φ) ∧ hAngle true φ g 0 0 (sq 41 5) = -(g * φ) ∧
      hAngle true φ g 0 0 (sq 40 7) = g * φ + γE ∧ hAngle false φ g 0 0 (sq 40 7) = γE := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (config := { decide := true }) only [hAngle, ↓reduceIte, sPhi23, sPhiMc, sXc, sPsi2c, sPsiM2c,
      sPhiPd, sPsiM3d, sChiMd, sPsi4d, sPsi3d, show (0 : ExpsN).z = 0 from rfl,
      show (0 : ExpsN).x = 0 from rfl, Pi.zero_apply, add_zero, psign, Fin.val_zero, pow_zero,
      one_mul]

/-- The three W-only boxes are boxes with symbols of Fig. S5(b) (measured in the `x`–`y` plane), and
`(41,5)`, `(44,6)` are not boxes of Fig. S5(a). -/
example : sq 44 6 ∈ wSymbols ∧ sq 41 5 ∈ wSymbols ∧ sq 40 7 ∈ wSymbols ∧ sq 40 7 ∈ vSymbols ∧
    sq 44 6 ∉ vSites ∧ sq 41 5 ∉ vSites := by
  decide +kernel

/-! ## The sums that only Fig. S5(b) has -/

section Sums

variable (f : ExpsN) (t : Site 2 → Fin 2)

/-- With no entering byproduct, (S90) and (S83) are the printed ones. -/
example : sPhi23 0 t = t (sq 2 5) + t (sq 4 5) + t (sq 6 5) + t (sq 7 4) + t (sq 8 3) + t (sq 9 2) +
    t (sq 10 1) + t (sq 12 1) + t (sq 14 1) + t (sq 16 1) + t (sq 17 2) + t (sq 18 3) + t (sq 19 4) +
    t (sq 20 5) + t (sq 22 5) + t (sq 22 7) + t (sq 24 5) + t (sq 24 7) + t (sq 25 4) + t (sq 26 3) +
    t (sq 26 7) + t (sq 27 6) + t (sq 28 5) + t (sq 28 3) + t (sq 30 3) + t (sq 32 3) + t (sq 34 3) +
    t (sq 34 5) + t (sq 35 6) + t (sq 36 3) + t (sq 36 7) + t (sq 37 4) + t (sq 38 5) + t (sq 38 7) +
    t (sq 40 5) + t (sq 40 7) + t (sq 42 5) + t (sq 42 7) + t (sq 44 5) + t (sq 44 7) + t (sq 45 6) ∧
    sZcW 0 t = sZc 0 t + t (sq 39 5) + t (sq 41 5) + t (sq 43 5) + t (sq 44 6) + t (sq 45 7) := by
  have hx : (0 : ExpsN).x = 0 := rfl
  constructor
  · simp [sPhi23, hx]
  · rfl

/-- **The entering byproduct, by Pauli propagation**, on the W-only sums: the `R_z`-type angle `φ̄^−_{2N−1}`
gains the `X` exponent of wire 2, the `R_x`-type angle `φ̄^+_{2N}` the `Z` exponent of wire 3, the `R_zz` angle
`φ̄_{2N−1,2N}` the `X` exponents of wires 2, 3, and the byproduct (S83)–(S86) after the panel gains the
entering one. -/
example : sPhiMc f t = sPhiMc 0 t + f.x 2 ∧ sPhiPd f t = sPhiPd 0 t + f.z 3 ∧
    sPhi23 f t = sPhi23 0 t + (f.x 2 + f.x 3) ∧
    sZcW f t = sZcW 0 t + f.z 2 ∧ sXcW f t = sXcW 0 t + f.x 2 ∧
    sZdW f t = sZdW 0 t + f.z 3 ∧ sXdW f t = sXdW 0 t + f.x 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sPhiMc, sXc, sPsi2c, sPsiM2c, sPhiPd, sPsiM3d, sChiMd, sPsi4d, sPhi23, sZcW, sZc, sPsiM4c,
      sChiPc, sPsi3c, sPsiM3c, sPsiM1c, sXcW, sZdW, sZd, sPsi1d, sPsi3d, sXdW, sXd, sPsi2d, sPsiM2d] <;>
    simp only [show (0 : ExpsN).z = 0 from rfl, show (0 : ExpsN).x = 0 from rfl, Pi.zero_apply,
      add_zero] <;> abel

/-- With (S89) corrected (MBS-13), the sum of `φ̄^+_{2N}` is the sum `S_{ψ̄^3_{2N}}` of (S72) for `j = N − 1`. -/
example : sPhiPd f t = sPsi3d f t := rfl

end Sums

/-! ## The product of (S57) -/

/-- `vProd` is the empty product for `N = 2` (so `N = 2` is the general form with `W_g^{(1)}` alone), and
`V_g^{(1)}` on the wires `0, …, 3` for `N = 3`. -/
example (φ g : ℝ) : vProd 2 φ g = 1 ∧ vProd 3 φ g = HUBBARDMBQC.vGate (2 * 3) 0 φ g := by
  constructor
  · simp [vProd]
  · simp [vProd]

/-- For `N = 4`, `V_g^{(1)}` (wires `0, …, 3`) acts first and `V_g^{(2)}` (wires `2, …, 5`) after it. -/
example (φ g : ℝ) :
    vProd 4 φ g = HUBBARDMBQC.vGate (2 * 4) 2 φ g * HUBBARDMBQC.vGate (2 * 4) 0 φ g := by
  simp [vProd, List.range_succ]

end QCertBench.HUBBARDEND
