import QCertBench.ZZPATTERN.Three

/-!
# ZZPATTERN: the rounds, the counts and the Euler legs

* `rounds`: the body is the first round and the central qubit, and `|G'_proj⟩` is `|G_proj⟩` with the
  central projector applied (from `Two.lean`, `Three.lean`).
* `counts`: the qubit and measurement counts, by `decide` on the drawn clusters.
* `eulerLeg`: LQRSS22 Eq. (S8) from item CLUSTERGATES' `rotationGadget` (RBB03 Procedure 2):
  RBB03's `U_Rot[α, β, γ] = U_x[γ] U_z[β] U_x[α]` is `eulerMat α β γ`, and RBB03's byproduct
  `σ_x^{s_2+s_4} σ_z^{s_1+s_3}` is `(−1)^{(s_2+s_4)(s_1+s_3)} Z^{s_1+s_3} X^{s_2+s_4}`; the sign goes into
  the factor.
-/

namespace QCertBench.ZZPATTERN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.CLUSTERGATES
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.LOCALCOMP QCertBench.CLUSTER2DUNIV

noncomputable section

theorem rounds : Rounds :=
  ⟨CM₂, center₂_notMem, rounds₂, CM₃, center₃_notMem, rounds₃⟩

theorem counts : Counts :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

lemma uzMat_eq_rzMat (α : ℝ) : uzMat α = rzMat α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [uzMat, rzMat, Complex.ofReal_div]

lemma uRot_eq_eulerMat (α β γ : ℝ) : uRot α β γ = eulerMat α β γ := by
  rw [uRot, eulerMat, uzMat_eq_rzMat]
  rfl

theorem eulerLeg : EulerLeg := by
  intro α β γ s
  obtain ⟨μ, hμ, hout, -⟩ := rotationGadget α β γ s
  have hzx := zx_comm (s (chainQ 0) + s (chainQ 2)) (s (chainQ 1) + s (chainQ 3))
  have hκ2 := GADGETTHM.neg_one_pow_mul_self
    ((s (chainQ 1) + s (chainQ 3)) * (s (chainQ 0) + s (chainQ 2)))
  have hop : byprodRot s * op1 (uRot α β γ) =
      (-1 : ℂ) ^ (((s (chainQ 1) + s (chainQ 3)) * (s (chainQ 0) + s (chainQ 2)) : Fin 2) : ℕ) •
        op1 (pauliZMat ^ ((s (chainQ 0) + s (chainQ 2) : Fin 2) : ℕ) *
          pauliXMat ^ ((s (chainQ 1) + s (chainQ 3) : Fin 2) : ℕ) * eulerMat α β γ) := by
    rw [hzx, smul_mul_assoc, ← op1_smul, smul_smul, hκ2, one_smul, byprodRot, ← op1_mul,
      uRot_eq_eulerMat]
  have hκ : (-1 : ℂ) ^ (((s (chainQ 1) + s (chainQ 3)) * (s (chainQ 0) + s (chainQ 2)) : Fin 2) : ℕ)
      ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨fun y => μ y * (-1 : ℂ) ^ (((s (chainQ 1) + s (chainQ 3)) *
    (s (chainQ 0) + s (chainQ 2)) : Fin 2) : ℕ), fun h => hμ (funext fun y => ?_), fun ψ x => ?_⟩
  · have hy := congrFun h y
    simp only [Pi.zero_apply, mul_eq_zero, hκ, or_false] at hy
    exact hy
  · rw [hout, hop, act_smul, _root_.smul_apply, PiLp.smul_apply, smul_eq_mul]
    ring

end

end QCertBench.ZZPATTERN
