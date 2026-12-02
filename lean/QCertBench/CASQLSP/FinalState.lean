import QCertBench.CASQLSP.WalkData

/-!
# CASQLSP: the state after `T` walk steps

`WalkData.final_state`: under CAS22 Theorem 3's hypotheses for the walk with `σ_P = {i}`, an even
`T`, and a start vector `ψ` with `W₀²ψ = −ψ`, `Zψ = ψ`, `Rψ = ψ`, the state `U_T(T)ψ` is within
`√2 · bound3 · ‖ψ‖` of `2p`, where `p` is a vector with `Rp = p` (ancillas in `|0⟩`), `Zp = p`,
`RU_Tp = −U_Tp` (so `ΠU_Tp = 0`) and `‖2p‖ = ‖ψ‖`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.DISCADIAB
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Conjugation and the real functional calculus, and inverses -/

lemma cfc_conj_inv_real {Z M : Matrix ι ι ℂ} (hZ : Zᴴ = Z) (hZZ : Z * Z = 1) (hM : IsSelfAdjoint M)
    (f : ℝ → ℝ) (hf : Continuous f) : cfc f (Z * M * Z) = Z * cfc f M * Z := by
  set u : unitary (Matrix ι ι ℂ) := ⟨Z, mem_unitary_of_inv hZ hZZ⟩ with hu
  have happ : ∀ x, Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u x = Z * x * Z := fun x => by
    rw [Unitary.conjStarAlgAut_apply, hu]
    show Z * x * star Z = Z * x * Z
    rw [star_eq_conjTranspose, hZ]
  have hc : Continuous (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u) := by
    have : ⇑(Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u) = fun x => Z * x * Z := funext happ
    rw [this]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hφa : IsSelfAdjoint (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u M) := by
    rw [happ, IsSelfAdjoint, star_mul, star_mul, hM.star_eq, star_eq_conjTranspose Z, hZ, mul_assoc]
  have h := StarAlgHomClass.map_cfc (R := ℝ) (S := ℂ) (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u) f M
    hf.continuousOn hc hM hφa
  rw [happ, happ] at h
  exact h.symm

lemma inv_conj_inv {Z X : Matrix ι ι ℂ} (hZZ : Z * Z = 1) : (Z * X * Z)⁻¹ = Z * X⁻¹ * Z := by
  have hZi : Z⁻¹ = Z := Matrix.inv_eq_left_inv hZZ
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hZi, mul_assoc]

/-- A Hermitian involution commuting with `P` and `P'` commutes with the Kato rotation. -/
lemma katoRot_comm {J P P' : Matrix ι ι ℂ} (hJ : Jᴴ = J) (hJJ : J * J = 1) (hP : J * P = P * J)
    (hP' : J * P' = P' * J) : J * katoRot P P' = katoRot P P' * J := by
  have cP : Commute J P := hP
  have cP' : Commute J P' := hP'
  have cS : Commute J (overlap P P') :=
    (cP'.mul_right cP).add_right (((Commute.one_right J).sub_right cP').mul_right
      ((Commute.one_right J).sub_right cP))
  have hS : J * overlap P P' = overlap P P' * J := cS.eq
  have hSs : J * star (overlap P P') = star (overlap P P') * J := by
    have := congrArg star hS
    rw [star_mul, star_mul, star_eq_conjTranspose J, hJ] at this
    exact this.symm
  have hM : J * (overlap P P' * star (overlap P P')) * J = overlap P P' * star (overlap P P') := by
    rw [(cS.mul_right (hSs : Commute J _)).eq, mul_assoc, hJJ, mul_one]
  have hsa : IsSelfAdjoint (overlap P P' * star (overlap P P')) := by
    rw [IsSelfAdjoint, star_mul, star_star]
  have hsq := cfc_conj_inv_real hJ hJJ hsa Real.sqrt Real.continuous_sqrt
  rw [hM] at hsq
  have key : J * katoRot P P' * J = katoRot P P' := by
    unfold katoRot
    calc J * ((cfc Real.sqrt (overlap P P' * star (overlap P P')))⁻¹ * overlap P P') * J
        = (J * cfc Real.sqrt (overlap P P' * star (overlap P P')) * J)⁻¹ * (J * overlap P P' * J) := by
          rw [inv_conj_inv hJJ]
          simp only [mul_assoc]; rw [← mul_assoc J J, hJJ, one_mul]
      _ = _ := by
          rw [← hsq, hS, mul_assoc, hJJ, mul_one]
  calc J * katoRot P P' = J * katoRot P P' * J * J := by rw [mul_assoc _ J J, hJJ, mul_one]
    _ = katoRot P P' * J := by rw [key]

end

end QCertBench.CASQLSP
