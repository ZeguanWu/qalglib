import QCertBench.AA.Iterate

/-!
# AA: the rotation and the probability after `m` rounds

`rotation_proof : Rotation` (the block `aa`'s form) and `measureAfter_proof : MeasureAfter`
(BHMT p. 7). Both apply item `ROT2`'s accepted theorems (`ROT2.rotation_proof`,
`ROT2.eq8_proof`) to the program's state `(−R_ψ R_K)^m ψ` (`run_aaProgram`).
-/

namespace QCertBench.AA

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace

noncomputable section

variable {n : ℕ}

/-- `c g + d b`, with `g` a good unit vector and `b` a bad one, has good probability `c²`. -/
lemma goodProb_comb {χ : Qubits n → Fin 2} {g b : State n} (hg : g ∈ goodSub χ)
    (hb : b ∈ (goodSub χ)ᗮ) (hg1 : ‖g‖ = 1) (c d : ℝ) :
    goodProb χ ((c : ℂ) • g + (d : ℂ) • b) = c ^ 2 := by
  rw [goodProb_eq_succProb]
  show ‖(goodSub χ).starProjection _‖ ^ 2 = _
  rw [map_add, map_smul, map_smul, Submodule.starProjection_eq_self_iff.mpr hg,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hb, smul_zero, add_zero, norm_smul, hg1,
    mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `c Ψ₁ + d Ψ₀` has good probability `c² a`. -/
lemma goodProb_good_bad (χ : Qubits n → Fin 2) (ψ : State n) (c d : ℝ) :
    goodProb χ ((c : ℂ) • ROT2.good (goodSub χ) ψ + (d : ℂ) • ROT2.bad (goodSub χ) ψ) =
      c ^ 2 * goodProb χ ψ := by
  rw [goodProb_eq_succProb, goodProb_eq_succProb]
  show ‖(goodSub χ).starProjection _‖ ^ 2 = c ^ 2 * ‖(goodSub χ).starProjection ψ‖ ^ 2
  rw [map_add, map_smul, map_smul, Submodule.starProjection_eq_self_iff.mpr (ROT2.good_mem _ _),
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (ROT2.bad_mem _ _), smul_zero, add_zero,
    norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

/-- **Block `aa`**: `Q^m 𝒜|0⟩ = sin((2m + 1)θ)|good⟩ + cos((2m + 1)θ)|bad⟩`, with good probability
`sin²((2m + 1)θ)`. -/
theorem rotation_proof : Rotation := by
  intro n U χ g b θ hU hg hb hg1 hb1 hψ m
  have hrot := ROT2.rotation_proof ℂ (State n) (goodSub χ) g b (act U (ket 0)) θ hg hb hg1 hb1 hψ
  rw [run_aaProgram hU, hrot.2 m]
  exact ⟨rfl, goodProb_comb hg hb hg1 _ _⟩

/-- **BHMT p. 7**: for `0 < a < 1`, measuring `Q^m 𝒜|0⟩` gives a good outcome with probability
`sin²((2m + 1)θ_a)`. From BHMT Eq. (8) (item `ROT2`). -/
theorem measureAfter_proof : MeasureAfter := by
  intro n U χ hU ha0 ha1 θ hθ hθ0 hθ1 m
  have hs : ROT2.succProb (goodSub χ) (act U (ket 0)) = goodProb χ (act U (ket 0)) :=
    (goodProb_eq_succProb _ _).symm
  have h8 := ROT2.eq8_proof ℂ (State n) (goodSub χ) (act U (ket 0)) (norm_act_ket_zero hU)
    (by rwa [hs]) (by rwa [hs]) θ (by rwa [hs]) hθ0 hθ1 m
  rw [hs] at h8
  rw [run_aaProgram hU, h8]
  refine (goodProb_good_bad χ _ _ _).trans ?_
  show (Real.sin ((2 * (m : ℝ) + 1) * θ) / Real.sqrt (goodProb χ (act U (ket 0)))) ^ 2 *
    goodProb χ (act U (ket 0)) = _
  rw [div_pow, Real.sq_sqrt ha0.le, div_mul_cancel₀ _ ha0.ne']

end

end QCertBench.AA
