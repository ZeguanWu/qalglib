import QCertBench.CASQLSP.FinalState2

/-!
# CASQLSP: the state after `T` walk steps (`final_state`)
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.DISCADIAB
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma av_unitary_of {M : Matrix ι ι ℂ} (hM : M ∈ unitary (Matrix ι ι ℂ)) (v : EuclideanSpace ℂ ι) :
    av (star M) (av M v) = v := by
  rw [← av_mul, Unitary.star_mul_self_of_mem hM, av_one]

lemma av_inv {M : Matrix ι ι ℂ} (hM : M * M = 1) (v : EuclideanSpace ℂ ι) : av M (av M v) = v := by
  rw [← av_mul, hM, av_one]

lemma two_ne_zero_I : Complex.I ≠ -Complex.I := by
  intro h0
  have : (2 : ℂ) * Complex.I = 0 := by linear_combination h0
  simp at this

namespace WalkData

variable {R Z : Matrix ι ι ℂ} {U : ℕ → Matrix ι ι ℂ} (D : WalkData R Z U)
include D

lemma proj_eq (j : ℕ) : proj (walk R U) sigI j = eproj (walk R U j) Complex.I :=
  specProj_singleton _ _

lemma J_proj' (j : ℕ) : (Z * R) * proj (walk R U) sigI j = proj (walk R U) sigI j * (Z * R) :=
  D.J_proj j

lemma proj_idem (j : ℕ) : proj (walk R U) sigI j * proj (walk R U) sigI j = proj (walk R U) sigI j := by
  rw [D.proj_eq, eproj_mul, if_pos rfl]

lemma Z_proj (j : ℕ) :
    Z * proj (walk R U) sigI j = eproj (walk R U j) (-Complex.I) * Z := by
  have h := D.Z_proj_Z j
  rw [specProj_singleton, specProj_singleton] at h
  rw [D.proj_eq, ← h, mul_assoc _ Z Z, D.hZZ, mul_one]

/-- The ideal states `y_m = U^A(m) P(0) ψ` (as a function of `m`). -/
lemma ideal_props {T : ℕ} {c₁ c₂ Δ : ℕ → ℝ} (H : Hyp3 T (walk R U) sigI c₁ c₂ Δ)
    (ψ : EuclideanSpace ℂ ι) (hψZ : av Z ψ = ψ) (hψR : av R ψ = ψ) :
    ∀ m ≤ T,
      av (walk R U m) (av (adiabaticEvolution (walk R U) sigI m) (av (proj (walk R U) sigI 0) ψ)) =
        Complex.I • av (adiabaticEvolution (walk R U) sigI m) (av (proj (walk R U) sigI 0) ψ) ∧
      av (Z * R) (av (adiabaticEvolution (walk R U) sigI m) (av (proj (walk R U) sigI 0) ψ)) =
        av (adiabaticEvolution (walk R U) sigI m) (av (proj (walk R U) sigI 0) ψ) := by
  have hP4 := proposition4 (ι := ι) T (walk R U) sigI c₁ c₂ (fun _ n => Δ n) H.toHyp15
  have hW : ∀ m ≤ T, av (walk R U m)
      (av (adiabaticEvolution (walk R U) sigI m) (av (proj (walk R U) sigI 0) ψ)) =
        Complex.I • av (adiabaticEvolution (walk R U) sigI m) (av (proj (walk R U) sigI 0) ψ) := by
    intro m hm
    have := D.walk_normal m
    have e : av (adiabaticEvolution (walk R U) sigI m) (av (proj (walk R U) sigI 0) ψ) =
        av (proj (walk R U) sigI m) (av (proj (walk R U) sigI m * adiabaticEvolution (walk R U) sigI m) ψ) := by
      rw [← av_mul, ← av_mul, ← mul_assoc, D.proj_idem, (hP4 m hm).2]
    rw [e, ← av_mul, D.proj_eq m, mul_eproj, av_smul]
  intro m
  induction m with
  | zero =>
    intro hm
    refine ⟨hW 0 hm, ?_⟩
    show av (Z * R) (av 1 (av (proj (walk R U) sigI 0) ψ)) = av 1 (av (proj (walk R U) sigI 0) ψ)
    rw [av_one, ← av_mul, D.J_proj' 0, av_mul, av_mul, hψR, hψZ]
  | succ m ih =>
    intro hm
    refine ⟨hW (m + 1) hm, ?_⟩
    have e : av (adiabaticEvolution (walk R U) sigI (m + 1)) (av (proj (walk R U) sigI 0) ψ) =
        Complex.I • av (katoRot (proj (walk R U) sigI m) (proj (walk R U) sigI (m + 1)))
          (av (adiabaticEvolution (walk R U) sigI m) (av (proj (walk R U) sigI 0) ψ)) := by
      show av ((katoRot (proj (walk R U) sigI m) (proj (walk R U) sigI (m + 1)) * walk R U m) *
        adiabaticEvolution (walk R U) sigI m) (av (proj (walk R U) sigI 0) ψ) = _
      rw [av_mul, av_mul, (ih (by omega)).1, map_smul]
    rw [e, map_smul, ← av_mul,
      katoRot_comm D.J_ct D.J_sq (D.J_proj' m) (D.J_proj' (m + 1)), av_mul, (ih (by omega)).2]

end WalkData

end

end QCertBench.CASQLSP
