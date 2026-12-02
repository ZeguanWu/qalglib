import QCertBench.DIAMOND.Main
import QCertBench.CPTP.Sanity

/-!
# DIAMOND: sanity checks on the statement

The hypotheses of `QCertBench.DIAMOND.Statement` can hold together, so no claim is vacuous. This
first part uses no result of the main theorem (it was written before the proof):

* channels exist on every finite space: the identity channel (CPTP's `isChannel_id`) and, on a
  qubit, the completely depolarizing channel `Ω(M) = Tr(M) 1/2` (`depol`, `isChannel_depol`), so
  `ChannelNorm`, `ChannelComposition`, `Subadditive` and `KimmelForm` have instances with two different
  channels;
* the identity map is Hermitian preserving (`isHermitianPreserving_id`), so `PureInputs` has an
  instance;
* density operators exist on `X` and on `X × Z` for every nonempty `Z`, in particular on
  `X × Fin k` for `k ≥ 1` (`isDensity_ketbra_single`), so `OutputBound` and `KimmelForm` have inputs;
* the chain of `N` identity maps is the identity (`chain_id`).
-/

namespace QCertBench.DIAMOND

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

universe c

/-! ## Channels and inputs -/

/-- The Kraus operators `E_{a,b}/√2` of the completely depolarizing channel on a qubit. -/
def depolKraus (p : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.single p.1 p.2 1

/-- **The completely depolarizing channel** on a qubit, `Ω(M) = Tr(M) · 1/2`, in Kraus form. -/
def depol : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  krausMap depolKraus depolKraus

lemma sqrt_two_inv_sq : ((Real.sqrt 2)⁻¹ : ℂ) * star ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [show star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) by simp [Complex.conj_ofReal],
    ← mul_inv, h]
  norm_num

/-- `Ω(M) = Tr(M) · 1/2`. -/
theorem depol_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    depol M = (trace M / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  simp only [depol, krausMap, LinearMap.coe_mk, AddHom.coe_mk, depolKraus, Matrix.sum_apply,
    Fintype.sum_prod_type, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, mul_apply, Matrix.single_apply, trace_fin_two, one_apply] <;>
    ring_nf <;> simp <;> ring_nf <;> simp [h] <;> ring

theorem sum_kraus_depol : ∑ p, (depolKraus p)ᴴ * depolKraus p = 1 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [depolKraus, Fintype.sum_prod_type, Fin.sum_univ_two, one_apply, Complex.conj_ofReal] <;>
      ring_nf <;> simp [h]

/-- The completely depolarizing channel is a channel. -/
theorem isChannel_depol : IsChannel.{c} depol :=
  ⟨isCompletelyPositive_of_kraus (isKrausRep_iff.2 rfl),
    isTracePreserving_of_kraus sum_kraus_depol (isKrausRep_iff.2 rfl)⟩

/-- The identity map is Hermitian preserving. -/
theorem isHermitianPreserving_id {X : Type*} :
    IsHermitianPreserving (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) := fun _ h => h

/-- The pure state of a basis vector is a density operator, on every finite type. -/
theorem isDensity_ketbra_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsDensity (ketbra (EuclideanSpace.single i (1 : ℂ))) := by
  refine ⟨?_, ?_⟩
  · have : ketbra (EuclideanSpace.single i (1 : ℂ)) =
        vecMulVec (EuclideanSpace.single i (1 : ℂ)).ofLp
          (star (EuclideanSpace.single i (1 : ℂ)).ofLp) := by
      ext x y
      by_cases hx : x = i <;> by_cases hy : y = i <;> simp [ketbra, vecMulVec_apply, hx, hy]
    rw [this]
    exact posSemidef_vecMulVec_self_star _
  · rw [trace, Finset.sum_eq_single i]
    · simp [ketbra]
    · intro x _ hx
      simp [ketbra, hx]
    · simp

/-- The chain of `N` identity maps is the identity. -/
theorem chain_id {X : Type*} (N : ℕ) :
    chain (fun _ : Fin N => (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)) = LinearMap.id := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [chain, ih, LinearMap.id_comp]

/-! ## With the main theorem -/

section Main

open QCertBench.HELSTROM
open scoped Matrix.Norms.L2Operator

/-- **`ChannelNorm` on the identity**: `‖id‖_⋄ = 1` on every nonempty space. -/
theorem diamondNorm_id {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] :
    diamondNorm (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) = 1 :=
  diamondNorm_channel
    (isChannel_id : IsChannel.{0} (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ))

/-- **The completely depolarizing channel against the identity on a qubit**:
`½ ≤ ½‖Ω − id‖_⋄ ≤ 1`. The lower bound is the trace distance of the outputs on `|0⟩⟨0|`
(`OutputBound`), `½‖½·1 − |0⟩⟨0|‖₁ ≥ ½`, by duality with `diag(−1, 1)`. -/
theorem half_le_diamondDist_depol :
    (1 / 2 : ℝ) ≤ diamondDist depol (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) ∧
      diamondDist depol (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) ≤ 1 := by
  refine ⟨?_, diamondDist_le_one (isChannel_depol.{0}) (isChannel_id.{0, 0})⟩
  have hρ := isDensity_ketbra_single (0 : Fin 2)
  have h := traceDist_apply_le depol LinearMap.id hρ
  refine le_trans ?_ h
  rw [traceDist, depol_apply, hρ.2, LinearMap.id_apply]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, 1]
  have hB : Bᴴ * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hval : hsInner B ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ketbra (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) = 1 := by
    simp [hsInner, B, ketbra, trace_fin_two, mul_apply, Fin.sum_univ_two]
  have h1 := norm_hsInner_le_of_norm_le_one
    (A := (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ketbra (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)))
    (norm_le_one_of_isometry hB)
  rw [hval, norm_one] at h1
  linarith

/-- The transpose map does not increase the trace norm: `⟨S, Mᵀ⟩ = ⟨Sᵀ, M⟩` with `Sᵀ` unitary. -/
theorem traceNorm_transpose_le {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) :
    traceNorm Mᵀ ≤ traceNorm M := by
  obtain ⟨S, hS, h⟩ := exists_unitary_hsInner_eq Mᵀ
  have hS' : S * Sᴴ = 1 := mul_eq_one_comm.1 hS
  have hT : (Sᵀ)ᴴ * Sᵀ = 1 := by
    have : (Sᵀ)ᴴ * Sᵀ = (S * Sᴴ)ᵀ := by
      ext i j
      simp [mul_apply, conjTranspose_apply, mul_comm]
    rw [this, hS', transpose_one]
  have e : hsInner S Mᵀ = hsInner Sᵀ M := by
    simp only [hsInner, trace, diag_apply, mul_apply, conjTranspose_apply, transpose_apply]
    exact Finset.sum_comm
  have h1 := norm_hsInner_le_of_norm_le_one (A := M) (norm_le_one_of_isometry hT)
  have h2 : traceNorm Mᵀ = (hsInner S Mᵀ).re := by rw [h, Complex.ofReal_re]
  rw [h2, e]
  exact (Complex.re_le_norm _).trans h1

/-- **TQI Example 3.42 on a qubit: the reference system matters.** For the transpose map `T`,
`‖T‖₁ ≤ 1` (the induced trace norm, no reference) but `‖T‖_⋄ ≥ 2`: on `½ vec(1) vec(1)*`, of trace
norm `1`, `T ⊗ 1` gives `½ W` with `W` the swap, and `⟨W, ½W⟩ = 2`. -/
theorem transpose_reference_matters :
    inducedTraceNorm (transposeMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) ≤ 1 ∧
      2 ≤ diamondNorm (transposeMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) := by
  refine ⟨inducedTraceNorm_le zero_le_one fun M => by
    rw [one_mul]; exact traceNorm_transpose_le M, ?_⟩
  let v : EuclideanSpace ℂ (Fin 2 × Fin 2) := WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0
  have hv : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  set τ := (1 / 2 : ℂ) • ketbra v
  have hτ : traceNorm τ ≤ 1 := by
    rw [traceNorm_smul, traceNorm_ketbra, hv]
    norm_num
  let W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
  have hW : Wᴴ * W = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [W, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, one_apply]
  have hTτ : tensorId transposeMap (Fin 2) τ = (1 / 2 : ℂ) • W := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [τ, W, v, transposeMap, tensorId_apply, ketbra]
  have hval : hsInner W ((1 / 2 : ℂ) • W) = 2 := by
    rw [hsInner, Matrix.mul_smul, hW, trace_smul, trace_one]
    simp
    norm_num
  have h1 := norm_hsInner_le_of_norm_le_one (A := (1 / 2 : ℂ) • W) (norm_le_one_of_isometry hW)
  rw [hval] at h1
  have h2 := le_inducedTraceNorm (tensorId transposeMap (Fin 2)) hτ
  rw [hTτ] at h2
  have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h3] at h1
  exact h1.trans h2

end Main

end

end QCertBench.DIAMOND
