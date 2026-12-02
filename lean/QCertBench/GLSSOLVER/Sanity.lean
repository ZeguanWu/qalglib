import QCertBench.GLSSOLVER.Defs
import QCertBench.PINVSTATE.Sanity
import QCertBench.BLOCKENC.Basic

/-!
# GLSSOLVER: sanity checks of the definitions

These lemmas check that the frozen definitions of `QCertBench.GLSSOLVER.Defs` mean what CGJ
(arXiv:1804.01973v2) pp. 40–42 say. They are not claims of the item, which claims no theorem.
* `posDef_cplx`: a real positive definite `Ω` is positive definite in `ℂ` (R3).
* `invSqrt_isHermitian`, `invSqrt_mul_self`: `Ω^{−1/2}` is Hermitian and squares to `Ω⁻¹`.
* `glsSol_eq_inv`: when `XᵀΩ⁻¹X` is invertible, the GLS solution is p. 40's
  `(XᵀΩ⁻¹X)⁻¹XᵀΩ⁻¹y⃗` (R2).
* `ssResNorm_nonneg`, `ssResNorm_le_one`, and the same for `ssResΩ`: the normalized residual lies in
  `[0, 1]`.
* `theorem36Hyp_instance`: all of Theorem 36's hypotheses hold together, for `M = N = 1`,
  `X = Ω = 1`, `y⃗ = 1`, `s = 0` and identity unitaries, for every `κ_A ≥ 1`, `κ_Ω ≥ 1`, `η ≥ 0`.

CGJ's identity `glsState = proofTarget` (issue GLSSOLVER-1) is not proved here.
-/

namespace QCertBench.GLSSOLVER.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.PINVSTATE QCertBench.GLSSOLVER
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {M N : ℕ}

/-! ## `Ω` in `ℂ` and `Ω^{−1/2}` -/

/-- A real positive definite `Ω` is positive definite as a complex matrix: for `x = a + ib`,
`x* Ω x = aᵀΩa + bᵀΩb`, since `Ω` is symmetric. -/
theorem posDef_cplx {Ω : Matrix (Fin M) (Fin M) ℝ} (hΩ : Ω.PosDef) : (cplx Ω).PosDef := by
  have hs : ∀ i j, Ω j i = Ω i j := fun i j => by
    simpa using congrFun (congrFun hΩ.1 i) j
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simp [cplx, conjTranspose_apply, hs]
  set a : Fin M → ℝ := fun i => (x i).re
  set b : Fin M → ℝ := fun i => (x i).im
  have hexp : star x ⬝ᵥ (cplx Ω *ᵥ x) = ∑ i, ∑ j, star (x i) * ((Ω i j : ℂ) * x j) := by
    simp only [dotProduct, mulVec, cplx, map_apply, Pi.star_apply, Finset.mul_sum]
  have hre1 : ∀ i j, (star (x i) * ((Ω i j : ℂ) * x j)).re =
      Ω i j * ((x i).re * (x j).re + (x i).im * (x j).im) := fun i j => by
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him1 : ∀ i j, (star (x i) * ((Ω i j : ℂ) * x j)).im =
      Ω i j * ((x i).re * (x j).im - (x i).im * (x j).re) := fun i j => by
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre : (star x ⬝ᵥ (cplx Ω *ᵥ x)).re = a ⬝ᵥ (Ω *ᵥ a) + b ⬝ᵥ (Ω *ᵥ b) := by
    rw [hexp, Complex.re_sum]
    simp only [Complex.re_sum, hre1, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, a, b]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have him : (star x ⬝ᵥ (cplx Ω *ᵥ x)).im = 0 := by
    rw [hexp, Complex.im_sum]
    simp only [Complex.im_sum, him1]
    have h1 : ∑ i, ∑ j, Ω i j * ((x i).im * (x j).re) =
        ∑ i, ∑ j, Ω i j * ((x i).re * (x j).im) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, h1, sub_self]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · refine Or.inr fun hb => hx ?_
      funext i
      apply Complex.ext
      · simpa [a] using congrFun ha i
      · simpa [b] using congrFun hb i
    · exact Or.inl ha
  have hqa : 0 ≤ a ⬝ᵥ (Ω *ᵥ a) := by simpa using hΩ.posSemidef.dotProduct_mulVec_nonneg a
  have hqb : 0 ≤ b ⬝ᵥ (Ω *ᵥ b) := by simpa using hΩ.posSemidef.dotProduct_mulVec_nonneg b
  have hpos : 0 < a ⬝ᵥ (Ω *ᵥ a) + b ⬝ᵥ (Ω *ᵥ b) := by
    rcases hab with h | h
    · have := hΩ.dotProduct_mulVec_pos h
      simp only [star_trivial] at this
      linarith
    · have := hΩ.dotProduct_mulVec_pos h
      simp only [star_trivial] at this
      linarith
  rw [Complex.lt_def]
  exact ⟨by simpa [hre] using hpos, by simpa using him.symm⟩

/-- `Ω^{−1/2}` is Hermitian (the functional calculus of a real function). -/
theorem invSqrt_isHermitian (Ω : Matrix (Fin M) (Fin M) ℂ) : (invSqrt Ω).IsHermitian :=
  (cfc_predicate _ Ω : IsSelfAdjoint _).isHermitian

/-- For positive definite `Ω`, `Ω^{−1/2}Ω^{−1/2} = Ω⁻¹`. -/
theorem invSqrt_mul_self {Ω : Matrix (Fin M) (Fin M) ℂ} (hΩ : Ω.PosDef) :
    invSqrt Ω * invSqrt Ω = Ω⁻¹ := by
  have hsa : IsSelfAdjoint Ω := hΩ.1.isSelfAdjoint
  have hspec : ∀ x ∈ spectrum ℝ Ω, 0 < x := fun x hx => by
    obtain ⟨i, rfl⟩ := hΩ.1.spectrum_real_eq_range_eigenvalues ▸ hx
    exact hΩ.eigenvalues_pos i
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (spectrum ℝ Ω) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (hspec x hx).ne'
  set f : ℝ → ℝ := fun x => x ^ (-(1 / 2 : ℝ)) with hf
  have h1 : invSqrt Ω * invSqrt Ω * Ω = 1 := by
    calc invSqrt Ω * invSqrt Ω * Ω
        = cfc (fun x => f x * f x) Ω * cfc (id : ℝ → ℝ) Ω := by
          rw [cfc_mul f f Ω hcont hcont, cfc_id ℝ Ω]; rfl
      _ = cfc (fun x => f x * f x * id x) Ω := by
          rw [← cfc_mul (fun x => f x * f x) id Ω (hcont.mul hcont) continuousOn_id]
      _ = cfc (1 : ℝ → ℝ) Ω := by
          refine cfc_congr fun x hx => ?_
          have hx0 := hspec x hx
          simp only [hf, id_eq, Pi.one_apply]
          rw [← Real.rpow_add hx0, ← Real.rpow_add_one hx0.ne']
          norm_num
      _ = 1 := cfc_one ℝ Ω
  exact (Matrix.inv_eq_left_inv h1).symm

/-- The same for a real positive definite `Ω`, through `posDef_cplx`. -/
theorem invSqrt_cplx_mul_self {Ω : Matrix (Fin M) (Fin M) ℝ} (hΩ : Ω.PosDef) :
    invSqrt (cplx Ω) * invSqrt (cplx Ω) = (cplx Ω)⁻¹ :=
  invSqrt_mul_self (posDef_cplx hΩ)

/-! ## The solutions -/

/-- When `XᵀΩ⁻¹X` is invertible, the GLS solution is p. 40's `(XᵀΩ⁻¹X)⁻¹XᵀΩ⁻¹y⃗` (R2). -/
theorem glsSol_eq_inv (X : Matrix (Fin M) (Fin N) ℝ) (Ω : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) (h : IsUnit ((cplx X)ᵀ * (cplx Ω)⁻¹ * cplx X)) :
    glsSol X Ω y = toEuclideanLin
      (((cplx X)ᵀ * (cplx Ω)⁻¹ * cplx X)⁻¹ * (cplx X)ᵀ * (cplx Ω)⁻¹) (cvec y) := by
  rw [glsSol, pinv_eq_inv h]

/-! ## The residual -/

/-- `‖(I − Π_col(A))v‖ ≤ ‖v‖`: `I − Π_col(A)` is the projector onto `col(A)ᗮ`. -/
theorem norm_sub_colProj_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ m) :
    ‖toEuclideanLin (1 - colProj A) v‖ ≤ ‖v‖ := by
  have h : toEuclideanLin (1 - colProj A) v = (colSpace A)ᗮ.starProjection v := by
    rw [Submodule.starProjection_orthogonal_val, map_sub, LinearMap.sub_apply,
      toEuclideanLin_colProj]
    simp
  rw [h]
  exact Submodule.norm_starProjection_apply_le _ v

theorem ssResNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ m) : 0 ≤ ssResNorm A v :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem ssResNorm_le_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (v : EuclideanSpace ℂ m) : ssResNorm A v ≤ 1 := by
  rcases eq_or_ne ‖v‖ 0 with h | h
  · simp [ssResNorm, h]
  · rw [ssResNorm, ssRes, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_colProj_le A v) 2

/-- `\bar{SS}^Ω_res ∈ [0, 1]`. -/
theorem ssResΩ_mem (X : Matrix (Fin M) (Fin N) ℝ) (Ω : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) :
    0 ≤ ssResΩ X Ω y ∧ ssResΩ X Ω y ≤ 1 :=
  ⟨ssResNorm_nonneg _ _, ssResNorm_le_one _ _⟩

/-! ## The hypotheses hold together -/

/-- `X = 1 ∈ ℝ^{1×1}`. -/
def X₀ : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- `Ω = 1 ∈ ℝ^{1×1}`. -/
def Ω₀ : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- `y⃗ = 1 ∈ ℝ^1`. -/
def y₀ : Fin 1 → ℝ := fun _ => 1

lemma cplx_one {k : ℕ} : cplx (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
  simp [cplx]

lemma invSqrt_one {k : ℕ} : invSqrt (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
  rw [invSqrt, ← map_one (algebraMap ℝ (Matrix (Fin k) (Fin k) ℂ)), cfc_algebraMap]
  simp

lemma glsA₀ : glsA X₀ Ω₀ = 1 := by
  simp [glsA, X₀, Ω₀, cplx_one, invSqrt_one]

lemma pinv_one : pinv (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  rw [pinv_eq_inv isUnit_one, inv_one]

lemma colProj_one : colProj (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  rw [← mul_pinv_eq_colProj, pinv_one, Matrix.one_mul]

lemma ssResΩ₀ : ssResΩ X₀ Ω₀ y₀ = 0 := by
  simp [ssResΩ, ssResNorm, ssRes, glsA₀, colProj_one]

lemma pad_one : pad 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  ext x y
  have hx : x = y := Subsingleton.elim x y
  subst hx
  simp [pad, CIRCUIT.toNat]

lemma isBlockEncoding_one :
    IsBlockEncoding 1 0 0 (pad 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) (1 : Op (0 + 0)) := by
  refine ⟨one_mem _, one_pos, le_rfl, ?_⟩
  rw [block_one, pad_one]
  simp

lemma act_one_ket :
    act (1 : Op 0) (ket 0) = (1 : ℂ) • padVec 0 (cvec y₀) := by
  ext x
  simp [act, ket, padVec, cvec, y₀, CIRCUIT.toNat, Subsingleton.elim x 0]

/-- **All of Theorem 36's hypotheses hold together** (`theorem36Hyp_instance`): `M = N = 1`,
`X = Ω = 1`, `y⃗ = 1`, on `s = 0` qubits with identity unitaries and `α_X = α_Ω = 1`, for every
`κ_A ≥ 1`, `κ_Ω ≥ 1` and `η ≥ 0`. -/
theorem theorem36Hyp_instance {κA κΩ η : ℝ} (hA : 1 ≤ κA) (hΩ : 1 ≤ κΩ) (hη : 0 ≤ η) :
    Theorem36Hyp 0 0 0 1 1 κA κΩ η X₀ Ω₀ y₀ (1 : Op 0) (1 : Op (0 + 0)) (1 : Op (0 + 0)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, one_mem _, ⟨1, act_one_ket⟩, ?_, ?_⟩
  · simp [X₀, cplx_one]
  · simp [Ω₀, cplx_one]
  · exact PosDef.one
  · rw [glsA₀, pinv_one, norm_one]
    exact hA
  · rw [Ω₀, cplx_one, inv_one, norm_one]
    exact hΩ
  · rw [ssResΩ₀]
    exact hη
  · norm_num
  · norm_num
  · simpa [X₀, cplx_one] using isBlockEncoding_one
  · simpa [Ω₀, cplx_one, invSqrt_one] using isBlockEncoding_one

end QCertBench.GLSSOLVER.Sanity
