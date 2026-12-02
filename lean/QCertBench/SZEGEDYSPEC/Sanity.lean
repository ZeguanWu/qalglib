import QCertBench.SZEGEDYSPEC.Statement
import QCertBench.MARKOV.Sanity

/-!
# SZEGEDYSPEC: sanity checks for the statement

Everything here is proved directly from the definitions; nothing uses the main proof, and nothing
here is part of the statement.

1. **The hypotheses hold for every pair of index types.** The standard basis is an orthonormal
   system of any finite size (`hyps_any`), so `SpectralTheorem` is not vacuous for any `n`, `m`.
2. **`A = B`** (`ℂ¹`, `v = w = e₀`): `M` has the eigenvector `(1, 1)` for the eigenvalue `1`, so
   `S₁ ≠ 0`, and `μ` fixes `e₀ ∈ A ∩ B` (row 1 is not vacuous; `same_*`).
3. **`A ⊥ B`** (`ℂ²`, `v = e₀`, `w = e₁`): `M = 0`, so `S₀` is everything, and `μ = −1` on `e₀` and
   `e₁` (row 4 is not vacuous; `perp_*`). Here `(a, b) = (1, 0) ∈ S₀` has `⟨a, a⟩ = 1 ≠ 0 = ⟨b, b⟩`,
   so Sze04 Lemma 10 (45) fails at `λ = 0` (issue SZS-2), while Theorem 5's norm is right:
   `‖τ₊(1, 0)‖ = 1 = √(1 − 0²)` (`perp_lemma10_fails`, `perp_norm`).
4. **An angle `θ = π/4`** (`ℂ²`, `v = e₀`, `w = (e₀ + e₁)/√2`): `X = (1/√2)`, `(1, 1) ∈ S_{1/√2}`, and
   a direct computation gives `μ τ₊(1, 1) = −i τ₊(1, 1)` with `τ₊(1, 1) ≠ 0`; and `−i` is the
   printed row-2 eigenvalue `2λ² − 1 − 2iλ√(1 − λ²)` at `λ = 1/√2`, which is `e^{−2iπ/4}`. So rows 2
   and 3 are not vacuous, and the signs of `i` in the table match `walkOp` (`angle_*`).
5. **A two-state chain, by hand** (`P = [[3/4, 1/4], [1/4, 3/4]]`, MARKOV's `family` with uniform `π`
   and `δ = 1/2`): every hypothesis of `PhaseGapBound` holds; the discriminant is
   `√(p_xy p_yx) = [[3/4, 1/4], [1/4, 3/4]]`; `1/2` is a singular value (eigenvector `(1, −1)` of
   `D†D`), so `π/3` is in the set defining `Δ(P)`, `Δ(P) ≤ 2π/3`; and `δ ≥ 1/2`, so the bound
   `2√δ ≥ √2` is not trivial and does not contradict `Δ(P) ≤ 2π/3` (`chain_*`).
-/

namespace QCertBench.SZEGEDYSPEC

open scoped InnerProductSpace
open Matrix
open QCertBench.JORDANROT (refl reflProd)

noncomputable section

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma proj_apply (u : ι → H) (x : H) : proj u x = ∑ i, ⟪u i, x⟫_ℂ • u i := by
  simp [proj, ContinuousLinearMap.sum_apply]

lemma refl_proj_apply (u : ι → H) (x : H) : refl (proj u) x = (2 : ℂ) • proj u x - x := by
  simp [JORDANROT.refl]

lemma walkOp_apply (v : ι → H) (w : κ → H) (x : H) :
    walkOp v w x = refl (proj w) (refl (proj v) x) :=
  rfl

/-- For a one-vector system, `ref x = 2⟨u|x⟩u − x`. -/
lemma refl_one (u : H) (x : H) :
    refl (proj (fun _ : Fin 1 => u)) x = (2 * ⟪u, x⟫_ℂ) • u - x := by
  rw [refl_proj_apply, proj_apply, Fin.sum_univ_one, smul_smul]

lemma discr_mulVec [DecidableEq ι] [DecidableEq κ] (v : ι → H) (w : κ → H) (c : ι ⊕ κ → ℂ) :
    discr v w *ᵥ c = fun k => (∑ l, ⟪Sum.elim v w k, Sum.elim v w l⟫_ℂ * c l) - c k := by
  funext k
  rw [discr, Matrix.sub_mulVec, Matrix.one_mulVec]
  rfl

end General

/-! ## 1. The hypotheses hold for every size -/

/-- The standard basis of `ℂ^ι` is an orthonormal system, for every finite `ι`. -/
theorem hyps_any (ι : Type) [Fintype ι] [DecidableEq ι] :
    Orthonormal ℂ (fun i : ι => EuclideanSpace.single i (1 : ℂ)) :=
  EuclideanSpace.orthonormal_single

/-! ## Coordinates -/

lemma inner_two (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

lemma inner_one (x y : EuclideanSpace ℂ (Fin 1)) : ⟪x, y⟫_ℂ = star (x 0) * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]

lemma norm_eq_one_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x : E}
    (h : ⟪x, x⟫_ℂ = 1) : ‖x‖ = 1 := by
  have h2 : ‖x‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 h2

lemma orthonormal_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u : E}
    (h : ⟪u, u⟫_ℂ = 1) : Orthonormal ℂ (fun _ : Fin 1 => u) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Subsingleton.elim i j, if_pos rfl, h]

/-- `e₀ = (1, 0)`. -/
def e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
/-- `e₁ = (0, 1)`. -/
def e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-! ## 2. `A = B` -/

section Same

/-- `e₀` in `ℂ¹`. -/
def f0 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]

/-- `v = w = e₀`. -/
abbrev vSame : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ => f0

lemma inner_f0 : ⟪f0, f0⟫_ℂ = 1 := by rw [inner_one]; simp [f0]

lemma norm_f0 : ‖f0‖ = 1 := norm_eq_one_of_inner inner_f0

theorem same_orthonormal : Orthonormal ℂ vSame := orthonormal_one inner_f0

/-- `M = [[0, 1], [1, 0]]` has the eigenvector `(1, 1)` for `1`: `S₁ ≠ 0`. -/
theorem same_eig_one : (fun _ => (1 : ℂ)) ∈ eigM vSame vSame 1 := by
  rw [eigM, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, discr_mulVec]
  funext k
  rcases k with k | k <;> fin_cases k <;> simp [vSame, norm_f0] <;> norm_num

/-- `μ` fixes `e₀ ∈ A ∩ B`. -/
theorem same_walk : walkOp vSame vSame f0 = f0 ∧ f0 ∈ spanOf vSame ⊓ spanOf vSame := by
  refine ⟨?_, ?_⟩
  · rw [walkOp_apply]
    simp only [refl_one, inner_one]
    ext i
    fin_cases i
    simp [f0]
    norm_num
  · rw [inf_idem]
    exact Submodule.subset_span ⟨0, rfl⟩

end Same

/-! ## 3. `A ⊥ B` -/

section Perp

/-- `v = e₀`. -/
abbrev vPerp : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => e0
/-- `w = e₁`. -/
abbrev wPerp : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => e1

lemma inner_e00 : ⟪e0, e0⟫_ℂ = 1 := by rw [inner_two]; simp [e0]
lemma inner_e11 : ⟪e1, e1⟫_ℂ = 1 := by rw [inner_two]; simp [e1]
lemma inner_e01 : ⟪e0, e1⟫_ℂ = 0 := by rw [inner_two]; simp [e0, e1]
lemma inner_e10 : ⟪e1, e0⟫_ℂ = 0 := by rw [inner_two]; simp [e0, e1]
lemma norm_e0 : ‖e0‖ = 1 := norm_eq_one_of_inner inner_e00
lemma norm_e1 : ‖e1‖ = 1 := norm_eq_one_of_inner inner_e11

theorem perp_orthonormal : Orthonormal ℂ vPerp ∧ Orthonormal ℂ wPerp :=
  ⟨orthonormal_one inner_e00, orthonormal_one inner_e11⟩

/-- `M = 0`, so `S₀` is the whole space. -/
theorem perp_eig_zero (c : Fin 1 ⊕ Fin 1 → ℂ) : c ∈ eigM vPerp wPerp 0 := by
  rw [eigM, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, discr_mulVec, zero_smul]
  funext k
  rcases k with k | k <;> fin_cases k <;>
    simp [Fintype.sum_sum_type, vPerp, wPerp, norm_e0, norm_e1, inner_e01, inner_e10]

theorem perp_walk : walkOp vPerp wPerp e0 = -e0 ∧ walkOp vPerp wPerp e1 = -e1 := by
  constructor <;>
  · rw [walkOp_apply]
    simp only [refl_one, inner_two]
    ext i
    fin_cases i <;> simp [e0, e1] <;> norm_num

/-- Sze04 Lemma 10 (45) at `λ = 0` fails: `(a, b) = (1, 0) ∈ S₀` with `⟨a, a⟩ = 1`, `⟨b, b⟩ = 0`. -/
theorem perp_lemma10_fails :
    Sum.elim (fun _ => (1 : ℂ)) 0 ∈ eigM vPerp wPerp 0 ∧
      ∑ i : Fin 1, star ((Sum.elim (fun _ => (1 : ℂ)) 0 : Fin 1 ⊕ Fin 1 → ℂ) (Sum.inl i)) *
          (Sum.elim (fun _ => (1 : ℂ)) 0 : Fin 1 ⊕ Fin 1 → ℂ) (Sum.inl i) = 1 ∧
      ∑ j : Fin 1, star ((Sum.elim (fun _ => (1 : ℂ)) 0 : Fin 1 ⊕ Fin 1 → ℂ) (Sum.inr j)) *
          (Sum.elim (fun _ => (1 : ℂ)) 0 : Fin 1 ⊕ Fin 1 → ℂ) (Sum.inr j) = 0 :=
  ⟨perp_eig_zero _, by simp, by simp⟩

/-- Theorem 5 at `λ = 0` is right on this example: `τ₊(1, 0) = e₀` has norm `1 = √(1 − 0²)`. -/
theorem perp_norm :
    ‖tauPlus vPerp wPerp 0 (Sum.elim (fun _ => (1 : ℂ)) 0)‖ = Real.sqrt (1 - 0 ^ 2) := by
  have h : tauPlus vPerp wPerp 0 (Sum.elim (fun _ => (1 : ℂ)) 0) = e0 := by
    simp [tauPlus, tildeA, tildeB, Fintype.linearCombination_apply, Fintype.sum_sum_type, vPerp]
  rw [h, norm_eq_one_of_inner inner_e00]
  simp

end Perp

/-! ## 4. An angle `θ = π/4` -/

section Angle

/-- `s = 1/√2`. -/
def sAng : ℝ := (Real.sqrt 2)⁻¹

lemma sAng_sq : sAng ^ 2 = 1 / 2 := by
  rw [sAng, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

lemma sAng_pos : 0 < sAng := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))

lemma sAng_mul : (sAng : ℂ) * (sAng : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← sq, sAng_sq]; push_cast; ring

lemma sqrt_sAng : Real.sqrt (1 - sAng ^ 2) = sAng := by
  rw [sAng_sq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← sAng_sq, Real.sqrt_sq sAng_pos.le]

/-- `w = (e₀ + e₁)/√2`. -/
def wDiag : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(sAng : ℂ), sAng]

lemma inner_e0_wDiag : ⟪e0, wDiag⟫_ℂ = (sAng : ℂ) := by rw [inner_two]; simp [e0, wDiag]

lemma inner_wDiag_e0 : ⟪wDiag, e0⟫_ℂ = (sAng : ℂ) := by rw [inner_two]; simp [e0, wDiag]

lemma inner_wDiag_self : ⟪wDiag, wDiag⟫_ℂ = 1 := by
  simp only [inner_two, wDiag, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, Complex.conj_ofReal]
  linear_combination 2 * sAng_mul

lemma norm_wDiag : ‖wDiag‖ = 1 := norm_eq_one_of_inner inner_wDiag_self

/-- `v = e₀`. -/
abbrev vAng : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => e0
/-- `w = (e₀ + e₁)/√2`. -/
abbrev wAng : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ => wDiag

theorem angle_orthonormal : Orthonormal ℂ vAng ∧ Orthonormal ℂ wAng :=
  ⟨orthonormal_one inner_e00, orthonormal_one inner_wDiag_self⟩

/-- The block's discriminant is `X = (1/√2)`. -/
theorem angle_discrBlock : discrBlock vAng wAng = Matrix.of fun _ _ => (sAng : ℂ) := by
  ext i j
  simp only [discrBlock, Matrix.of_apply, vAng, wAng]
  exact inner_e0_wDiag

/-- `(1, 1) ∈ S_{1/√2}`. -/
theorem angle_eig : (fun _ => (1 : ℂ)) ∈ eigM vAng wAng (sAng : ℂ) := by
  rw [eigM, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, discr_mulVec]
  funext k
  rcases k with k | k <;> fin_cases k <;>
    simp [Fintype.sum_sum_type, vAng, wAng, norm_e0, norm_wDiag, inner_e0_wDiag, inner_wDiag_e0]

/-- `τ₊(1, 1) = e₀ − λw + i√(1 − λ²) w` at `λ = 1/√2`: the vector `((1 + i)/2, −(1 − i)/2)`. -/
theorem angle_tau :
    tauPlus vAng wAng sAng (fun _ => 1) =
      WithLp.toLp 2 ![(1 + Complex.I) / 2, -(1 - Complex.I) / 2] := by
  simp only [tauPlus, tildeA, tildeB, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Fintype.linearCombination_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Fin.sum_univ_one, one_smul, Pi.zero_apply, add_zero, zero_add, sqrt_sAng,
    vAng, wAng]
  ext i
  fin_cases i
  · simp [e0, wDiag]
    linear_combination (Complex.I - 1) * sAng_mul
  · simp [e0, wDiag]
    linear_combination (Complex.I - 1) * sAng_mul

/-- `μ` on `ℂ²`: `μ(x₀, x₁) = (−x₁, x₀)`, by direct computation. -/
theorem angle_walk (x : EuclideanSpace ℂ (Fin 2)) :
    walkOp vAng wAng x = WithLp.toLp 2 ![-(x 1), x 0] := by
  rw [walkOp_apply]
  simp only [refl_one, inner_two]
  ext i
  fin_cases i
  · simp [e0, wDiag]
    linear_combination (2 * x 0 - 2 * x 1) * sAng_mul
  · simp [e0, wDiag]
    linear_combination (2 * x 0 - 2 * x 1) * sAng_mul

/-- **The orientation check**: `μ τ₊(1, 1) = −i τ₊(1, 1)`, and `τ₊(1, 1) ≠ 0`. -/
theorem angle_eigenvector :
    walkOp vAng wAng (tauPlus vAng wAng sAng (fun _ => 1)) =
        (-Complex.I) • tauPlus vAng wAng sAng (fun _ => 1) ∧
      tauPlus vAng wAng sAng (fun _ => 1) ≠ 0 := by
  rw [angle_tau]
  refine ⟨?_, ?_⟩
  · rw [angle_walk]
    ext i
    fin_cases i
    · simp
      linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    · simp
      linear_combination (1 / 2 : ℂ) * Complex.I_sq
  · intro h
    have h0 := congrArg (fun y : EuclideanSpace ℂ (Fin 2) => y 0) h
    simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, PiLp.zero_apply] at h0
    have h1 := congrArg Complex.re h0
    simp at h1

/-- The printed row-2 eigenvalue at `λ = 1/√2` is `−i = e^{−2i·π/4}`. -/
theorem angle_row2 : eigRow2 sAng = -Complex.I ∧
    Complex.exp (-(2 * (Real.pi / 4) : ℝ) * Complex.I) = -Complex.I := by
  constructor
  · rw [eigRow2, sqrt_sAng]
    linear_combination (2 - 2 * Complex.I) * sAng_mul
  · rw [show (-(2 * (Real.pi / 4) : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℝ) * Complex.I) by
      push_cast; ring]
    rw [Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [Complex.inv_I]

end Angle

/-! ## 5. A two-state chain, by hand -/

section Chain

/-- The uniform distribution on two states. -/
def piU : Fin 2 → ℝ := fun _ => 1 / 2

/-- `P = [[3/4, 1/4], [1/4, 3/4]]`: MARKOV's `family` with `π` uniform and `δ = 1/2`. -/
def Pch : Matrix (Fin 2) (Fin 2) ℝ := MARKOV.Sanity.family piU (1 / 2)

lemma piU_pos : ∀ x, 0 < piU x := fun _ => by norm_num [piU]

lemma piU_sum : ∑ x, piU x = 1 := by
  rw [Fin.sum_univ_two]; norm_num [piU]

lemma Pch_apply (x y : Fin 2) : Pch x y = if x = y then 3 / 4 else 1 / 4 := by
  rw [Pch, MARKOV.Sanity.family_apply]
  split_ifs <;> norm_num [piU]

/-- **The hypotheses of `PhaseGapBound` hold.** -/
theorem chain_hyps :
    Pch ∈ rowStochastic ℝ (Fin 2) ∧ MARKOV.IsErgodic Pch ∧ MARKOV.IsStationary piU Pch ∧
      MARKOV.IsReversible piU Pch ∧ 1 < Fintype.card (Fin 2) :=
  ⟨MARKOV.Sanity.family_stochastic piU_pos piU_sum (by norm_num) (by norm_num),
    MARKOV.Sanity.family_ergodic piU_pos piU_sum (by norm_num) (by norm_num),
    MARKOV.Sanity.family_stationary piU_pos piU_sum _, MARKOV.Sanity.family_reversible _ _,
    by simp⟩

/-- **The discriminant by hand**: `√(p_xy p_yx) = [[3/4, 1/4], [1/4, 3/4]]`. -/
theorem chain_halfDiscr :
    halfDiscr Pch = !![(3 / 4 : ℂ), 1 / 4; 1 / 4, 3 / 4] := by
  have h3 : Real.sqrt (3 / 4 * (3 / 4)) = 3 / 4 := Real.sqrt_mul_self (by norm_num)
  have h1 : Real.sqrt (1 / 4 * (1 / 4)) = 1 / 4 := Real.sqrt_mul_self (by norm_num)
  ext x y
  fin_cases x <;> fin_cases y <;> simp [halfDiscr, Pch_apply, h3, h1]

/-- `1/2` is a singular value of `D`: `D†D (1, −1) = (1/4)(1, −1)`. -/
theorem chain_singular_half : IsSingularValue (halfDiscr Pch) (1 / 2) := by
  refine ⟨by norm_num, ?_⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, -1]) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, chain_halfDiscr]
    funext i
    fin_cases i <;>
    · simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        map_ofNat]
      norm_num
  · intro h
    have := congrFun h 0
    simp at this

/-- `π/3` is in the set that defines `Δ(P)`, so `Δ(P) ≤ 2π/3`. -/
theorem chain_phaseGap_le : phaseGap Pch ≤ 2 * Real.pi / 3 := by
  have hmem : Real.pi / 3 ∈ {θ : ℝ | θ ∈ Set.Ioc 0 (Real.pi / 2) ∧
      IsSingularValue (halfDiscr Pch) (Real.cos θ)} := by
    refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.cos_pi_div_three]
    exact chain_singular_half
  have hle := csInf_le ⟨0, fun θ hθ => hθ.1.1.le⟩ hmem
  rw [phaseGap]
  linarith

/-- `δ ≥ 1/2`, so the bound `2√δ ≥ √2` is not trivial, and it does not contradict
`Δ(P) ≤ 2π/3`. -/
theorem chain_gap : 1 / 2 ≤ MARKOV.eigGap Pch ∧ 2 * Real.sqrt (1 / 2) ≤ 2 * Real.pi / 3 := by
  refine ⟨?_, ?_⟩
  · have := MARKOV.Sanity.lam_family_le (π := piU) (δ := 1 / 2) piU_sum (by norm_num)
    rw [MARKOV.eigGap, Pch]
    linarith
  · have h1 : Real.sqrt (1 / 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; norm_num
    linarith [Real.pi_gt_three]

end Chain

end

end QCertBench.SZEGEDYSPEC
