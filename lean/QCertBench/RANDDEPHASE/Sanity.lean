import QCertBench.RANDDEPHASE.Basic

/-!
# RANDDEPHASE: the hypotheses can hold together (sanity)

`AGENTS.md` §3 step 2 item 3. Every claim of `Statement` has hypotheses that some data satisfy:
* (D), (a), (b), (d): any `τ > 0`, any `Δ > 0`, and a Hermitian `H` with a unit eigenvector exist
  (`dephasing_hyps`).
* (c): all hypotheses at once, in a miniature of SSO19's second algorithm (issue SSO-3): on `ℂ³`,
  `H = diag(0, 0, 1)` has a doubly degenerate zero eigenvalue; on the range of `Q = diag(1, 0, 1)`
  it is simple with gap `1`. The state `ρ = |φ⟩⟨φ|`, `φ = (e₀ + e₂)/√2`, is supported in the range
  of `Q` and has coherence `‖P^⊥_ψ ρ ψ‖ = 1/2 ≠ 0` with `ψ = e₀`, so the conclusion of (c) is not
  `0 ≤ 0` (`coherence_hyps`). The admissible `ε'` here is `1`, from `|Φ_τ| ≤ 1`
  (`norm_uniformCharFun_le_one`); (d) gives `1/π`.
* Issue SSO-12: for the uniform time on `[0, 2π/Δ]`, `Φ(Δ) = 0` while `|Φ(3Δ/2)| = 2/(3π)`, so the
  value at one point (CXS14 Eq. (15)) does not bound the coherence factor; the supremum does
  (`sso12_point_value`, `sso12_other_value`).
-/

namespace QCertBench.RANDDEPHASE.Sanity

open Matrix QCertBench.DENSITY QCertBench.SCHROD
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-- The hypotheses of (D), (a), (b) and (d): `H = 0` on `ℂ²` is Hermitian, `e₀` is a unit eigenvector
with eigenvalue `0`, `|e₀⟩⟨e₀|` is a density operator, and every `τ > 0` and `Δ > 0` is allowed. -/
theorem dephasing_hyps (τ Δ : ℝ) (hτ : 0 < τ) (hΔ : 0 < Δ) :
    (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian ∧ 0 < τ ∧ 0 < Δ ∧
      ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))‖ = 1 ∧
      mv (0 : Matrix (Fin 2) (Fin 2) ℂ) (EuclideanSpace.single 0 1) =
        ((0 : ℝ) : ℂ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2)) ∧
      IsDensity (ketbra (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2))) := by
  refine ⟨isHermitian_zero, hτ, hΔ, by simp, by simp, isDensity_ketbra (by simp)⟩

/-! ## The miniature of SSO19's second algorithm -/

/-- `H = diag(0, 0, 1)`. -/
def H3 : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![0, 0, 1]

/-- `Q = diag(1, 0, 1)`, the projector onto `{e₁}^⊥`. -/
def Q3 : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 0, 1]

/-- `ψ = e₀`. -/
def ψ3 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1

/-- `φ = (e₀ + e₂)/√2`. -/
def φ3 : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![((√2 : ℝ) : ℂ)⁻¹, 0, ((√2 : ℝ) : ℂ)⁻¹]

lemma mv_diagonal (d : Fin 3 → ℂ) (x : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    mv (diagonal d) x i = d i * x i := by
  rw [mv_apply]
  simp [diagonal_apply]

lemma sqrt_two_inv_sq : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

lemma norm_φ3 : ‖φ3‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [φ3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, norm_zero, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- All hypotheses of (c) hold at once, and the coherence `‖P^⊥_ψ ρ ψ‖` is `1/2`, not `0`. -/
theorem coherence_hyps :
    H3.IsHermitian ∧ ‖ψ3‖ = 1 ∧ mv H3 ψ3 = ((0 : ℝ) : ℂ) • ψ3 ∧
    Q3.IsHermitian ∧ Q3 * Q3 = Q3 ∧ Q3 * H3 = H3 * Q3 ∧ mv Q3 ψ3 = ψ3 ∧
    (∀ (E' : ℝ) (φ : EuclideanSpace ℂ (Fin 3)), φ ≠ 0 → mv H3 φ = (E' : ℂ) • φ →
      mv Q3 φ = φ → ⟪ψ3, φ⟫_ℂ = 0 → (1 : ℝ) ≤ |E' - 0|) ∧
    (∀ ω : ℝ, (1 : ℝ) ≤ |ω| → ‖uniformCharFun (2 * Real.pi) ω‖ ≤ 1) ∧
    IsDensity (ketbra φ3) ∧ Q3 * ketbra φ3 * Q3 = ketbra φ3 ∧
    ‖mv (1 - ketbra ψ3) (mv (ketbra φ3) ψ3)‖ = 1 / 2 := by
  refine ⟨?_, by simp [ψ3], ?_, ?_, ?_, ?_, ?_, ?_, fun ω _ =>
    norm_uniformCharFun_le_one (by positivity) ω, isDensity_ketbra norm_φ3, ?_, ?_⟩
  · rw [H3, IsHermitian, diagonal_conjTranspose]
    congr 1
    ext i
    fin_cases i <;> simp
  · ext i
    rw [H3, mv_diagonal]
    fin_cases i <;> simp [ψ3]
  · rw [Q3, IsHermitian, diagonal_conjTranspose]
    congr 1
    ext i
    fin_cases i <;> simp
  · rw [Q3, diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp
  · rw [Q3, H3, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp
  · ext i
    rw [Q3, mv_diagonal]
    fin_cases i <;> simp [ψ3]
  · intro E' φ hφ hH hQ hψ
    have h1 : φ 1 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℂ (Fin 3) => x 1) hQ
      simpa [mv_diagonal, Q3] using this.symm
    have h0 : φ 0 = 0 := by
      simpa [ψ3, EuclideanSpace.inner_single_left] using hψ
    have h2 : φ 2 ≠ 0 := by
      intro h2
      apply hφ
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    have hE : (E' : ℂ) = 1 := by
      have := congrArg (fun x : EuclideanSpace ℂ (Fin 3) => x 2) hH
      simp only [mv_diagonal, H3, PiLp.smul_apply, smul_eq_mul] at this
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul] at this
      exact (mul_right_cancel₀ h2 (by simpa using this.symm))
    have : E' = 1 := by exact_mod_cast hE
    rw [this]
    norm_num
  · rw [ketbra_eq_vecMulVec, mul_vecMulVec, vecMulVec_mul]
    congr 1
    · ext i
      fin_cases i <;> simp [Q3, φ3, mulVec, dotProduct, diagonal_apply]
    · ext i
      fin_cases i <;> simp [Q3, φ3, vecMul, dotProduct, diagonal_apply]
  · have hv : mv (1 - ketbra ψ3) (mv (ketbra φ3) ψ3) =
        (1 / 2 : ℂ) • (EuclideanSpace.single 2 1 : EuclideanSpace ℂ (Fin 3)) := by
      ext i
      rw [mv_apply]
      simp only [Fin.sum_univ_three, mv_apply]
      fin_cases i <;>
        simp [ketbra_apply, ψ3, φ3, one_apply, sqrt_two_inv_sq]
    rw [hv, norm_smul]
    simp

/-! ## Issue SSO-12: the value at one point does not bound the coherence factor -/

/-- For the uniform time on `[0, 2π/Δ]`, `Φ(Δ) = 0`: CXS14 Eq. (15)'s `ε'` at the gap would claim an
exact measurement. -/
theorem sso12_point_value {Δ : ℝ} (hΔ : 0 < Δ) : uniformCharFun (2 * Real.pi / Δ) Δ = 0 := by
  have hΔ' : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  rw [uniformCharFun_eq (by positivity) hΔ.ne']
  have : Complex.I * (Δ : ℂ) * ((2 * Real.pi / Δ : ℝ) : ℂ) = (2 * Real.pi : ℝ) * Complex.I := by
    push_cast
    field_simp
  rw [this]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_pi, Real.sin_two_pi]
  simp

/-- …while `|Φ(3Δ/2)| = 2/(3π)`, so the supremum over `|ω| ≥ Δ` is positive. -/
theorem sso12_other_value {Δ : ℝ} (hΔ : 0 < Δ) :
    ‖uniformCharFun (2 * Real.pi / Δ) (3 * Δ / 2)‖ = 2 / (3 * Real.pi) := by
  have hΔ' : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  rw [uniformCharFun_eq (by positivity) (by positivity)]
  have : Complex.I * ((3 * Δ / 2 : ℝ) : ℂ) * ((2 * Real.pi / Δ : ℝ) : ℂ) =
      (3 * Real.pi : ℝ) * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hc : Real.cos (3 * Real.pi) = -1 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  have hs : Real.sin (3 * Real.pi) = 0 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
  rw [hc, hs]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show ((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I - 1 = ((-2 : ℝ) : ℂ) by push_cast; ring,
    norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.pi)]
  norm_num

end

end QCertBench.RANDDEPHASE.Sanity
