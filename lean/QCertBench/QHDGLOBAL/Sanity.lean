import QCertBench.QHDGLOBAL.Statement

/-!
# QHDGLOBAL: sanity checks

Non-vacuity checks for `Statement.lean`; nothing here is used by the proof.

The model is the harmonic oscillator in its number basis: `E` is the span of the unit vectors
`|n⟩` of `ℓ²(ℕ)` (the finitely supported sequences), `â₊|n⟩ = √(n+1)|n+1⟩`, `â₋|n⟩ = √n|n−1⟩`, and, for
given `ħ, ω > 0`, `x̂ = √(ħ/2ω)(â₊ + â₋)` and `p̂ = i√(ħω/2)(â₊ − â₋)` (LHLW23 (B.47)). Then
* (B.45) recovers `â₊`, `â₋` from `x̂`, `p̂` (`ladderUp_model`, `ladderDown_model`), the ladder facts
  hold (`ladderFacts_model`), and `x̂` is symmetric (`isSymm_model`);
* the quadratic objective `f(x) = κx²/2` gives `F = e^{−χ}V̂` exactly, so the hypotheses of `EqB41` hold
  together with `N = 1` (`eqB41_hyps`);
* the hypotheses of `EqB29to31` hold with a constant unit vector (`eqB29to31_hyps`), and those of
  `LimitB41` with `φ_t = −t`, `χ_t = 0` (`limitB41_hyps`).
-/

namespace QCertBench.QHDGLOBAL.Sanity

open Complex Finset Filter QCertBench.QHDGLOBAL
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-- `ℓ²(ℕ)`. -/
abbrev L2 := lp (fun _ : ℕ => ℂ) 2

/-- The unit vector `|n⟩`. -/
def unit (n : ℕ) : L2 := lp.single 2 n (1 : ℂ)

theorem inner_unit (i j : ℕ) : ⟪unit i, unit j⟫_ℂ = if i = j then 1 else 0 := by
  rw [unit, lp.inner_single_left, unit, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem orthonormal_unit : Orthonormal ℂ unit :=
  orthonormal_iff_ite.mpr inner_unit

/-- The finitely supported sequences: the span of the `|n⟩`. -/
abbrev Fin0 := Submodule.span ℂ (Set.range unit)

/-- The number basis of `Fin0`. -/
def basis : Module.Basis ℕ ℂ Fin0 := Module.Basis.span orthonormal_unit.linearIndependent

theorem basis_coe (n : ℕ) : (basis n : L2) = unit n := by
  rw [basis, Module.Basis.span_apply]

theorem inner_basis (i j : ℕ) : ⟪basis i, basis j⟫_ℂ = if i = j then 1 else 0 := by
  rw [Submodule.coe_inner, basis_coe, basis_coe, inner_unit]

theorem orthonormal_basis : Orthonormal ℂ basis :=
  orthonormal_iff_ite.mpr inner_basis

/-- `â₊|n⟩ = √(n+1)|n+1⟩`. -/
def up : Module.End ℂ Fin0 :=
  basis.constr ℂ fun n => ((Real.sqrt (n + 1) : ℝ) : ℂ) • basis (n + 1)

/-- `â₋|n⟩ = √n|n−1⟩` (`â₋|0⟩ = 0`). -/
def down : Module.End ℂ Fin0 :=
  basis.constr ℂ fun n => ((Real.sqrt n : ℝ) : ℂ) • basis (n - 1)

theorem up_basis (n : ℕ) : up (basis n) = ((Real.sqrt (n + 1) : ℝ) : ℂ) • basis (n + 1) := by
  rw [up, Module.Basis.constr_basis]

theorem down_basis (n : ℕ) : down (basis n) = ((Real.sqrt n : ℝ) : ℂ) • basis (n - 1) := by
  rw [down, Module.Basis.constr_basis]

/-- `x̂ = √(ħ/2ω)(â₊ + â₋)` (B.47). -/
def xOp (ħ ω : ℝ) : Module.End ℂ Fin0 :=
  ((Real.sqrt (ħ / (2 * ω)) : ℝ) : ℂ) • (up + down)

/-- `p̂ = i√(ħω/2)(â₊ − â₋)` (B.47). -/
def pOp (ħ ω : ℝ) : Module.End ℂ Fin0 :=
  (I * ((Real.sqrt (ħ * ω / 2) : ℝ) : ℂ)) • (up - down)

theorem sqrt_facts {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) :
    Real.sqrt (2 * ħ * ω) = 2 * Real.sqrt (ħ * ω / 2) ∧
      ω * Real.sqrt (ħ / (2 * ω)) = Real.sqrt (ħ * ω / 2) ∧ 0 < Real.sqrt (ħ * ω / 2) := by
  refine ⟨?_, ?_, Real.sqrt_pos.mpr (by positivity)⟩
  · rw [show 2 * ħ * ω = 2 ^ 2 * (ħ * ω / 2) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  · rw [show ħ * ω / 2 = ω ^ 2 * (ħ / (2 * ω)) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hω.le]

theorem neg_I_smul_pOp (ħ ω : ℝ) :
    -(I • pOp ħ ω) = ((Real.sqrt (ħ * ω / 2) : ℝ) : ℂ) • (up - down) := by
  rw [pOp, smul_smul, ← mul_assoc, I_mul_I]
  module

theorem I_smul_pOp (ħ ω : ℝ) :
    I • pOp ħ ω = -(((Real.sqrt (ħ * ω / 2) : ℝ) : ℂ) • (up - down)) := by
  rw [pOp, smul_smul, ← mul_assoc, I_mul_I]
  module

theorem omega_smul_xOp {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) :
    (ω : ℂ) • xOp ħ ω = ((Real.sqrt (ħ * ω / 2) : ℝ) : ℂ) • (up + down) := by
  obtain ⟨-, h2, -⟩ := sqrt_facts hħ hω
  rw [xOp, smul_smul, ← h2]
  push_cast; rfl

theorem half_coeff {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) :
    (((Real.sqrt (2 * ħ * ω))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (ħ * ω / 2) : ℝ) : ℂ) = 1 / 2 := by
  obtain ⟨h1, -, h3⟩ := sqrt_facts hħ hω
  have hs : ((Real.sqrt (ħ * ω / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  rw [h1]
  push_cast
  field_simp

theorem ladderUp_model {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) :
    ladderUp (xOp ħ ω) (pOp ħ ω) ħ ω = up := by
  rw [ladderUp, neg_I_smul_pOp, omega_smul_xOp hħ hω, smul_add, smul_smul, smul_smul,
    half_coeff hħ hω]
  module

theorem ladderDown_model {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) :
    ladderDown (xOp ħ ω) (pOp ħ ω) ħ ω = down := by
  rw [ladderDown, I_smul_pOp, omega_smul_xOp hħ hω, smul_add, smul_neg, smul_smul, smul_smul,
    half_coeff hħ hω]
  module

theorem ladderFacts_model {ħ ω : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) :
    LadderFacts (xOp ħ ω) (pOp ħ ω) ħ ω basis := by
  refine ⟨fun n => ⟨((Real.sqrt (n + 1) : ℝ) : ℂ), ?_⟩, fun n => ⟨((Real.sqrt (n + 1) : ℝ) : ℂ), ?_⟩,
    ?_, fun n => ?_, fun n => ?_⟩
  · rw [ladderUp_model hħ hω, up_basis]
  · rw [ladderDown_model hħ hω, down_basis, Nat.add_sub_cancel]; push_cast; rfl
  · rw [ladderDown_model hħ hω, down_basis]; simp
  · rw [ladderUp_model hħ hω, ladderDown_model hħ hω, down_basis, map_smul, up_basis, smul_smul]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel]
      push_cast
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
  · rw [ladderUp_model hħ hω, ladderDown_model hħ hω, up_basis, map_smul, down_basis, smul_smul,
      Nat.add_sub_cancel]
    push_cast
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl

theorem inner_up_basis (i j : ℕ) : ⟪up (basis i), basis j⟫_ℂ = ⟪basis i, down (basis j)⟫_ℂ := by
  rw [up_basis, down_basis, Submodule.coe_inner, Submodule.coe_inner]
  simp only [Submodule.coe_smul, basis_coe, inner_smul_left, inner_smul_right, inner_unit,
    Complex.conj_ofReal]
  rcases j with _ | j
  · simp
  · simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff]
    by_cases h : i = j
    · subst h; push_cast; ring
    · simp [h]

theorem inner_down_basis (i j : ℕ) : ⟪down (basis i), basis j⟫_ℂ = ⟪basis i, up (basis j)⟫_ℂ := by
  rw [up_basis, down_basis, Submodule.coe_inner, Submodule.coe_inner]
  simp only [Submodule.coe_smul, basis_coe, inner_smul_left, inner_smul_right, inner_unit,
    Complex.conj_ofReal]
  rcases i with _ | i
  · simp
  · simp only [Nat.add_sub_cancel, Nat.add_right_cancel_iff]
    by_cases h : i = j
    · subst h; push_cast; ring
    · simp [h]

/-- A sesquilinear identity checked on the basis holds everywhere. -/
theorem inner_adjoint_of_basis (A B : Module.End ℂ Fin0)
    (h : ∀ i j, ⟪A (basis i), basis j⟫_ℂ = ⟪basis i, B (basis j)⟫_ℂ) (u w : Fin0) :
    ⟪A u, w⟫_ℂ = ⟪u, B w⟫_ℂ := by
  have := LinearMap.ext_basis (B := (innerₛₗ ℂ).comp A) (B' := (innerₛₗ ℂ).compl₂ B) basis basis
    (fun i j => by simpa using h i j)
  simpa using congrArg (fun T => T u w) this

theorem isSymm_model (ħ ω : ℝ) : IsSymm (xOp ħ ω) := by
  intro u w
  have hup := inner_adjoint_of_basis up down inner_up_basis
  have hdown := inner_adjoint_of_basis down up inner_down_basis
  simp only [xOp, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, Complex.conj_ofReal, hup, hdown]
  ring

/-- The quadratic objective `f(x) = κx²/2`: `e^{−χ}V̂ = (κ/2)x̂²` for `ω = √(e^{χ}κ)`. -/
theorem quadratic_model (χ κ : ℝ) (hκ : 0 < κ) (ħ : ℝ) :
    (Real.exp (-χ) : ℂ) • potential (xOp ħ (omegaOf χ κ)) (omegaOf χ κ) =
      ((κ / 2 : ℝ) : ℂ) • (xOp ħ (omegaOf χ κ) * xOp ħ (omegaOf χ κ)) := by
  rw [potential, smul_smul, omegaOf, Real.sq_sqrt (by positivity)]
  congr 1
  push_cast
  rw [← mul_div_assoc, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- The hypotheses of `EqB41` hold together: the oscillator model, `N = 1`, `Ψ = |0⟩`, and
`F = e^{−χ}V̂`, the quadratic objective. -/
theorem eqB41_hyps (φ χ κ : ℝ) (hκ : 0 < κ) :
    let x := xOp (hbarOf φ) (omegaOf χ κ)
    let p := pOp (hbarOf φ) (omegaOf χ κ)
    let F := (Real.exp (-χ) : ℂ) • potential x (omegaOf χ κ)
    0 < κ ∧ Orthonormal ℂ basis ∧ LadderFacts x p (hbarOf φ) (omegaOf χ κ) basis ∧ IsSymm x ∧
      Orthonormal ℂ basis ∧ ‖superpos 1 (fun _ => 1) basis‖ = 1 ∧
      (∀ m < 1, ∀ n < 1, ⟪basis m, F (basis n)⟫_ℂ =
        (Real.exp (-χ) : ℂ) * ⟪basis m, potential x (omegaOf χ κ) (basis n)⟫_ℂ) := by
  have hħ : 0 < hbarOf φ := Real.exp_pos _
  have hω : 0 < omegaOf χ κ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨hκ, orthonormal_basis, ladderFacts_model hħ hω, isSymm_model _ _, orthonormal_basis,
    ?_, fun m _ n _ => ?_⟩
  · simp [superpos, orthonormal_basis.1 0]
  · rw [LinearMap.smul_apply, inner_smul_right]

/-- The hypotheses of `EqB29to31` hold together: a constant unit vector and `c ≡ 1`. -/
theorem eqB29to31_hyps :
    (∀ t : ℝ, 0 ≤ t → ⟪(fun _ : ℝ => basis 0) t, (fun _ : ℝ => basis 0) t⟫_ℂ = 1) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (fun _ : ℝ => basis 0) ((fun _ : ℝ => (0 : Fin0)) t) t) ∧
      ContinuousOn (fun _ : ℝ => (1 : ℂ)) (Set.Ici 0) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt (fun _ : ℝ => (1 : ℂ))
        (-((fun _ : ℝ => (1 : ℂ)) t) * ⟪(fun _ : ℝ => basis 0) t, (fun _ : ℝ => (0 : Fin0)) t⟫_ℂ) t) := by
  refine ⟨fun t _ => by show ⟪basis 0, basis 0⟫_ℂ = 1; rw [inner_basis]; simp,
    fun t _ => hasDerivAt_const _ _, continuousOn_const,
    fun t _ => ?_⟩
  simpa using hasDerivAt_const t (1 : ℂ)

/-- The hypotheses of `LimitB41` hold together: `g ≡ 0`, `φ_t = −t`, `χ_t = 0`. -/
theorem limitB41_hyps :
    (∀ t : ℝ, 0 ≤ t → ‖(fun _ : ℝ => (0 : ℂ)) t‖ ≤
      ((1 : ℕ) : ℝ) ^ 3 / 4 * Real.sqrt (Real.exp ((fun t : ℝ => -t) t - (fun _ : ℝ => (0 : ℝ)) t) * 1)) ∧
      Tendsto (fun t : ℝ => Real.exp ((fun t : ℝ => -t) t - (fun _ : ℝ => (0 : ℝ)) t)) atTop (nhds 0) := by
  refine ⟨fun t _ => by simp, ?_⟩
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero

end

end QCertBench.QHDGLOBAL.Sanity
