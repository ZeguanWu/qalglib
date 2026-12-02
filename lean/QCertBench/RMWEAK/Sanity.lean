import QCertBench.RMWEAK.Basic

/-!
# RMWEAK: sanity checks

The hypotheses of the statement can hold together, for every parameter range the block covers.

* `setting_pinch`: for **any** unit vectors `ψ_0, …, ψ_q`, any angles with the block's
  properties, any `ε` with `∑ sin² α_j ≤ ε < 1` and any `0 ≤ ε' < 1`, the exact measurements
  ("pinchings") `R_j(ρ) = |ψ_j⟩⟨ψ_j| ρ |ψ_j⟩⟨ψ_j| + P_j^⊥ ρ P_j^⊥` on the set of all density
  operators satisfy `Setting`. So the map hypotheses restrict nothing about the vectors, the
  angles or the parameters.
* `setting_const`: for every `q`, every `0 ≤ ε < 1` and every `0 ≤ ε' < 1` (constant vectors).
* `setting_rot`: one step through any angle `θ ∈ [0, π/2]` with `sin² θ ≤ ε < 1`.
* `pop_rot`: in that one-step instance `Pr(1) = cos² θ = 1 − sin² θ`, so with `ε = sin² θ` and
  `ε' = 0` the fidelity bound (ii), `Pr(1) ≥ 1 − ε`, holds with equality: the claim is not a
  trivial bound.
* `angle_hyps_const`, `angle_hyps_rot`: the hypotheses of `AngleBound` hold for the constant path
  on every `[a, b]`, and for the rotation `s ↦ cos s |0⟩ + sin s |1⟩` on `[0, θ]` with `α = θ`,
  every `θ ∈ [0, π/2]`.
-/

namespace QCertBench.RMWEAK.Sanity

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.RMWEAK
open scoped InnerProductSpace ComplexOrder

noncomputable section

section Pinch

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact measurement of `u` (pinching): `ρ ↦ |u⟩⟨u| ρ |u⟩⟨u| + P^⊥ ρ P^⊥`. -/
def pinch (u : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ketbra u * ρ * ketbra u + perp u * ρ * perp u

lemma isDensity_pinch {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensity ρ) : IsDensity (pinch u ρ) := by
  refine ⟨?_, ?_⟩
  · have h1 := hρ.1.mul_mul_conjTranspose_same (ketbra u)
    have h2 := hρ.1.mul_mul_conjTranspose_same (perp u)
    rw [ketbra_conjTranspose] at h1
    rw [perp_conjTranspose] at h2
    exact h1.add h2
  · rw [pinch, trace_add, trace_mul_cycle, trace_mul_cycle (perp u), ketbra_mul_self_of_unit hu,
      perp_mul_self hu, ← trace_add, ← Matrix.add_mul, ketbra_add_perp, Matrix.one_mul, hρ.2]

lemma app_pinch_self {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (ρ : Matrix ι ι ℂ) :
    app (pinch u ρ) u = ⟪u, app ρ u⟫_ℂ • u := by
  rw [pinch, app_add_left, app_mul, app_mul, app_ketbra_self hu, app_mul, app_mul,
    app_perp_self hu, app_zero, app_zero, add_zero, app_ketbra]

lemma inner_pinch {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (ρ : Matrix ι ι ℂ) :
    ⟪u, app (pinch u ρ) u⟫_ℂ = ⟪u, app ρ u⟫_ℂ := by
  rw [app_pinch_self hu, inner_smul_right, inner_self_of_unit hu, mul_one]

lemma coh_pinch {u : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (ρ : Matrix ι ι ℂ) :
    coh u (pinch u ρ) = 0 := by
  rw [coh, app_pinch_self hu, app_smul, app_perp_self hu, smul_zero, norm_zero]

/-- **The hypotheses hold for every choice of vectors, angles and parameters**, with the exact
measurements `R_j = pinch ψ_j` on the set of all density operators. -/
theorem setting_pinch {q : ℕ} {ψ : ℕ → EuclideanSpace ℂ ι} {α : ℕ → ℝ} {ε ε' : ℝ}
    (hunit : ∀ j ≤ q, ‖ψ j‖ = 1)
    (hangle : ∀ j, 1 ≤ j → j ≤ q →
      0 ≤ α j ∧ α j ≤ Real.pi / 2 ∧ Real.cos (α j) = ‖⟪ψ (j - 1), ψ j⟫_ℂ‖)
    (hfactor : 0 ≤ ε' ∧ ε' < 1)
    (hsmall : ∑ j ∈ Finset.Icc 1 q, Real.sin (α j) ^ 2 ≤ ε ∧ ε < 1) :
    Setting q ψ α ε ε' {ρ | IsDensity ρ} (fun j => pinch (ψ j)) where
  unit := hunit
  angle := hangle
  factor := hfactor
  small := hsmall
  density := fun _ h => h
  start := isDensity_ketbra (hunit 0 (Nat.zero_le q))
  maps := fun j _ hj _ hρ => isDensity_pinch (hunit j hj) hρ
  population := fun j _ hj ρ _ => inner_pinch (hunit j hj) ρ
  contraction := fun j _ hj ρ _ => by
    rw [coh_pinch (hunit j hj)]
    exact mul_nonneg hfactor.1 (norm_nonneg _)

end Pinch

/-! ## Two-dimensional instances -/

/-- `|0⟩` in `ℂ²`. -/
def e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

/-- `|1⟩` in `ℂ²`. -/
def e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

/-- `cos θ |0⟩ + sin θ |1⟩`. -/
def rot (θ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (Real.cos θ : ℂ) • e0 + (Real.sin θ : ℂ) • e1

/-- Its derivative `−sin θ |0⟩ + cos θ |1⟩`. -/
def rot' (θ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  ((-Real.sin θ : ℝ) : ℂ) • e0 + (Real.cos θ : ℂ) • e1

lemma rot_apply_zero (θ : ℝ) : rot θ 0 = Real.cos θ := by
  simp [rot, e0, e1]

lemma rot_apply_one (θ : ℝ) : rot θ 1 = Real.sin θ := by
  simp [rot, e0, e1]

lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

lemma norm_rot (θ : ℝ) : ‖rot θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, rot_apply_zero, rot_apply_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq,
    Real.sqrt_one]

lemma inner_e0_rot (θ : ℝ) : ⟪e0, rot θ⟫_ℂ = Real.cos θ := by
  rw [e0, EuclideanSpace.inner_single_left, rot_apply_zero]
  simp

lemma rot_zero : rot 0 = e0 := by
  simp [rot]

lemma cos_eq_norm_inner {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    Real.cos θ = ‖⟪e0, rot θ⟫_ℂ‖ := by
  rw [inner_e0_rot, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩)]

/-- **Every `q`, `ε ∈ [0, 1)`, `ε' ∈ [0, 1)`**: constant vectors `ψ_j = |0⟩`, `α_j = 0`. -/
theorem setting_const (q : ℕ) {ε ε' : ℝ} (hε : 0 ≤ ε ∧ ε < 1) (hε' : 0 ≤ ε' ∧ ε' < 1) :
    Setting q (fun _ => e0) (fun _ => 0) ε ε' {ρ | IsDensity ρ} (fun _ => pinch e0) := by
  refine setting_pinch (fun _ _ => norm_e0) (fun j _ _ => ⟨le_rfl, by positivity, ?_⟩) hε' ?_
  · rw [Real.cos_zero, inner_self_of_unit norm_e0, norm_one]
  · simpa using hε

/-- The one-step instance: `ψ_0 = |0⟩`, `ψ_1 = cos θ |0⟩ + sin θ |1⟩`. -/
def ψrot (θ : ℝ) : ℕ → EuclideanSpace ℂ (Fin 2) := fun j => if j = 0 then e0 else rot θ

/-- **One step through any angle `θ ∈ [0, π/2]`**, with `sin² θ ≤ ε < 1` and `0 ≤ ε' < 1`. -/
theorem setting_rot {θ ε ε' : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2)
    (hε : Real.sin θ ^ 2 ≤ ε ∧ ε < 1) (hε' : 0 ≤ ε' ∧ ε' < 1) :
    Setting 1 (ψrot θ) (fun _ => θ) ε ε' {ρ | IsDensity ρ} (fun j => pinch (ψrot θ j)) := by
  refine setting_pinch (fun j _ => ?_) (fun j hj hjq => ?_) hε' ?_
  · by_cases hj : j = 0
    · simp [ψrot, hj, norm_e0]
    · simp [ψrot, hj, norm_rot]
  · have hj1 : j = 1 := le_antisymm hjq hj
    subst hj1
    exact ⟨h0, h1, by simpa [ψrot] using cos_eq_norm_inner h0 h1⟩
  · simpa using hε

/-- In the one-step instance, `Pr(1) = cos² θ = 1 − sin² θ`: with `ε = sin² θ` and `ε' = 0` the
fidelity bound (ii) holds with equality. -/
theorem pop_rot (θ : ℝ) :
    pop (ψrot θ 1) (state (fun j => pinch (ψrot θ j)) (ψrot θ 0) 1) = 1 - Real.sin θ ^ 2 := by
  have hψ1 : ψrot θ 1 = rot θ := by simp [ψrot]
  have hψ0 : ψrot θ 0 = e0 := by simp [ψrot]
  have hs : state (fun j => pinch (ψrot θ j)) (ψrot θ 0) 1 =
      pinch (ψrot θ 1) (ketbra (ψrot θ 0)) := rfl
  have h2 : ⟪rot θ, e0⟫_ℂ = Real.cos θ := by
    rw [← inner_conj_symm, inner_e0_rot, Complex.conj_ofReal]
  rw [hs, hψ1, hψ0, pop, inner_pinch (norm_rot θ), app_ketbra, inner_smul_right, h2, inner_e0_rot,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- **The hypotheses of `AngleBound` for the constant path** `ψ(s) = |0⟩` on every `[a, b]`,
with `ψ' = 0` and `α = 0`. -/
theorem angle_hyps_const {a b : ℝ} (hab : a ≤ b) :
    a ≤ b ∧ (∀ s ∈ Set.Icc a b, ‖(fun _ : ℝ => e0) s‖ = 1) ∧
      ContinuousOn (fun _ : ℝ => e0) (Set.Icc a b) ∧
      (∀ s ∈ Set.Ioo a b, HasDerivAt (fun _ : ℝ => e0) ((fun _ : ℝ => (0 : EuclideanSpace ℂ (Fin 2))) s) s) ∧
      ContinuousOn (fun _ : ℝ => (0 : EuclideanSpace ℂ (Fin 2))) (Set.Icc a b) ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ Real.pi / 2 ∧ Real.cos 0 = ‖⟪e0, e0⟫_ℂ‖ :=
  ⟨hab, fun _ _ => norm_e0, continuousOn_const, fun s _ => hasDerivAt_const s e0,
    continuousOn_const, le_rfl, by positivity,
    by rw [Real.cos_zero, inner_self_of_unit norm_e0, norm_one]⟩

lemma hasDerivAt_rot (s : ℝ) : HasDerivAt rot (rot' s) s := by
  have h1 := ((Real.hasDerivAt_cos s).ofReal_comp).smul_const e0
  have h2 := ((Real.hasDerivAt_sin s).ofReal_comp).smul_const e1
  exact h1.add h2

lemma continuous_rot : Continuous rot := by
  unfold rot
  fun_prop

lemma continuous_rot' : Continuous rot' := by
  unfold rot'
  fun_prop

/-- **The hypotheses of `AngleBound` for a rotation through any angle**: the path
`s ↦ cos s |0⟩ + sin s |1⟩` on `[0, θ]`, with `α = θ ∈ [0, π/2]`. -/
theorem angle_hyps_rot {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    0 ≤ θ ∧ (∀ s ∈ Set.Icc 0 θ, ‖rot s‖ = 1) ∧ ContinuousOn rot (Set.Icc 0 θ) ∧
      (∀ s ∈ Set.Ioo 0 θ, HasDerivAt rot (rot' s) s) ∧ ContinuousOn rot' (Set.Icc 0 θ) ∧
      0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧ Real.cos θ = ‖⟪rot 0, rot θ⟫_ℂ‖ :=
  ⟨h0, fun s _ => norm_rot s, continuous_rot.continuousOn, fun s _ => hasDerivAt_rot s,
    continuous_rot'.continuousOn, h0, h1, by rw [rot_zero]; exact cos_eq_norm_inner h0 h1⟩

end

end QCertBench.RMWEAK.Sanity
