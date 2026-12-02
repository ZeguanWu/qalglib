import QCertBench.ROT2.Basic

/-!
# ROT2: sanity checks for the statement

Everything here is proved; nothing here is part of the statement.

1. **The definitions are the textbook formulas.** `reflSub K x = x − 2P_K x`,
   `reflState ψ x = x − 2⟨ψ|x⟩ψ`, `iter K ψ x = −R_ψ(R_K x)` and `|Ψ₁⟩ + |Ψ₀⟩ = |Ψ⟩`
   (`reflSub_apply`, `reflState_apply`, `iter_apply`, `good_add_bad` in `Basic.lean`), and
   `a = ⟨Ψ₁|Ψ₁⟩`. `reflSub K` is Mathlib's `Kᗮ.reflection` (Mathlib's sign convention is
   `2P − I`), and for a unit vector `g`, `reflSub (𝕜 ∙ g) = reflState g`, so the block's
   `R_g = I − 2|g⟩⟨g|` is the case `K = span{g}`.
2. **The two forms describe one setting.** Under the hypotheses of `Rotation`, `‖ψ‖ = 1`,
   `|Ψ₁⟩ = sin θ g`, `|Ψ₀⟩ = cos θ b` and `a = sin² θ`.
3. **The hypotheses can hold, over the source's whole parameter range.** In `𝕜²` with good
   subspace `span{e₀}`: every `a ∈ [0, 1]` is the `a` of a unit state (`Lemma1`); every
   `a ∈ (0, 1)` comes with its angle `θ_a` of Eq. (5) (`Eq8`); and the hypotheses of `Rotation`
   hold with `g = e₀`, `b = e₁` for every real `θ`.
-/

namespace QCertBench.ROT2

open scoped InnerProductSpace

noncomputable section

section Definitions

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- `I − 2P_K` is Mathlib's reflection in `Kᗮ` (Mathlib's `reflection L` is `2P_L − I`). -/
theorem reflSub_eq_reflection (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (x : E) :
    reflSub K x = Kᗮ.reflection x := by
  rw [reflSub_apply, Submodule.reflection_orthogonal_apply, Submodule.reflection_apply,
    two_smul, two_nsmul]
  abel

/-- For a unit vector `g`, the reflection about the line `span{g}` is `I − 2|g⟩⟨g|`. -/
theorem reflSub_span_singleton (g : E) (hg : ‖g‖ = 1) (x : E) :
    reflSub (𝕜 ∙ g) x = reflState (𝕜 := 𝕜) g x := by
  rw [reflSub_apply, reflState_apply, Submodule.starProjection_singleton 𝕜 x, hg]
  simp

theorem succProb_eq_inner (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (ψ : E) :
    (succProb K ψ : 𝕜) = ⟪good K ψ, good K ψ⟫_𝕜 := by
  rw [inner_self_eq_norm_sq_to_K, succProb]
  push_cast
  rfl

end Definitions

section Forms

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Under the hypotheses of `Rotation`, `ψ` is a unit state with `|Ψ₁⟩ = sin θ g`,
`|Ψ₀⟩ = cos θ b` and `a = sin² θ`: the block form is BHMT's setting in normalized coordinates. -/
theorem rotation_setting (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (g b : E) (θ : ℝ)
    (hg : g ∈ K) (hb : b ∈ Kᗮ) (hg1 : ‖g‖ = 1) (hb1 : ‖b‖ = 1) :
    ‖(Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b‖ = 1 ∧
      good K ((Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b) = (Real.sin θ : 𝕜) • g ∧
      bad K ((Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b) = (Real.cos θ : 𝕜) • b ∧
      succProb K ((Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b) = Real.sin θ ^ 2 := by
  have hPg : K.starProjection g = g := Submodule.starProjection_eq_self_iff.mpr hg
  have hPb : K.starProjection b = 0 := (Submodule.starProjection_apply_eq_zero_iff K).mpr hb
  have hgood : good K ((Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b) = (Real.sin θ : 𝕜) • g := by
    simp [good, hPg, hPb]
  have hinner : ⟪(Real.sin θ : 𝕜) • g, (Real.cos θ : 𝕜) • b⟫_𝕜 = 0 := by
    rw [inner_smul_left, inner_smul_right, (Submodule.mem_orthogonal K b).mp hb g hg]
    simp
  have hsq : ‖(Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b‖ ^ 2 = 1 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner, norm_smul,
      norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, hg1, hb1]
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_abs (Real.sin θ), sq_abs (Real.cos θ)]
  refine ⟨?_, hgood, ?_, ?_⟩
  · have h0 := norm_nonneg ((Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b)
    nlinarith [hsq]
  · have h := good_add_bad K ((Real.sin θ : 𝕜) • g + (Real.cos θ : 𝕜) • b)
    rw [hgood] at h
    exact add_left_cancel h
  · rw [succProb, hgood, norm_smul, RCLike.norm_ofReal, hg1, mul_one, sq_abs]

end Forms

section Instance

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The basis vector `e₀` of `𝕜²`. -/
def e0 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1

/-- The basis vector `e₁` of `𝕜²`. -/
def e1 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1

/-- The good subspace `span{e₀}` of `𝕜²`. -/
def K2 : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := 𝕜 ∙ e0 𝕜

theorem e0_mem : e0 𝕜 ∈ K2 𝕜 := Submodule.mem_span_singleton_self _

theorem e1_mem : e1 𝕜 ∈ (K2 𝕜)ᗮ := by
  rw [K2, Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [e0, e1, EuclideanSpace.inner_single_left]

theorem norm_e0 : ‖e0 𝕜‖ = 1 := by simp [e0]

theorem norm_e1 : ‖e1 𝕜‖ = 1 := by simp [e1]

/-- The angle `θ_a = arcsin √a` satisfies Eq. (5) for every `a ∈ [0, 1]`. -/
theorem angle_spec (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    Real.sin (Real.arcsin (Real.sqrt a)) ^ 2 = a ∧ 0 ≤ Real.arcsin (Real.sqrt a) ∧
      Real.arcsin (Real.sqrt a) ≤ Real.pi / 2 := by
  have hs1 : Real.sqrt a ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  have hs0 : -1 ≤ Real.sqrt a := le_trans (by norm_num) (Real.sqrt_nonneg a)
  refine ⟨?_, Real.arcsin_nonneg.mpr (Real.sqrt_nonneg a), Real.arcsin_le_pi_div_two _⟩
  rw [Real.sin_arcsin hs0 hs1, Real.sq_sqrt h0]

/-- `Lemma1` is not vacuous: every `a ∈ [0, 1]` is the `a` of a unit state. -/
theorem lemma1_hyps (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∃ ψ : EuclideanSpace 𝕜 (Fin 2), ‖ψ‖ = 1 ∧ succProb (K2 𝕜) ψ = a := by
  obtain ⟨hθ, -, -⟩ := angle_spec a h0 h1
  obtain ⟨hn, -, -, hp⟩ := rotation_setting (K2 𝕜) (e0 𝕜) (e1 𝕜)
    (Real.arcsin (Real.sqrt a)) (e0_mem 𝕜) (e1_mem 𝕜) (norm_e0 𝕜) (norm_e1 𝕜)
  exact ⟨_, hn, hp.trans hθ⟩

/-- `Eq8` is not vacuous: every `a ∈ (0, 1)` occurs, together with its angle `θ_a`. -/
theorem eq8_hyps (a : ℝ) (h0 : 0 < a) (h1 : a < 1) :
    ∃ (ψ : EuclideanSpace 𝕜 (Fin 2)) (θ : ℝ), ‖ψ‖ = 1 ∧ succProb (K2 𝕜) ψ = a ∧
      0 < succProb (K2 𝕜) ψ ∧ succProb (K2 𝕜) ψ < 1 ∧
      Real.sin θ ^ 2 = succProb (K2 𝕜) ψ ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 2 := by
  obtain ⟨hθ, hθ0, hθ1⟩ := angle_spec a h0.le h1.le
  obtain ⟨hn, -, -, hp⟩ := rotation_setting (K2 𝕜) (e0 𝕜) (e1 𝕜)
    (Real.arcsin (Real.sqrt a)) (e0_mem 𝕜) (e1_mem 𝕜) (norm_e0 𝕜) (norm_e1 𝕜)
  have ha := hp.trans hθ
  exact ⟨_, Real.arcsin (Real.sqrt a), hn, ha, by rw [ha]; exact h0, by rw [ha]; exact h1,
    hθ.trans ha.symm, hθ0, hθ1⟩

/-- `Rotation` is not vacuous: its hypotheses hold with `g = e₀`, `b = e₁` for every `θ`. -/
theorem rotation_hyps (θ : ℝ) :
    ∃ ψ : EuclideanSpace 𝕜 (Fin 2), e0 𝕜 ∈ K2 𝕜 ∧ e1 𝕜 ∈ (K2 𝕜)ᗮ ∧ ‖e0 𝕜‖ = 1 ∧
      ‖e1 𝕜‖ = 1 ∧ ψ = (Real.sin θ : 𝕜) • e0 𝕜 + (Real.cos θ : 𝕜) • e1 𝕜 :=
  ⟨_, e0_mem 𝕜, e1_mem 𝕜, norm_e0 𝕜, norm_e1 𝕜, rfl⟩

end Instance

end

end QCertBench.ROT2
