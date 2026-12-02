import QCertBench.QMETRO.Statement

/-!
# QMETRO: sanity checks

* The moves can be symmetric: the single move `C = 𝟙` with weight `1` and `a* = a`.
* The Gibbs weights are a probability distribution, for every `β`.
* The detailed balance condition (25) is not trivial: `ρ ↦ |0⟩⟨1| ρ |1⟩⟨0|` violates it for
  `p = (1/2, 1/2)` in the standard basis of `ℂ²`.
* The hypotheses of `ErrorBound` can hold: the replacement channel `ρ ↦ Tr(ρ) σ₀` maps states to
  states, contracts with `η = 0`, and fixes `σ₀`.
* `accProb` is a probability.
-/

namespace QCertBench.QMETRO

open Matrix QCertBench.QDETBAL QCertBench.DENSITY QCertBench.TRACEDIST

/-- The single move `C = 𝟙` with weight `1` is symmetric. -/
theorem symmetric_one (X : Type) [Fintype X] [DecidableEq X] :
    IsSymmetricMoves (fun _ : Unit => (1 : Matrix X X ℂ)) (fun _ => 1) id := by
  refine ⟨fun _ => one_mem _, fun _ => zero_le_one, by simp, fun _ => rfl, fun _ => by simp,
    fun _ => rfl⟩

/-- The Gibbs weights are positive. -/
theorem gibbsWeight_pos {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) (i : ι) :
    0 < gibbsWeight β E i :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

/-- The Gibbs weights sum to `1`. -/
theorem sum_gibbsWeight {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) :
    ∑ i, gibbsWeight β E i = 1 := by
  unfold gibbsWeight
  rw [← Finset.sum_div, div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _)
    Finset.univ_nonempty).ne']

/-- The acceptance probability lies in `(0, 1]`. -/
theorem accProb_mem (β e₁ e₂ : ℝ) : 0 < accProb β e₁ e₂ ∧ accProb β e₁ e₂ ≤ 1 :=
  ⟨lt_min one_pos (Real.exp_pos _), min_le_left _ _⟩

/-- The condition (25) is not trivial: `ρ ↦ |0⟩⟨1|ρ|1⟩⟨0|` violates it for `p = (1/2, 1/2)` in the
standard basis of `ℂ²`. -/
theorem not_basisCondition :
    ¬ BasisCondition (sandwich (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))
        (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ)))
      (EuclideanSpace.basisFun (Fin 2) ℂ) (fun _ => 1 / 2) := by
  intro h
  have h1 := h 0 0 1 1
  simp [braket, outer, sandwich, dotProduct, mulVec, Matrix.single_apply] at h1

/-- The replacement channel `ρ ↦ Tr(ρ) σ₀`. -/
def replace {X : Type} [Fintype X] [DecidableEq X] (σ₀ : Matrix X X ℂ) :
    Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun ρ := trace ρ • σ₀
  map_add' ρ σ := by rw [trace_add, add_smul]
  map_smul' c ρ := by rw [trace_smul, smul_eq_mul, mul_smul]; rfl

/-- The replacement channel satisfies the hypotheses of `ErrorBound` with `η = 0` and fixed state
`σ₀`. -/
theorem replace_hyps {X : Type} [Fintype X] [DecidableEq X] (σ₀ : Matrix X X ℂ)
    (h₀ : IsDensity σ₀) :
    (∀ ρ, IsDensity ρ → IsDensity (replace σ₀ ρ)) ∧
      (∀ ρ σ, IsDensity ρ → IsDensity σ →
        traceNorm (replace σ₀ (ρ - σ)) ≤ 0 * traceNorm (ρ - σ)) ∧
      replace σ₀ σ₀ = σ₀ := by
  have htr : ∀ ρ : Matrix X X ℂ, IsDensity ρ → trace ρ = 1 := fun ρ hρ => hρ.2
  refine ⟨fun ρ hρ => ?_, fun ρ σ hρ hσ => ?_, ?_⟩
  · change IsDensity (trace ρ • σ₀)
    rw [htr ρ hρ, one_smul]
    exact h₀
  · change traceNorm (trace (ρ - σ) • σ₀) ≤ 0 * traceNorm (ρ - σ)
    rw [trace_sub, htr ρ hρ, htr σ hσ, sub_self, zero_smul, zero_mul]
    simp [traceNorm]
  · change trace σ₀ • σ₀ = σ₀
    rw [htr σ₀ h₀, one_smul]

end QCertBench.QMETRO
