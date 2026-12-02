import QCertBench.QMETRO.Accept
import QCertBench.DIAMOND.TraceNorm
import QCertBench.DENSITY.Basic

/-!
# QMETRO: the error bound (44) by its proof (45)

The source's route: `‖σ* − ρ_G‖₁ = lim_m ‖ℰ^m[ρ_G] − ρ_G‖₁`, and by telescoping
`‖ℰ^m[ρ_G] − ρ_G‖₁ ≤ ∑_{k=1}^m ‖ℰ^k[ρ_G] − ℰ^{k−1}[ρ_G]‖₁ ≤ ∑_{k=1}^m η^{k−1}‖ℰ[ρ_G] − ρ_G‖₁ ≤ ε/(1 − η)`.
* `iterate_contract`: `‖ℰ^k[ρ] − ℰ^k[σ]‖₁ ≤ η^k‖ρ − σ‖₁` for states (the contraction (43) iterated).
* `telescope`: `‖ℰ^m[ρ_G] − ρ_G‖₁ ≤ (∑_{k<m} η^k) ε`.
* `errorBound`: `‖σ* − ρ_G‖₁ ≤ η^m‖σ* − ρ_G‖₁ + ε/(1 − η)` for every `m` (`σ* = ℰ^m[σ*]`), and
  `η^m → 0`.
-/

namespace QCertBench.QMETRO

open Matrix Filter Topology QCertBench.QDETBAL QCertBench.DENSITY QCertBench.TRACEDIST
  QCertBench.DIAMOND

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The Gibbs weights sum to `1`. -/
lemma sum_gibbsWeight' {ι : Type} [Fintype ι] [Nonempty ι] (β : ℝ) (E : ι → ℝ) :
    ∑ i, gibbsWeight β E i = 1 := by
  unfold gibbsWeight
  rw [← Finset.sum_div, div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _)
    Finset.univ_nonempty).ne']

omit [DecidableEq X] in
/-- The Gibbs state `∑_i p_i|ψ_i⟩⟨ψ_i|` is a state. -/
lemma isDensity_gibbs {ι : Type} [Fintype ι] [Nonempty ι]
    (ψ : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (E : ι → ℝ) (β : ℝ) :
    IsDensity (diagState ψ (gibbsWeight β E)) :=
  isDensity_sum (fun i => gibbsWeight_nonneg β E i) (sum_gibbsWeight' β E)
    (fun i => isDensity_ketbra (ψ.orthonormal.1 i))

omit [Fintype X] [DecidableEq X] in
/-- `ℰ^k` is linear on differences. -/
lemma iterate_sub (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (k : ℕ) (a b : Matrix X X ℂ) :
    Φ^[k] (a - b) = Φ^[k] a - Φ^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_sub]

omit [DecidableEq X] in
/-- `ℰ^k` maps states to states. -/
lemma iterate_density (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)
    (hΦ : ∀ ρ, IsDensity ρ → IsDensity (Φ ρ)) (k : ℕ) {ρ : Matrix X X ℂ} (hρ : IsDensity ρ) :
    IsDensity (Φ^[k] ρ) := by
  induction k with
  | zero => exact hρ
  | succ k ih => rw [Function.iterate_succ_apply']; exact hΦ _ ih

/-- The contraction (43) iterated: `‖ℰ^k[ρ] − ℰ^k[σ]‖₁ ≤ η^k‖ρ − σ‖₁` for states. -/
lemma iterate_contract (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hΦ : ∀ ρ, IsDensity ρ → IsDensity (Φ ρ))
    (hc : ∀ ρ σ, IsDensity ρ → IsDensity σ → traceNorm (Φ (ρ - σ)) ≤ η * traceNorm (ρ - σ))
    (k : ℕ) {ρ σ : Matrix X X ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    traceNorm (Φ^[k] ρ - Φ^[k] σ) ≤ η ^ k * traceNorm (ρ - σ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← map_sub, pow_succ]
    calc traceNorm (Φ (Φ^[k] ρ - Φ^[k] σ)) ≤ η * traceNorm (Φ^[k] ρ - Φ^[k] σ) :=
          hc _ _ (iterate_density Φ hΦ k hρ) (iterate_density Φ hΦ k hσ)
      _ ≤ η * (η ^ k * traceNorm (ρ - σ)) := mul_le_mul_of_nonneg_left ih hη
      _ = η ^ k * η * traceNorm (ρ - σ) := by ring

/-- Telescoping (45): `‖ℰ^m[ρ] − ρ‖₁ ≤ (∑_{k<m} η^k) ε` when `‖ℰ[ρ] − ρ‖₁ ≤ ε`. -/
lemma telescope (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) {η ε : ℝ} (hη : 0 ≤ η)
    (hΦ : ∀ ρ, IsDensity ρ → IsDensity (Φ ρ))
    (hc : ∀ ρ σ, IsDensity ρ → IsDensity σ → traceNorm (Φ (ρ - σ)) ≤ η * traceNorm (ρ - σ))
    {ρ : Matrix X X ℂ} (hρ : IsDensity ρ) (hε : traceNorm (Φ ρ - ρ) ≤ ε) (m : ℕ) :
    traceNorm (Φ^[m] ρ - ρ) ≤ (∑ k ∈ Finset.range m, η ^ k) * ε := by
  induction m with
  | zero => simp [traceNorm_zero]
  | succ m ih =>
    have hsplit : Φ^[m + 1] ρ - ρ = (Φ^[m] (Φ ρ) - Φ^[m] ρ) + (Φ^[m] ρ - ρ) := by
      rw [Function.iterate_succ_apply]
      abel
    rw [hsplit, Finset.sum_range_succ]
    have h1 : traceNorm (Φ^[m] (Φ ρ) - Φ^[m] ρ) ≤ η ^ m * ε :=
      (iterate_contract Φ hη hΦ hc m (hΦ ρ hρ) hρ).trans
        (mul_le_mul_of_nonneg_left hε (pow_nonneg hη m))
    calc traceNorm ((Φ^[m] (Φ ρ) - Φ^[m] ρ) + (Φ^[m] ρ - ρ))
        ≤ traceNorm (Φ^[m] (Φ ρ) - Φ^[m] ρ) + traceNorm (Φ^[m] ρ - ρ) := traceNorm_add_le _ _
      _ ≤ η ^ m * ε + (∑ k ∈ Finset.range m, η ^ k) * ε := add_le_add h1 ih
      _ = (∑ k ∈ Finset.range m, η ^ k + η ^ m) * ε := by ring

/-- `∑_{k<m} η^k ≤ 1/(1 − η)` for `0 ≤ η < 1`. -/
lemma geom_le {η : ℝ} (hη : 0 ≤ η) (hη1 : η < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, η ^ k ≤ 1 / (1 - η) := by
  have h := geom_sum_mul_neg η m
  rw [le_div_iff₀ (by linarith), h]
  linarith [pow_nonneg hη m]

theorem errorBound : ErrorBound := by
  intro X ι _ _ _ ψ E β Φ η ε σs hη0 hη1 hΦ hc hσ hfix hε
  have hX : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := hσ.2
    simp [Matrix.trace, Finset.univ_eq_empty] at h1
  have hι : Nonempty ι := by
    have hcard : Fintype.card ι = Fintype.card X := by
      rw [← Module.finrank_eq_card_basis ψ.toBasis, finrank_euclideanSpace]
    exact Fintype.card_pos_iff.1 (hcard ▸ Fintype.card_pos)
  set ρG := diagState ψ (gibbsWeight β E) with hρG
  have hG : IsDensity ρG := isDensity_gibbs ψ E β
  have hε0 : 0 ≤ ε := (HELSTROM.traceNorm_nonneg _).trans hε
  have hm : ∀ m : ℕ, traceNorm (σs - ρG) ≤
      η ^ m * traceNorm (σs - ρG) + ε / (1 - η) := by
    intro m
    have hsplit : σs - ρG = (Φ^[m] σs - Φ^[m] ρG) + (Φ^[m] ρG - ρG) := by
      rw [Function.iterate_fixed hfix m]
      abel
    calc traceNorm (σs - ρG)
        ≤ traceNorm (Φ^[m] σs - Φ^[m] ρG) + traceNorm (Φ^[m] ρG - ρG) := by
          rw [hsplit]; exact traceNorm_add_le _ _
      _ ≤ η ^ m * traceNorm (σs - ρG) + (∑ k ∈ Finset.range m, η ^ k) * ε :=
          add_le_add (iterate_contract Φ hη0 hΦ hc m hσ hG) (telescope Φ hη0 hΦ hc hG hε m)
      _ ≤ η ^ m * traceNorm (σs - ρG) + 1 / (1 - η) * ε :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (geom_le hη0 hη1 m) hε0)
      _ = η ^ m * traceNorm (σs - ρG) + ε / (1 - η) := by ring
  have ht : Tendsto (fun m : ℕ => η ^ m * traceNorm (σs - ρG) + ε / (1 - η)) atTop
      (𝓝 (0 * traceNorm (σs - ρG) + ε / (1 - η))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hη0 hη1).mul_const _).add_const _
  have := ge_of_tendsto' ht hm
  simpa using this

end

end QCertBench.QMETRO
