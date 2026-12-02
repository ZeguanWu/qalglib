import QCertBench.CARLEMANLIN.Basic

/-!
# CARLEMANLIN: the comparison lemma

"Solving the differential inequality as an equation" (LKK20 (4.23)–(4.24)), and the backward
substitution of Corollary 1's proof, made rigorous once: if `Ψ = ‖η‖² ≥ 0` starts at `0` and satisfies
`Ψ' ≤ 2KΨ + 2g√Ψ` (`K ≤ 0`, `g ≥ 0`), and `B' = KB + g` with `B(0) ≥ 0`, then `√Ψ ≤ B`. The proof
compares `√(Ψ + δ²)` with `B + δ` by Mathlib's Grönwall bound and lets `δ → 0`, which avoids the
division by `‖η‖` in (4.23) where `η = 0`.
-/

namespace QCertBench.CARLEMANLIN.P

open Set Filter Topology

theorem compare {T K : ℝ} {Ψ Ψ' B g : ℝ → ℝ} (hK : K ≤ 0)
    (hΨ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Ψ (Ψ' t) (Icc 0 T) t)
    (hΨ0 : Ψ 0 = 0) (hΨnn : ∀ t ∈ Icc 0 T, 0 ≤ Ψ t)
    (hbound : ∀ t ∈ Icc 0 T, Ψ' t ≤ 2 * K * Ψ t + 2 * g t * √(Ψ t))
    (hg : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (hB : ∀ t ∈ Icc 0 T, HasDerivWithinAt B (K * B t + g t) (Icc 0 T) t) (hB0 : 0 ≤ B 0) :
    ∀ t ∈ Icc 0 T, √(Ψ t) ≤ B t := by
  intro t ht
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpos : ∀ s ∈ Icc 0 T, 0 < Ψ s + δ ^ 2 := fun s hs => by
    have := hΨnn s hs
    positivity
  set χ : ℝ → ℝ := fun s => √(Ψ s + δ ^ 2) with hχ_def
  have hχ : ∀ s ∈ Icc 0 T, HasDerivWithinAt χ (Ψ' s / (2 * χ s)) (Icc 0 T) s := fun s hs =>
    ((hΨ s hs).add_const (δ ^ 2)).sqrt (hpos s hs).ne'
  set D : ℝ → ℝ := fun s => χ s - B s - δ with hD_def
  set D' : ℝ → ℝ := fun s => Ψ' s / (2 * χ s) - (K * B s + g s) with hD'_def
  have hD : ∀ s ∈ Icc 0 T, HasDerivWithinAt D (D' s) (Icc 0 T) s := fun s hs =>
    ((hχ s hs).sub (hB s hs)).sub_const δ
  have hD'le : ∀ s ∈ Icc 0 T, D' s ≤ K * D s := by
    intro s hs
    have hχpos : 0 < χ s := Real.sqrt_pos.mpr (hpos s hs)
    have hΨs := hΨnn s hs
    have hχδ : δ ≤ χ s := by
      calc δ = √(δ ^ 2) := (Real.sqrt_sq hδ.le).symm
        _ ≤ χ s := Real.sqrt_le_sqrt (by linarith)
    have hχΨ : √(Ψ s) ≤ χ s := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
    have hχsq : χ s ^ 2 = Ψ s + δ ^ 2 := Real.sq_sqrt (hpos s hs).le
    have hb := hbound s hs
    have hgs := hg s hs
    have p1 : 0 ≤ (-K) * δ * (χ s - δ) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr hK) hδ.le) (sub_nonneg.mpr hχδ)
    have p2 : 0 ≤ g s * (χ s - √(Ψ s)) := mul_nonneg hgs (sub_nonneg.mpr hχΨ)
    have h1 : Ψ' s / (2 * χ s) ≤ K * χ s - K * δ + g s := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    simp only [D', D]
    linarith
  have hcont : ContinuousOn D (Icc 0 T) := fun s hs => (hD s hs).continuousWithinAt
  have hD0 : D 0 ≤ 0 := by
    simp only [D, χ, hΨ0, zero_add, Real.sqrt_sq hδ.le]
    linarith
  have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := D) (f' := D') (δ := 0) (K := K)
    (ε := 0) (a := 0) (b := T) hcont
    (fun s hs r hr => by
      have h := ((hD s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)).liminf_right_slope_le hr
      refine h.mono fun z hz => ?_
      simpa [slope_def_module, smul_eq_mul] using hz)
    hD0 (fun s hs => by
      have := hD'le s (Ico_subset_Icc_self hs)
      linarith) t ht
  rw [gronwallBound_ε0_δ0] at hgr
  have hχΨ : √(Ψ t) ≤ χ t := Real.sqrt_le_sqrt (by nlinarith [hΨnn t ht])
  simp only [D] at hgr
  linarith

end QCertBench.CARLEMANLIN.P
