import QCertBench.ADIABATIC.Main

/-!
# ADIABATIC: checks that need the proof

`SanityDefs` (compiled before the freeze) shows that the hypotheses hold together. Here:
* `transition_eq_ofReal`, `norm_inner_eq_transition`: the inner product in `transition` is real and
  nonnegative, so the absolute value that JRS07's (6) prints changes nothing (`ITEM.md`, R9);
* `IsC2On.unique`: `P'`, `P''` in `Theorem3` are unique on `[0, T]` (R11);
* `bandProjection_eq_one`, `bandGap_eq_zero_of_rest_empty`: when the band holds the whole spectrum,
  `P = 1` and Lean's `g` is `0`, so that `f/g = 0` plays JRS07's `1/∞ = 0` (R7);
* `interp_bound`: what `Theorem3` says for `H(s) = (1 - s)Z + sX`, with the exact gap
  `g(u) = 2√((1 - u)² + u²)` and `m = 1`, in JRS07's second form.
-/

namespace QCertBench.ADIABATIC

open Set Matrix MeasureTheory QCertBench.CAUCHY QCertBench.RIESZ
open scoped Matrix.Norms.L2Operator InnerProductSpace

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

local notation "op" => Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)

/-- JRS07's `⟨Uψ, (1 - P)Uψ⟩` is real, so `transition` loses nothing by taking the real part. -/
theorem transition_eq_ofReal {U P : Matrix ι ι ℂ} (hs : Pᴴ = P) (hi : P * P = P)
    (ψ : EuclideanSpace ℂ ι) :
    ⟪op U ψ, op ((1 - P) * U) ψ⟫_ℂ = (transition U P ψ : ℂ) := by
  have hq := one_sub_proj hs hi
  have hqq : op (1 - P) (op (1 - P) (op U ψ)) = op (1 - P) (op U ψ) := by
    rw [← op_mul_apply, hq.2]
  have h : ⟪op U ψ, op (1 - P) (op U ψ)⟫_ℂ = ⟪op (1 - P) (op U ψ), op (1 - P) (op U ψ)⟫_ℂ := by
    calc ⟪op U ψ, op (1 - P) (op U ψ)⟫_ℂ = ⟪op U ψ, op (1 - P) (op (1 - P) (op U ψ))⟫_ℂ := by rw [hqq]
      _ = _ := by rw [← ContinuousLinearMap.adjoint_inner_left, star_op_eq hq.1]
  have e : op ((1 - P) * U) ψ = op (1 - P) (op U ψ) := op_mul_apply _ _ _
  rw [transition_eq hs hi, e, h, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- JRS07's (6) prints `|(Uψ, (1 - P)Uψ)|`. The absolute value is `transition`, so the statement's
real part says the same. -/
theorem norm_inner_eq_transition {U P : Matrix ι ι ℂ} (hs : Pᴴ = P) (hi : P * P = P)
    (ψ : EuclideanSpace ℂ ι) :
    ‖⟪op U ψ, op ((1 - P) * U) ψ⟫_ℂ‖ = transition U P ψ := by
  rw [transition_eq_ofReal hs hi, Complex.norm_real, Real.norm_of_nonneg]
  rw [transition_eq hs hi]
  positivity

/-- The derivatives in `IsC2On` are unique on `[0, T]`, for `T > 0`. -/
theorem IsC2On.unique {T : ℝ} (hT : 0 < T) {f a b a' b' : ℝ → Matrix ι ι ℂ} (h : IsC2On T f a b)
    (h' : IsC2On T f a' b') {s : ℝ} (hs : s ∈ Icc 0 T) : a s = a' s ∧ b s = b' s := by
  have hu := uniqueDiffOn_Icc hT
  have h1 : ∀ t ∈ Icc 0 T, a t = a' t := fun t ht =>
    (hu t ht).eq_deriv _ (h.hasDeriv t ht) (h'.hasDeriv t ht)
  refine ⟨h1 s hs, (hu s hs).eq_deriv _ (h.hasDeriv' s hs) ?_⟩
  exact (h'.hasDeriv' s hs).congr h1 (h1 s hs)

/-- If the band holds the whole spectrum, `P = 1`. -/
theorem bandProjection_eq_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {lo hi : ℝ}
    (h : ∀ j, hA.eigenvalues j ∈ Icc lo hi) : bandProjection A lo hi = 1 := by
  rw [bandProjection_eq hA, ← hermFun_one hA]
  exact hermFun_congr hA fun j => ind_ofReal_of_mem (h j)

/-- If the band holds the whole spectrum, Lean's `g` is `0`. -/
theorem bandGap_eq_zero_of_rest_empty {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {lo hi : ℝ}
    (h : ∀ j, hA.eigenvalues j ∈ Icc lo hi) : bandGap A lo hi = 0 := by
  have : gapSet A lo hi = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro d ⟨x, -, y, ⟨hy, hyb⟩, -⟩
    obtain ⟨j, rfl⟩ := (mem_realSpectrum_iff hA).1 hy
    exact hyb (h j)
  rw [bandGap_eq, this, Real.sInf_empty]

/-- **`Theorem3` for the `2 × 2` interpolation.** With `m = 1`, `H'' = 0` and the exact gap, JRS07's
second form reads as stated. -/
theorem interp_bound {τ : ℝ} (hτ : 0 < τ) {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsPropagator τ 1 interp U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖U s * bandProjection (interp 0) (-2) 0 * (U s)ᴴ - bandProjection (interp s) (-2) 0‖ ≤
      (1 / τ) * (‖interp'‖ / (2 * √((1 - 0) ^ 2 + 0 ^ 2)) ^ 2 +
        ‖interp'‖ / (2 * √((1 - s) ^ 2 + s ^ 2)) ^ 2) +
      (1 / τ) * ∫ u in (0 : ℝ)..s, 7 * ‖interp'‖ ^ 2 / (2 * √((1 - u) ^ 2 + u ^ 2)) ^ 3 := by
  obtain ⟨P', P'', -, -, h⟩ := theorem3.{0} _ _ _ _ _ _ _ generalConditions_interp
  obtain ⟨-, h2, h3⟩ := h τ hτ U hU s hs
  have h4 := h2.trans h3
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hsub : uIcc 0 s ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc_right hs.2
  have hval : ∀ u ∈ Icc (0 : ℝ) 1,
      count interp (fun _ => -2) (fun _ => 0) u = 1 ∧
        gapAt interp (fun _ => -2) (fun _ => 0) u = 2 * √((1 - u) ^ 2 + u ^ 2) := fun u hu => by
    refine ⟨?_, (bandGap_interp hu).1⟩
    simp only [count, bandCount_interp hu, Nat.cast_one]
  have hint : (∫ u in (0 : ℝ)..s, integrandH (fun _ => interp') (fun _ => 0)
      (count interp (fun _ => -2) (fun _ => 0)) (gapAt interp (fun _ => -2) (fun _ => 0)) u) =
      ∫ u in (0 : ℝ)..s, 7 * ‖interp'‖ ^ 2 / (2 * √((1 - u) ^ 2 + u ^ 2)) ^ 3 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    obtain ⟨h5, h6⟩ := hval u (hsub hu)
    simp only [integrandH, h5, h6, norm_zero, mul_zero, zero_div, zero_add, Real.sqrt_one, mul_one]
  simp only [formH, hint] at h4
  rw [(hval 0 h00).1, (hval 0 h00).2, (hval s hs).1, (hval s hs).2] at h4
  simp only [one_mul] at h4
  exact h4

end QCertBench.ADIABATIC
