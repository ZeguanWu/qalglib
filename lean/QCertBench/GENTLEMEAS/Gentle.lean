import QCertBench.GENTLEMEAS.Pure
import QCertBench.GENTLEMEAS.Sqrt
import QCertBench.DIAMOND.TraceNorm

/-!
# GENTLEMEAS: Lemma 9 (gentle measurement)

Winter's chain, with `Y = √X` and `ρ = ∑_k p_k e_ke_k*` (item DENSITY's `IsDensity.eq_sum_ketbra`):
* `Ye_ke_k*Y = φ_kφ_k*` with `φ_k = Ye_k` (item FIDELITY's `sqrt_ketbra_sqrt`), so
  `ρ − YρY = ∑_k p_k(e_ke_k* − φ_kφ_k*)`;
* triangle inequality (item DIAMOND's `traceNorm_sum_le`, `traceNorm_smul`): `‖ρ − YρY‖₁ ≤ ∑_k p_k a_k`;
* convexity of `x ↦ x²` (Cauchy–Schwarz): `(∑_k p_k a_k)² ≤ ∑_k p_k a_k²`;
* `Lemma8Sub` with `‖φ_k‖² = e_k*Xe_k ≤ 1`, and `F(e_ke_k*, φ_kφ_k*) = x_k²` with `x_k = e_k*Ye_k` real:
  `a_k² = 4D² ≤ 4(1 − x_k²) ≤ 8(1 − x_k)` (`1 − x² ≤ 2(1 − x)`);
* `∑_k p_k(1 − x_k) = 1 − Tr(ρY) ≤ 1 − Tr(ρX) ≤ λ`, since `Y − X ⪰ 0` (`posSemidef_sqrt_sub`).
-/

namespace QCertBench.GENTLEMEAS

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.FIDELITY QCertBench.DIAMOND
open scoped InnerProductSpace ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Tr(ρA) = ∑_k p_k e_k*Ae_k` for the decomposition of a state. -/
lemma trace_mul_eq_sum {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) (A : Matrix ι ι ℂ) :
    trace (ρ * A) = ∑ k, (hρ.1.isHermitian.eigenvalues k : ℂ) *
      (star (hρ.1.isHermitian.eigenvectorBasis k).ofLp ⬝ᵥ
        (A *ᵥ (hρ.1.isHermitian.eigenvectorBasis k).ofLp)) := by
  conv_lhs => rw [hρ.eq_sum_ketbra.2.2]
  rw [Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_comm, ← dotProduct_mulVec_eq_trace]

/-- **One pure component**: for a unit `e` and `Y = √X`, `0 ≤ X ≤ 1`,
`‖ee* − (Ye)(Ye)*‖₁² ≤ 8(1 − Re(e*Ye))`. -/
lemma traceNorm_component_sq_le {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (h1 : (1 - X).PosSemidef)
    {e : EuclideanSpace ℂ ι} (he : ‖e‖ = 1) :
    traceNorm (ketbra e - ketbra (WithLp.toLp 2 (cfc Real.sqrt X *ᵥ e.ofLp))) ^ 2 ≤
      8 * (1 - (star e.ofLp ⬝ᵥ (cfc Real.sqrt X *ᵥ e.ofLp)).re) := by
  set Y := cfc Real.sqrt X with hYdef
  set φ : EuclideanSpace ℂ ι := WithLp.toLp 2 (Y *ᵥ e.ofLp) with hφdef
  set z := star e.ofLp ⬝ᵥ (Y *ᵥ e.ofLp) with hz
  have hY := posSemidef_sqrt hX
  -- `z` is real and nonnegative
  have hz0 := (Complex.nonneg_iff.mp (hY.dotProduct_mulVec_nonneg e.ofLp))
  -- `‖φ‖² = e*Xe ≤ 1`
  have hφsq : ‖φ‖ ^ 2 = (star e.ofLp ⬝ᵥ (X *ᵥ e.ofLp)).re := by
    have h := trace_ketbra φ
    have hYY : Y * Y = X := sqrt_mul_sqrt hX
    have h2 : ketbra φ = Y * ketbra e * Y := (sqrt_ketbra_sqrt hX e).symm
    have h3 : trace (Y * ketbra e * Y) = star e.ofLp ⬝ᵥ (X *ᵥ e.ofLp) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hYY, ← dotProduct_mulVec_eq_trace]
    rw [h2, h3] at h
    rw [h, Complex.ofReal_re]
  have hXe : (star e.ofLp ⬝ᵥ (X *ᵥ e.ofLp)).re ≤ 1 := by
    have h := h1.re_dotProduct_nonneg e.ofLp
    rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub] at h
    have hn : RCLike.re (star e.ofLp ⬝ᵥ e.ofLp) = 1 := by
      have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) e
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, he, one_pow] at h2
      exact h2
    change (star e.ofLp ⬝ᵥ (X *ᵥ e.ofLp)).re ≤ 1
    have : RCLike.re (star e.ofLp ⬝ᵥ (X *ᵥ e.ofLp)) = (star e.ofLp ⬝ᵥ (X *ᵥ e.ofLp)).re := rfl
    linarith
  have hφ : ‖φ‖ ≤ 1 := by
    have : ‖φ‖ ^ 2 ≤ 1 := by rw [hφsq]; exact hXe
    nlinarith [norm_nonneg φ]
  -- Winter's `F(ee*, φφ*) = z²`
  have hF : winterF (ketbra e) (ketbra φ) = z.re ^ 2 := by
    rw [winterF_ketbra_ketbra, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hzc : z = (z.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hz0.2.symm)
    change ‖z‖ ^ 2 = z.re ^ 2
    rw [hzc, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re]
  have h8 := lemma8Sub ι e φ he hφ
  rw [hF] at h8
  have hT : traceNorm (ketbra e - ketbra φ) = 2 * traceDist (ketbra e) (ketbra φ) := by
    rw [traceDist]
    ring
  rw [hT]
  nlinarith [sq_nonneg (1 - z.re)]

/-- **`Lemma9`** (gentle measurement): `‖ρ − √Xρ√X‖₁ ≤ √(8λ)`. -/
theorem lemma9 : Lemma9 := by
  intro ι _ _ ρ X lam hρ hX h1 hlam _
  set Y := cfc Real.sqrt X with hYdef
  obtain ⟨hp0, hp1, hdecomp⟩ := hρ.eq_sum_ketbra
  set p := hρ.1.isHermitian.eigenvalues with hpdef
  set e := hρ.1.isHermitian.eigenvectorBasis with hedef
  have he : ∀ k, ‖e k‖ = 1 := fun k => e.orthonormal.1 k
  set φ : ι → EuclideanSpace ℂ ι := fun k => WithLp.toLp 2 (Y *ᵥ (e k).ofLp) with hφdef
  set a : ι → ℝ := fun k => traceNorm (ketbra (e k) - ketbra (φ k)) with hadef
  set x : ι → ℝ := fun k => (star (e k).ofLp ⬝ᵥ (Y *ᵥ (e k).ofLp)).re with hxdef
  -- the decomposition of the disturbance
  have hdiff : ρ - Y * ρ * Y = ∑ k, (p k : ℂ) • (ketbra (e k) - ketbra (φ k)) := by
    have hρ' := hdecomp
    calc ρ - Y * ρ * Y = (∑ k, (p k : ℂ) • ketbra (e k)) -
          Y * (∑ k, (p k : ℂ) • ketbra (e k)) * Y := by rw [← hρ']
      _ = ∑ k, (p k : ℂ) • (ketbra (e k) - ketbra (φ k)) := by
        rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, sqrt_ketbra_sqrt hX, smul_sub]
  -- triangle inequality
  have htri : traceNorm (ρ - Y * ρ * Y) ≤ ∑ k, p k * a k := by
    rw [hdiff]
    refine (traceNorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp0 k)]
  -- convexity of `x ↦ x²`
  have hconv : (∑ k, p k * a k) ^ 2 ≤ ∑ k, p k * a k ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (p k))
      (fun k => Real.sqrt (p k) * a k)
    have e1 : ∀ k, Real.sqrt (p k) * (Real.sqrt (p k) * a k) = p k * a k := fun k => by
      rw [← mul_assoc, Real.mul_self_sqrt (hp0 k)]
    have e2 : ∀ k, Real.sqrt (p k) ^ 2 = p k := fun k => Real.sq_sqrt (hp0 k)
    have e3 : ∀ k, (Real.sqrt (p k) * a k) ^ 2 = p k * a k ^ 2 := fun k => by
      rw [mul_pow, Real.sq_sqrt (hp0 k)]
    simp only [e1, e2, e3, hp1, one_mul] at h
    exact h
  -- each component
  have hcomp : ∀ k, a k ^ 2 ≤ 8 * (1 - x k) := fun k =>
    traceNorm_component_sq_le hX h1 (he k)
  -- `Tr(ρY) = ∑ p_k x_k` and `Tr(ρX) ≤ Tr(ρY)`
  have hTY : (trace (ρ * Y)).re = ∑ k, p k * x k := by
    rw [trace_mul_eq_sum hρ, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_ofReal_mul]
  have hXY : (trace (ρ * X)).re ≤ (trace (ρ * Y)).re := by
    have hsub := posSemidef_sqrt_sub hX h1
    have hge : 0 ≤ (trace (ρ * (Y - X))).re := by
      rw [trace_mul_eq_sum hρ, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      rw [Complex.re_ofReal_mul]
      exact mul_nonneg (hp0 k) (hsub.re_dotProduct_nonneg _)
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hge
    linarith
  have hsum : ∑ k, p k * a k ^ 2 ≤ 8 * lam := by
    calc ∑ k, p k * a k ^ 2 ≤ ∑ k, p k * (8 * (1 - x k)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcomp k) (hp0 k)
      _ = 8 * (1 - ∑ k, p k * x k) := by
          have hk : ∀ k, p k * (8 * (1 - x k)) = 8 * p k - 8 * (p k * x k) := fun k => by ring
          simp only [hk, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1]
          ring
      _ ≤ 8 * lam := by rw [← hTY]; linarith
  have hT0 : 0 ≤ traceNorm (ρ - Y * ρ * Y) := HELSTROM.traceNorm_nonneg _
  have hS0 : 0 ≤ ∑ k, p k * a k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp0 k) (HELSTROM.traceNorm_nonneg _)
  rw [Real.le_sqrt hT0 (by linarith [hsum, sq_nonneg (∑ k, p k * a k), hconv])]
  calc traceNorm (ρ - Y * ρ * Y) ^ 2 ≤ (∑ k, p k * a k) ^ 2 := pow_le_pow_left₀ hT0 htri 2
    _ ≤ ∑ k, p k * a k ^ 2 := hconv
    _ ≤ 8 * lam := hsum

end QCertBench.GENTLEMEAS
