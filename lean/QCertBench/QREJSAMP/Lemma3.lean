import QCertBench.QREJSAMP.QRS
import QCertBench.QREJSAMP.Lower

/-!
# QREJSAMP: Lemma 3 (the upper bound) and Theorem 1's `Θ`

ORR13 (arXiv:1103.2774v4) Lemma 3 and its proof (p. 9).

* `coOf`, `siOf`: the entries of (12), `R_ε(k)|0⟩ = (√(π_k² − ε_k²)/π_k)|0⟩ + (ε_k/π_k)|1⟩` (the
  identity when `π_k = 0`); then `|Ψ⟩ = ∑_k |ξ_k⟩|k⟩(√(π_k² − ε_k²)|0⟩ + ε_k|1⟩)` (13).
* `qrs_solves`: with `|g⟩ = |ε^ξ⟩|1⟩/‖ε‖` and `|b⟩ = ∑_k √(π_k² − ε_k²)|ξ_k⟩|k⟩|0⟩/√(1 − ‖ε‖²)`,
  `|Ψ⟩ = sin θ|g⟩ + cos θ|b⟩` with `θ = arcsin‖ε‖`; if `(2t + 1)θ = π/2`, ROT2's `Rotation` gives
  final state `|g⟩`, whose overlap with `|σ^ξ⟩|1⟩` is `σᵀε/‖ε‖`.
* `lemma3_bound`: ORR13's choice `t = ⌈π/(4θ_p) − 1/2⌉`, `θ_p = arcsin‖ε^p‖`, and
  `ε = rε^p` with `r = sin θ̃/sin θ_p`, `θ̃ = π/(2(2t + 1))` ("following an idea from [12, p.10]"); then
  `σᵀε/‖ε‖ = σᵀε^p/‖ε^p‖ = √p` and `2t + 1 ≤ (π/2 + 2)/‖ε^p‖` (from `θ_p ≥ sin θ_p = ‖ε^p‖`).
-/

namespace QCertBench.QREJSAMP

open Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {d n : ℕ} [NeZero d] [NeZero n]

/-! ## The entries of `R_ε` -/

section Coeff

variable (π ε : Fin n → ℝ)

/-- `√(π_k² − ε_k²)`. -/
def ccOf (k : Fin n) : ℝ := Real.sqrt (π k ^ 2 - ε k ^ 2)

/-- `√(π_k² − ε_k²)/π_k` (or `1` if `π_k = 0`). -/
def coOf (k : Fin n) : ℝ := if 0 < π k then ccOf π ε k / π k else 1

/-- `ε_k/π_k` (or `0` if `π_k = 0`). -/
def siOf (k : Fin n) : ℝ := if 0 < π k then ε k / π k else 0

variable {π ε} (hπ : ∀ k, 0 ≤ π k) (hε0 : ∀ k, 0 ≤ ε k) (hεπ : ∀ k, ε k ≤ π k)
include hπ hε0 hεπ

theorem ccOf_sq (k : Fin n) : ccOf π ε k ^ 2 = π k ^ 2 - ε k ^ 2 :=
  Real.sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ (hε0 k) (hεπ k) 2))

theorem eps_eq_zero_of {k : Fin n} (hk : ¬ 0 < π k) : ε k = 0 := by
  have : π k = 0 := le_antisymm (not_lt.1 hk) (hπ k)
  exact le_antisymm (this ▸ hεπ k) (hε0 k)

theorem hcsOf : ∀ k, coOf π ε k ^ 2 + siOf π ε k ^ 2 = 1 := by
  intro k
  unfold coOf siOf
  split_ifs with hk
  · rw [div_pow, div_pow, ccOf_sq hπ hε0 hεπ]
    have := hk.ne'
    field_simp
    ring
  · simp

theorem coOf_mul (k : Fin n) : coOf π ε k * π k = ccOf π ε k := by
  unfold coOf
  split_ifs with hk
  · exact div_mul_cancel₀ _ hk.ne'
  · have h0 : π k = 0 := le_antisymm (not_lt.1 hk) (hπ k)
    rw [ccOf, h0, eps_eq_zero_of hπ hε0 hεπ hk]
    simp

theorem siOf_mul (k : Fin n) : siOf π ε k * π k = ε k := by
  unfold siOf
  split_ifs with hk
  · exact div_mul_cancel₀ _ hk.ne'
  · rw [eps_eq_zero_of hπ hε0 hεπ hk, zero_mul]

end Coeff

/-! ## The state `|Ψ⟩` and the target -/

theorem liftOp_e000 (O : H d n →L[ℂ] H d n) (π : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d))
    (hO : O (zeroBar d n) = stateOf π ξ) : liftOp (Fin 2) O (e000 d n) = coinVec π 0 ξ := by
  ext ⟨r, c⟩
  rw [liftOp_apply]
  rcases fin2_cases c with rfl | rfl
  · have : slice (e000 d n) 0 = zeroBar d n := by
      ext r'
      simp [e000, zeroBar, PiLp.single_apply, Prod.ext_iff]
    rw [this, hO]
    simp [stateOf]
  · have : slice (e000 d n) 1 = 0 := by
      ext r'
      simp [e000, PiLp.single_apply]
    rw [this, map_zero]
    simp

theorem psiQ_eq {π ε : Fin n → ℝ} (hπ : ∀ k, 0 ≤ π k) (hε0 : ∀ k, 0 ≤ ε k) (hεπ : ∀ k, ε k ≤ π k)
    (ξ : Fin n → EuclideanSpace ℂ (Fin d)) (O : unitary (H d n →L[ℂ] H d n))
    (hO : (O : H d n →L[ℂ] H d n) (zeroBar d n) = stateOf π ξ) :
    psiQ O (coOf π ε) (siOf π ε) = coinVec (ccOf π ε) ε ξ := by
  rw [psiQ, liftOp_e000 _ π ξ hO, coinRot_coinVec]
  congr 1 <;> funext k
  · simp only [Pi.zero_apply, mul_zero, sub_zero]
    exact coOf_mul hπ hε0 hεπ k
  · simp only [Pi.zero_apply, mul_zero, add_zero]
    exact siOf_mul hπ hε0 hεπ k

theorem target_qrs (σ : Fin n → ℝ) (ξ : Fin n → EuclideanSpace ℂ (Fin d)) :
    target (Fin 2) σ ξ (EuclideanSpace.single 1 1) = coinVec 0 σ ξ := by
  ext ⟨r, c⟩
  rcases fin2_cases c with rfl | rfl <;> simp [target, stateOf, PiLp.single_apply]

/-! ## Correctness of `A_QRS` -/

theorem norm2_sq' (a : Fin n → ℝ) : ∑ k, a k ^ 2 = norm2 a ^ 2 := (norm2_sq a).symm

/-- **`A_QRS` succeeds** with the overlap `σᵀε/‖ε‖` when `(2t + 1) arcsin‖ε‖ = π/2`. -/
theorem qrs_solves {π σ : Fin n → ℝ} (h : Admissible π σ) {ε : Fin n → ℝ} (hε0 : ∀ k, 0 ≤ ε k)
    (hεπ : ∀ k, ε k ≤ π k) (hN : 0 < norm2 ε) {t : ℕ}
    (ht : (2 * t + 1) * Real.arcsin (norm2 ε) = Real.pi / 2) {p : ℝ}
    (hp : Real.sqrt p ≤ dotR σ ε / norm2 ε) :
    (qrsAlg d n (coOf π ε) (siOf π ε) (hcsOf h.1 hε0 hεπ) t).Solves π σ p := by
  set N := norm2 ε with hNdef
  have hcs := hcsOf h.1 hε0 hεπ
  refine ⟨Sanity.norm_single_one _, fun ξ O hξ hO => ?_⟩
  have hΨ := psiQ_eq h.1 hε0 hεπ ξ O hO
  have hN1 : N ≤ 1 := by
    have : ∑ k, ε k ^ 2 ≤ 1 := by
      rw [← h.sum_sq_pi]
      exact sum_le_sum fun k _ => pow_le_pow_left₀ (hε0 k) (hεπ k) 2
    rw [hNdef, norm2]
    exact Real.sqrt_le_one.2 this
  have hNsq : ∑ k, ε k ^ 2 = N ^ 2 := norm2_sq' ε
  have hcc : ∑ k, ccOf π ε k ^ 2 = 1 - N ^ 2 := by
    rw [sum_congr rfl fun k _ => ccOf_sq h.1 hε0 hεπ k, sum_sub_distrib, h.sum_sq_pi, hNsq]
  -- the final state is `|g⟩ = |ε^ξ⟩|1⟩/‖ε‖`
  have hfinal : ((qrsAlg d n (coOf π ε) (siOf π ε) hcs t).run (O : H d n →L[ℂ] H d n) : C2 d n) =
      coinVec 0 (fun k => ε k / N) ξ := by
    rw [qrs_run hcs O, hΨ]
    rcases hN1.lt_or_eq with hN1 | hN1
    · -- `‖ε‖ < 1`: amplitude amplification (item ROT2)
      set C := Real.sqrt (1 - N ^ 2) with hC
      have hC0 : 0 < C := Real.sqrt_pos.2 (by nlinarith)
      have hCsq : C ^ 2 = 1 - N ^ 2 := Real.sq_sqrt (by nlinarith)
      set g := coinVec (0 : Fin n → ℝ) (fun k => ε k / N) ξ
      set b := coinVec (fun k => ccOf π ε k / C) (0 : Fin n → ℝ) ξ
      have hg : g ∈ goodSub := fun r => by simp [g]
      have hb : b ∈ (goodSub (d := d) (n := n))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [PiLp.inner_apply]
        refine sum_eq_zero fun ⟨r, c⟩ _ => ?_
        rcases fin2_cases c with rfl | rfl
        · simp [show u (r, 0) = 0 from hu r]
        · simp [b]
      have hg1 : ‖g‖ = 1 := by
        have := norm_sq_coinVec (0 : Fin n → ℝ) (fun k => ε k / N) ξ hξ
        have e : ∑ k, ((0 : Fin n → ℝ) k ^ 2 + (ε k / N) ^ 2) = 1 := by
          simp only [Pi.zero_apply, zero_pow two_ne_zero, zero_add, div_pow]
          rw [← sum_div, hNsq, div_self (pow_ne_zero 2 hN.ne')]
        rw [e] at this
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [this, one_pow])
      have hb1 : ‖b‖ = 1 := by
        have := norm_sq_coinVec (fun k => ccOf π ε k / C) (0 : Fin n → ℝ) ξ hξ
        have e : ∑ k, ((ccOf π ε k / C) ^ 2 + (0 : Fin n → ℝ) k ^ 2) = 1 := by
          simp only [Pi.zero_apply, zero_pow two_ne_zero, add_zero, div_pow]
          rw [← sum_div, hcc, ← hCsq, div_self (pow_ne_zero 2 hC0.ne')]
        rw [e] at this
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [this, one_pow])
      set θ := Real.arcsin N with hθ
      have hsin : Real.sin θ = N := Real.sin_arcsin (by linarith) hN1.le
      have hcos : Real.cos θ = C := by rw [hθ, Real.cos_arcsin]
      have hψ : coinVec (ccOf π ε) ε ξ = (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b := by
        rw [hsin, hcos, coinVec_smul, coinVec_smul, coinVec_add]
        congr 1 <;> funext k
        · simp only [Pi.zero_apply, mul_zero, zero_add]
          field_simp
        · simp only [Pi.zero_apply, mul_zero, add_zero]
          field_simp
      have hrot := (ROT2.rotation_proof ℂ (C2 d n) goodSub g b _ θ hg hb hg1 hb1 hψ).2 t
      rw [hrot, ht, Real.sin_pi_div_two, Real.cos_pi_div_two]
      have e : ((1 : ℝ) : ℂ) • g + ((0 : ℝ) : ℂ) • b = g := by simp
      exact e
    · -- `‖ε‖ = 1`: then `t = 0` and `|Ψ⟩ = |g⟩`
      have ht0 : t = 0 := by
        rw [hN1, Real.arcsin_one] at ht
        have : (2 * (t : ℝ) + 1) = 1 := by nlinarith [Real.pi_pos]
        exact_mod_cast (by linarith : (t : ℝ) = 0)
      have hcc0 : ∀ k, ccOf π ε k = 0 := by
        have h0 : ∑ k, ccOf π ε k ^ 2 = 0 := by rw [hcc, hN1]; ring
        intro k
        have := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (ccOf π ε k)).1 h0 k (mem_univ _)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      subst ht0
      rw [pow_zero, ContinuousLinearMap.one_apply]
      congr 1 <;> funext k
      · exact hcc0 k
      · simp only [hN1, div_one]
  change Real.sqrt p ≤ (⟪target (Fin 2) σ ξ (EuclideanSpace.single 1 1),
    (qrsAlg d n (coOf π ε) (siOf π ε) hcs t).run (O : H d n →L[ℂ] H d n)⟫_ℂ).re
  rw [hfinal, target_qrs, inner_coinVec _ _ _ _ ξ hξ, Complex.ofReal_re]
  refine hp.trans_eq ?_
  rw [dotR, sum_div]
  exact sum_congr rfl fun k _ => by simp only [Pi.zero_apply, mul_zero, zero_add]; ring

/-! ## The parameters and Lemma 3 -/

theorem norm2_mul {a : Fin n → ℝ} {r : ℝ} (hr : 0 ≤ r) : norm2 (fun k => r * a k) = r * norm2 a := by
  rw [norm2, norm2, ← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg r), mul_sum, Real.sqrt_sq hr]
  congr 1
  exact sum_congr rfl fun k _ => by ring

/-- **ORR13 Lemma 3**, with the constant `π/2 + 2`. -/
theorem lemma3_bound (d n : ℕ) [NeZero d] [NeZero n] (π σ : Fin n → ℝ) (p : ℝ) (ε : Fin n → ℝ)
    (h : Admissible π σ) (_hp1 : pMin π σ ≤ p) (_hp2 : p ≤ pMax π σ) (hw : IsWaterFill π σ p ε) :
    ∃ A : Algorithm d n, A.Solves π σ p ∧ (A.T : ℝ) ≤ (Real.pi / 2 + 2) / norm2 ε := by
  obtain ⟨γ, hγ1, -, hpγ, rfl⟩ := hw
  have hγ0 : 0 < γ := h.gammaMin_pos.trans_le hγ1
  set εp := epsVec π σ γ with hεp
  set Np := norm2 εp with hNp
  have hNp0 : 0 < Np := Real.sqrt_pos.2 (h.sum_sq_eps_pos hγ0)
  have hNp1 : Np ≤ 1 := by
    rw [hNp, norm2]
    refine Real.sqrt_le_one.2 ?_
    rw [← h.sum_sq_pi]
    exact sum_le_sum fun k _ => h.epsVec_sq_le hγ0.le k
  set θp := Real.arcsin Np with hθp
  have hθp0 : 0 < θp := Real.arcsin_pos.2 hNp0
  have hθp1 : θp ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsinθp : Real.sin θp = Np := Real.sin_arcsin (by linarith) hNp1
  have hNpθ : Np ≤ θp := hsinθp ▸ (Real.sin_lt hθp0).le
  -- `t = ⌈π/(4θ_p) − 1/2⌉`
  have harg : 0 ≤ Real.pi / (4 * θp) - 1 / 2 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith
  set t := ⌈Real.pi / (4 * θp) - 1 / 2⌉₊ with htdef
  have ht1 : Real.pi / (4 * θp) - 1 / 2 ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) < Real.pi / (4 * θp) - 1 / 2 + 1 := Nat.ceil_lt_add_one harg
  -- `θ̃ = π/(2(2t + 1)) ≤ θ_p`
  set θ := Real.pi / (2 * (2 * t + 1)) with hθdef
  have hθ0 : 0 < θ := by positivity
  have hθle : θ ≤ θp := by
    rw [hθdef, div_le_iff₀ (by positivity)]
    have h4 : Real.pi / (4 * θp) ≤ t + 1 / 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h4
    nlinarith
  have hθπ2 : θ ≤ Real.pi / 2 := hθle.trans hθp1
  have hsin0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hsinle : Real.sin θ ≤ Np :=
    hsinθp ▸ Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθp1 hθle
  -- `ε = rε^p`, `r = sin θ̃/‖ε^p‖`
  set r := Real.sin θ / Np with hr
  have hr0 : 0 < r := div_pos hsin0 hNp0
  have hr1 : r ≤ 1 := (div_le_one hNp0).2 hsinle
  set ε : Fin n → ℝ := fun k => r * εp k with hεdef
  have hε0 : ∀ k, 0 ≤ ε k := fun k => mul_nonneg hr0.le (h.epsVec_nonneg hγ0.le k)
  have hεπ : ∀ k, ε k ≤ π k := fun k =>
    (mul_le_of_le_one_left (h.epsVec_nonneg hγ0.le k) hr1).trans (epsVec_le_pi γ k)
  have hN : norm2 ε = Real.sin θ := by
    rw [hεdef, norm2_mul hr0.le, hr, div_mul_cancel₀ _ hNp0.ne']
  have harcsin : Real.arcsin (norm2 ε) = θ := by
    rw [hN]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) hθπ2
  have ht : (2 * t + 1) * Real.arcsin (norm2 ε) = Real.pi / 2 := by
    rw [harcsin, hθdef]
    field_simp
  -- `σᵀε/‖ε‖ = σᵀε^p/‖ε^p‖ = √p`
  have hdot0 : 0 ≤ dotR σ εp :=
    sum_nonneg fun k _ => mul_nonneg (h.2.1 k).le (h.epsVec_nonneg hγ0.le k)
  have hsqrt : Real.sqrt p = dotR σ εp / Np := by
    rw [← hpγ, pOf, Real.sqrt_sq (div_nonneg hdot0 hNp0.le)]
  have hratio : dotR σ ε / norm2 ε = Real.sqrt p := by
    rw [hsqrt, hεdef, norm2_mul hr0.le]
    have : dotR σ (fun k => r * εp k) = r * dotR σ εp := by
      rw [dotR, dotR, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [this, mul_div_mul_left _ _ hr0.ne']
  refine ⟨qrsAlg d n (coOf π ε) (siOf π ε) (hcsOf h.1 hε0 hεπ) t,
    qrs_solves h hε0 hεπ (hN ▸ hsin0) ht hratio.ge, ?_⟩
  -- `2t + 1 ≤ (π/2 + 2)/‖ε^p‖`
  show ((2 * t + 1 : ℕ) : ℝ) ≤ (Real.pi / 2 + 2) / Np
  push_cast
  rw [le_div_iff₀ hNp0]
  have h1 : (2 * t + 1 : ℝ) ≤ Real.pi / (2 * θp) + 2 := by
    have : Real.pi / (2 * θp) = 2 * (Real.pi / (4 * θp)) := by field_simp; ring
    rw [this]
    linarith
  have h2 : Real.pi / (2 * θp) * Np ≤ Real.pi / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  nlinarith

/-- **ORR13 Lemma 3.** -/
theorem lemma3 : Lemma3 :=
  ⟨Real.pi / 2 + 2, fun d n _ _ π σ p ε h hp1 hp2 hw => lemma3_bound d n π σ p ε h hp1 hp2 hw⟩

/-- **ORR13 Theorem 1**, `p ∈ [p_min, p_max]`: `Θ(1/‖ε^p‖₂)` with `c = 1` and `C = π/2 + 2`. -/
theorem theorem1Theta : Theorem1Theta :=
  ⟨1, Real.pi / 2 + 2, one_pos, fun d n _ _ π σ p ε h hp1 hp2 hw =>
    ⟨lemma3_bound d n π σ p ε h hp1 hp2 hw, fun A hA => lemma2 d n π σ p ε h hp1 hp2 hw A hA⟩⟩

end

end QCertBench.QREJSAMP
