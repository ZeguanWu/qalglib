import QCertBench.LCHS.Contour

/-!
# LCHS: ALL23 Theorem 1

The source's proof (supplement, (S9)–(S14)) with its local steps filled in:
* `theorem1_pos`, for `H`, `L` Hermitian, bounded, with `L ⪰ λ₀ > 0` everywhere:
  - `W(t) = ∫ V(t; k)/(π(1 + k²)) dk` converges absolutely (S9) and `W(0) = I`;
  - the truncations `W_R(t) = ∫_{−R}^{R}` are differentiated under the (finite) integral
    (`hasDerivAt_WR`), and `W_R' = −iHW_R + L(P_R/π − W_R)` (`deriv_WR_eq`), which is (S11)–(S12):
    `−ik/(π(1+k²)) = π⁻¹(1 + ik)⁻¹ − 1/(π(1+k²))`;
  - `W_R' → −(L + iH)W` uniformly on `t > δ`, by the tail of the Cauchy weight and Lemma 5's
    estimate, uniform in `t ≥ δ` (`norm_pvTrunc_le`); this is the exchange of the principal value
    and `d/dt` that ALL23 assert (issue LCHS-2). Mathlib's `hasDerivAt_of_tendstoUniformlyOn`
    gives (S13) for `t > 0`, and the limit of the derivative at `0` gives it on `[0, ∞)`;
  - uniqueness (`TORDERED`) gives `W = 𝒯e^{−∫(L + iH)}` (S14);
* `theorem1_psd`: `L ⪰ 0`, by `L + εI` with `ε → 0` (issue LCHS-1): the left side becomes
  `e^{−εt}𝒯e^{−∫A}`, each propagator `e^{−iεkt}V(t; k)`, and dominated convergence (bound
  `1/(π(1+k²))`) gives the limit;
* `theorem1`: the statement's `Theorem1`, through `A` clamped to `[0, T]` (`texp_congr`);
* `decomposition`, `shift`: the statement's other two claims.
-/

namespace QCertBench.LCHS

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
open QCertBench.TORDERED

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H L : ℝ → Matrix ι ι ℂ}

/-! ### The decomposition and the parts -/

omit [Fintype ι] [DecidableEq ι] in
theorem lPart_isHermitian (M : Matrix ι ι ℂ) : (lPart M).IsHermitian := by
  rw [IsHermitian, lPart, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
    add_comm]
  congr 1
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem hPart_isHermitian (M : Matrix ι ι ℂ) : (hPart M).IsHermitian := by
  rw [IsHermitian, hPart, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have h : star ((2 * Complex.I)⁻¹) = -(2 * Complex.I)⁻¹ := by
    rw [star_inv₀, star_mul', Complex.star_def, Complex.conj_I]
    simp [Complex.ext_iff]
  rw [h, neg_smul, ← smul_neg, neg_sub]

omit [Fintype ι] [DecidableEq ι] in
theorem lPart_add_I_hPart (M : Matrix ι ι ℂ) : lPart M + Complex.I • hPart M = M := by
  rw [lPart, hPart, smul_smul]
  have h : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
    field_simp
  rw [h, ← smul_add]
  rw [show M + Mᴴ + (M - Mᴴ) = (2 : ℂ) • M by rw [two_smul]; abel, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem decomposition : Decomposition ι := fun M =>
  ⟨(lPart_add_I_hPart M).symm, lPart_isHermitian M, hPart_isHermitian M⟩

theorem norm_lPart_le (M : Matrix ι ι ℂ) : ‖lPart M‖ ≤ ‖M‖ := by
  rw [lPart, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [l2_opNorm_conjTranspose]
  norm_num
  linarith [norm_nonneg M]

theorem norm_hPart_le (M : Matrix ι ι ℂ) : ‖hPart M‖ ≤ ‖M‖ := by
  rw [hPart, norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [l2_opNorm_conjTranspose, norm_inv, norm_mul, Complex.norm_I]
  norm_num
  linarith [norm_nonneg M]

omit [Fintype ι] in
theorem real_smul_one_isHermitian (c : ℝ) : ((c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

/-! ### The propagators for real `k` -/

/-- The Hamiltonian `H + kL` gives the anti-Hermitian generator `−i(H + kL)`. -/
noncomputable def simGen (H L : ℝ → Matrix ι ι ℂ) (k s : ℝ) : Matrix ι ι ℂ :=
  -(Complex.I • (H s + (k : ℂ) • L s))

omit [Fintype ι] [DecidableEq ι] in
theorem simGen_anti (hHh : ∀ s, (H s).IsHermitian) (hLh : ∀ s, (L s).IsHermitian) (k s : ℝ) :
    (simGen H L k s)ᴴ = -simGen H L k s := by
  rw [simGen, conjTranspose_neg, conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
    (hHh s).eq, (hLh s).eq, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_simGen (hH : Continuous H) (hL : Continuous L) (k : ℝ) :
    Continuous (simGen H L k) := by
  unfold simGen
  fun_prop

theorem norm_hamSim_le_one (hH : Continuous H) (hL : Continuous L)
    (hHh : ∀ s, (H s).IsHermitian) (hLh : ∀ s, (L s).IsHermitian) (k t : ℝ) :
    ‖hamSim H L k t‖ ≤ 1 :=
  norm_le_one_of_star_mul_self
    (star_texp_mul_texp (continuous_simGen hH hL k) (simGen_anti hHh hLh k) 0 t)

theorem continuous_cauchyWeight : Continuous cauchyWeight := by
  unfold cauchyWeight
  refine Continuous.inv₀ (by fun_prop) fun k => ?_
  positivity

theorem cauchyWeight_le_one (k : ℝ) : cauchyWeight k ≤ 1 := by
  rw [cauchyWeight]
  refine inv_le_one_of_one_le₀ ?_
  have h1 : 1 ≤ 1 + k ^ 2 := by nlinarith [sq_nonneg k]
  have h2 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  nlinarith

theorem norm_weight_smul_le {X : Matrix ι ι ℂ} (hX : ‖X‖ ≤ 1) (k : ℝ) :
    ‖cauchyWeight k • X‖ ≤ cauchyWeight k := by
  rw [norm_smul, Real.norm_of_nonneg (cauchyWeight_pos k).le]
  exact (mul_le_mul_of_nonneg_left hX (cauchyWeight_pos k).le).trans_eq (mul_one _)

/-! ### `W` and its truncations -/

section W

variable (hH : Continuous H) (hL : Continuous L) (hHh : ∀ s, (H s).IsHermitian)
  (hLh : ∀ s, (L s).IsHermitian)
include hH hL hHh hLh

omit hHh hLh in
theorem continuous_weighted {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun k : ℝ => cauchyWeight k • hamSim H L k t :=
  continuous_cauchyWeight.smul (continuous_hamSim_k hH hL ht)

/-- (S9): the integral converges absolutely. -/
theorem integrable_weighted {t : ℝ} (ht : 0 ≤ t) :
    Integrable fun k : ℝ => cauchyWeight k • hamSim H L k t :=
  integrable_cauchyWeight.mono' (continuous_weighted hH hL ht).aestronglyMeasurable
    (ae_of_all _ fun k => norm_weight_smul_le (norm_hamSim_le_one hH hL hHh hLh k t) k)

theorem continuousOn_W :
    ContinuousOn (fun t => ∫ k : ℝ, cauchyWeight k • hamSim H L k t) (Ici 0) := by
  refine continuousOn_of_dominated (bound := cauchyWeight)
    (fun t ht => (continuous_weighted hH hL ht).aestronglyMeasurable)
    (fun t _ => ae_of_all _ fun k => norm_weight_smul_le (norm_hamSim_le_one hH hL hHh hLh k t) k)
    integrable_cauchyWeight (ae_of_all _ fun k => ?_)
  exact ((continuous_texp (continuous_simGen hH hL k) 0).const_smul (cauchyWeight k)).continuousOn

omit hHh hLh in
/-- `W(0) = I`, by the normalization of the Cauchy density. -/
theorem W_zero : ∫ k : ℝ, cauchyWeight k • hamSim H L k 0 = 1 := by
  have h : ∀ k : ℝ, hamSim H L k 0 = 1 := fun k => texp_self (continuous_simGen hH hL k) 0
  simp_rw [h]
  rw [integral_smul_const, integral_cauchyWeight, one_smul]

/-- The tail: `‖W(t) − W_R(t)‖ ≤ 1 − ∫_{−R}^{R} 1/(π(1+k²))`. -/
theorem norm_W_sub_WR_le {t R : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) :
    ‖(∫ k : ℝ, cauchyWeight k • hamSim H L k t) -
        ∫ k in (-R)..R, cauchyWeight k • hamSim H L k t‖ ≤
      1 - ∫ k in (-R)..R, cauchyWeight k := by
  have hg := integrable_weighted hH hL hHh hLh ht
  have hRR : -R ≤ R := by linarith
  rw [← integral_add_compl (measurableSet_Ioc (a := -R) (b := R)) hg,
    intervalIntegral.integral_of_le hRR, add_sub_cancel_left]
  have hc := integral_add_compl (measurableSet_Ioc (a := -R) (b := R)) integrable_cauchyWeight
  rw [integral_cauchyWeight] at hc
  rw [intervalIntegral.integral_of_le hRR]
  refine (norm_integral_le_of_norm_le integrable_cauchyWeight.integrableOn
    (ae_of_all _ fun k => norm_weight_smul_le (norm_hamSim_le_one hH hL hHh hLh k t) k)).trans
    (le_of_eq (by linarith))

/-- Differentiation under the finite integral `∫_{−R}^{R}`. -/
theorem hasDerivAt_WR {B : ℝ} (hB : ∀ s, ‖H s‖ ≤ B ∧ ‖L s‖ ≤ B) (R : ℝ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) :
    HasDerivAt (fun t => ∫ k in (-R)..R, cauchyWeight k • hamSim H L k t)
      (∫ k in (-R)..R, cauchyWeight k • (simGen H L k t₀ * hamSim H L k t₀)) t₀ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  have hs : Ioi (0 : ℝ) ∈ 𝓝 t₀ := Ioi_mem_nhds ht₀
  have hcont' : Continuous fun k : ℝ =>
      cauchyWeight k • (simGen H L k t₀ * hamSim H L k t₀) := by
    refine continuous_cauchyWeight.smul (Continuous.mul ?_ (continuous_hamSim_k hH hL ht₀.le))
    unfold simGen
    fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t k => cauchyWeight k • hamSim H L k t)
    (F' := fun t k => cauchyWeight k • (simGen H L k t * hamSim H L k t))
    (bound := fun _ => B + |R| * B) hs
    (Filter.eventually_of_mem hs fun x hx =>
      (continuous_weighted hH hL (le_of_lt hx)).aestronglyMeasurable)
    ((continuous_weighted hH hL ht₀.le).intervalIntegrable _ _)
    hcont'.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · refine ae_of_all _ fun k hk x _ => ?_
    have hkR : |k| ≤ |R| := by
      rcases (mem_uIoc.1 hk) with h | h
      · exact abs_le.2 ⟨by linarith [le_abs_self R, neg_abs_le R, neg_le_abs R, h.1],
          by linarith [le_abs_self R, neg_abs_le R, neg_le_abs R, h.2]⟩
      · exact abs_le.2 ⟨by linarith [le_abs_self R, neg_abs_le R, neg_le_abs R, h.1],
          by linarith [le_abs_self R, neg_abs_le R, neg_le_abs R, h.2]⟩
    rw [norm_smul, Real.norm_of_nonneg (cauchyWeight_pos k).le]
    have hG : ‖simGen H L k x‖ ≤ B + |R| * B := by
      rw [simGen, norm_neg, norm_smul, Complex.norm_I, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul hkR (hB x).2 (norm_nonneg _) (abs_nonneg R)
      linarith [(hB x).1]
    have hGV : ‖simGen H L k x * hamSim H L k x‖ ≤ B + |R| * B :=
      (norm_mul_le _ _).trans ((mul_le_mul hG (norm_hamSim_le_one hH hL hHh hLh k x)
        (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    calc cauchyWeight k * ‖simGen H L k x * hamSim H L k x‖ ≤ 1 * (B + |R| * B) :=
          mul_le_mul (cauchyWeight_le_one k) hGV (norm_nonneg _) zero_le_one
      _ = B + |R| * B := one_mul _
  · exact ae_of_all _ fun k _ x _ =>
      (hasDerivAt_texp (continuous_simGen hH hL k) 0 x).const_smul (cauchyWeight k)

end W

/-- `−ik/(π(1+k²)) = π⁻¹(1 + ik)⁻¹ − 1/(π(1+k²))`, the scalar identity behind (S11). -/
theorem weight_identity (k : ℝ) :
    (cauchyWeight k : ℂ) * (-(Complex.I * k)) =
      (Real.pi : ℂ)⁻¹ * (1 + Complex.I * k)⁻¹ - (cauchyWeight k : ℂ) := by
  have h1 : (1 : ℂ) + Complex.I * k ≠ 0 := one_add_I_mul_ne_zero k
  have h2 : (1 : ℂ) - Complex.I * k ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hk : (1 : ℂ) + (k : ℂ) ^ 2 = (1 + Complex.I * k) * (1 - Complex.I * k) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [cauchyWeight, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_pow, hk]
  field_simp
  ring_nf

/-- (S11)–(S12) in truncated form: `W_R' = −iH W_R + L(π⁻¹ P_R − W_R)`. -/
theorem deriv_WR_eq (hH : Continuous H) (hL : Continuous L) {t R : ℝ} (ht : 0 ≤ t) :
    ∫ k in (-R)..R, cauchyWeight k • (simGen H L k t * hamSim H L k t) =
      -(Complex.I • H t) * (∫ k in (-R)..R, cauchyWeight k • hamSim H L k t) +
        L t * ((Real.pi : ℂ)⁻¹ • pvTrunc H L t R -
          ∫ k in (-R)..R, cauchyWeight k • hamSim H L k t) := by
  have hV := continuous_hamSim_k hH hL ht
  have hcw : Continuous fun k : ℝ => cauchyWeight k • hamSim H L k t :=
    continuous_cauchyWeight.smul hV
  have hpv : Continuous fun k : ℝ => (1 + Complex.I * k)⁻¹ • hamSim H L k t :=
    continuous_pv_integrand hH hL ht
  have hmul : ∀ (X : Matrix ι ι ℂ) {f : ℝ → Matrix ι ι ℂ}, Continuous f →
      ∫ k in (-R)..R, X * f k = X * ∫ k in (-R)..R, f k := fun X f hf =>
    (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ) X).intervalIntegral_comp_comm
      (hf.intervalIntegrable _ _)
  have hpt : ∀ k : ℝ, cauchyWeight k • (simGen H L k t * hamSim H L k t) =
      -(Complex.I • H t) * (cauchyWeight k • hamSim H L k t) +
        L t * ((Real.pi : ℂ)⁻¹ • ((1 + Complex.I * k)⁻¹ • hamSim H L k t) -
          cauchyWeight k • hamSim H L k t) := by
    intro k
    have hw := weight_identity k
    simp only [simGen, ← Complex.coe_smul, Matrix.neg_mul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_sub]
    linear_combination (norm := module) hw • (L t * hamSim H L k t)
  have hc1 : Continuous fun k : ℝ => -(Complex.I • H t) * (cauchyWeight k • hamSim H L k t) :=
    continuous_const.mul hcw
  have hc3 : Continuous fun k : ℝ =>
      (Real.pi : ℂ)⁻¹ • ((1 + Complex.I * k)⁻¹ • hamSim H L k t) :=
    hpv.const_smul ((Real.pi : ℂ)⁻¹)
  have hc2 : Continuous fun k : ℝ => L t * ((Real.pi : ℂ)⁻¹ •
      ((1 + Complex.I * k)⁻¹ • hamSim H L k t) - cauchyWeight k • hamSim H L k t) :=
    continuous_const.mul (hc3.sub hcw)
  rw [intervalIntegral.integral_congr (fun k _ => hpt k),
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    hmul _ hcw, hmul (L t) (f := fun k : ℝ => (Real.pi : ℂ)⁻¹ •
      ((1 + Complex.I * k)⁻¹ • hamSim H L k t) - cauchyWeight k • hamSim H L k t) (hc3.sub hcw),
    intervalIntegral.integral_sub (hc3.intervalIntegrable _ _) (hcw.intervalIntegrable _ _),
    intervalIntegral.integral_smul, pvTrunc]

/-! ### Uniform convergence and (S13)–(S14) for `L ⪰ λ₀ > 0` -/

theorem tendstoUniformlyOn_of_bound {F : ℝ → ℝ → Matrix ι ι ℂ} {f : ℝ → Matrix ι ι ℂ}
    {s : Set ℝ} {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ᶠ R in atTop, ∀ t ∈ s, ‖F R t - f t‖ ≤ e R) :
    TendstoUniformlyOn F f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hb, he.eventually (gt_mem_nhds hε)] with R hR hR' t ht
  rw [dist_eq_norm, norm_sub_rev]
  exact (hR t ht).trans_lt hR'

theorem tendsto_tail :
    Tendsto (fun R : ℝ => 1 - ∫ k in (-R)..R, cauchyWeight k) atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral integrable_cauchyWeight tendsto_neg_atTop_atBot
    tendsto_id
  rw [integral_cauchyWeight] at h
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- **Theorem 1 for `L ⪰ λ₀ > 0`**, ALL23 (S9)–(S14), for `H`, `L` Hermitian and bounded. -/
theorem theorem1_pos (hH : Continuous H) (hL : Continuous L) (hHh : ∀ s, (H s).IsHermitian)
    (hLh : ∀ s, (L s).IsHermitian) {B lam0 : ℝ} (hB : ∀ s, ‖H s‖ ≤ B ∧ ‖L s‖ ≤ B)
    (hlam : 0 < lam0) (hpos : ∀ s, (L s - (lam0 : ℂ) • 1).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    texp (fun s => -(L s + Complex.I • H s)) 0 t =
      ∫ k : ℝ, cauchyWeight k • hamSim H L k t := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  set W : ℝ → Matrix ι ι ℂ := fun t => ∫ k : ℝ, cauchyWeight k • hamSim H L k t with hW
  set WR : ℝ → ℝ → Matrix ι ι ℂ :=
    fun R t => ∫ k in (-R)..R, cauchyWeight k • hamSim H L k t with hWR
  set D : ℝ → ℝ → Matrix ι ι ℂ :=
    fun R t => ∫ k in (-R)..R, cauchyWeight k • (simGen H L k t * hamSim H L k t) with hD
  set A : ℝ → Matrix ι ι ℂ := fun s => L s + Complex.I • H s with hA
  have hAc : Continuous A := by
    rw [hA]
    fun_prop
  have hAb : ∀ s, ‖A s‖ ≤ 2 * B := fun s => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    linarith [(hB s).1, (hB s).2]
  -- (S13): `W' = −AW` for `t > 0`
  have hderiv : ∀ t₀, 0 < t₀ → HasDerivAt W (-A t₀ * W t₀) t₀ := by
    intro t₀ ht₀
    have hδ : 0 < t₀ / 2 := by positivity
    refine hasDerivAt_of_tendstoUniformlyOn (f := WR) (f' := D) (g := W)
      (g' := fun t => -A t * W t) (l := atTop) (s := Ioi (t₀ / 2)) isOpen_Ioi ?_ ?_ ?_
      (show t₀ ∈ Ioi (t₀ / 2) from by rw [mem_Ioi]; linarith)
    · refine tendstoUniformlyOn_of_bound
        (e := fun R => 2 * B * (1 - ∫ k in (-R)..R, cauchyWeight k) +
          Real.pi⁻¹ * B * (Real.pi * Real.exp (-(lam0 * (t₀ / 2) * R * Real.sin (theta0 R))) +
            2 * theta0 R)) ?_ ?_
      · have h1 := tendsto_tail.const_mul (2 * B)
        have h2 := (tendsto_bound (mul_pos hlam hδ)).const_mul (Real.pi⁻¹ * B)
        simpa using h1.add h2
      · filter_upwards [eventually_gt_atTop 0] with R hR t htδ
        rw [mem_Ioi] at htδ
        have ht0 : 0 ≤ t := (hδ.trans htδ).le
        have hiden : D R t - -A t * W t =
            -A t * (WR R t - W t) + (Real.pi : ℂ)⁻¹ • (L t * pvTrunc H L t R) := by
          simp only [hD, hWR, hA]
          rw [deriv_WR_eq hH hL ht0]
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_smul, neg_add]
          abel
        rw [hiden]
        have e1 : ‖-A t * (WR R t - W t)‖ ≤ 2 * B * (1 - ∫ k in (-R)..R, cauchyWeight k) := by
          rw [Matrix.neg_mul, norm_neg]
          refine (norm_mul_le _ _).trans (mul_le_mul (hAb t) ?_ (norm_nonneg _) (by linarith))
          rw [norm_sub_rev]
          exact norm_W_sub_WR_le hH hL hHh hLh ht0 hR.le
        have e2 : ‖(Real.pi : ℂ)⁻¹ • (L t * pvTrunc H L t R)‖ ≤ Real.pi⁻¹ * B *
            (Real.pi * Real.exp (-(lam0 * (t₀ / 2) * R * Real.sin (theta0 R))) +
              2 * theta0 R) := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
            mul_assoc]
          refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul (hB t).2
            (norm_pvTrunc_le hH hL ht0 hR (fun s _ => hHh s) (fun s _ => hpos s)
              (mul_pos hlam hδ).le (mul_le_mul_of_nonneg_left htδ.le hlam.le))
            (norm_nonneg _) hB0)) (inv_nonneg.2 Real.pi_pos.le)
        exact (norm_add_le _ _).trans (add_le_add e1 e2)
    · exact Eventually.of_forall fun R x hx =>
        hasDerivAt_WR hH hL hHh hLh hB R (hδ.trans hx)
    · intro x hx
      exact intervalIntegral_tendsto_integral
        (integrable_weighted hH hL hHh hLh (hδ.trans hx).le) tendsto_neg_atTop_atBot tendsto_id
  have hcontW : ContinuousOn W (Ici 0) := continuousOn_W hH hL hHh hLh
  have hW0 : W 0 = 1 := W_zero hH hL
  -- the right derivative at `0`, from the limit of the derivative
  have hd0 : HasDerivWithinAt W (-A 0 * W 0) (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt)
      ((hcontW 0 (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
    have hgc : ContinuousWithinAt (fun t => -A t * W t) (Ici 0) 0 :=
      (hAc.neg.continuousAt.continuousWithinAt).mul (hcontW 0 (mem_Ici.2 le_rfl))
    refine ((hgc.mono Ioi_subset_Ici_self).tendsto).congr'
      (eventually_nhdsWithin_of_forall fun x hx => ?_)
    exact ((hderiv x hx).deriv).symm
  -- (S14) and uniqueness
  have hsol : SolvesOn 0 t (fun s => -A s) 0 W := by
    intro r hr
    rcases hr.1.eq_or_lt with h0 | hpos'
    · subst h0
      simpa using hd0.mono Icc_subset_Ici_self
    · simpa using (hderiv r hpos').hasDerivWithinAt
  exact (eq_texp_of_solvesOn hAc.neg (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩) hW0 hsol t
    ⟨ht, le_rfl⟩).symm

/-! ### `λ₀ → 0` (issue LCHS-1) -/

theorem norm_cexp_I_mul (k e t : ℝ) :
    ‖Complex.exp (-(Complex.I * k * e) * t)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- **Theorem 1 for `L ⪰ 0`**: Theorem 1 for `L + εI ⪰ ε` and `ε → 0`, by dominated convergence. -/
theorem theorem1_psd (hH : Continuous H) (hL : Continuous L) (hHh : ∀ s, (H s).IsHermitian)
    (hLh : ∀ s, (L s).IsHermitian) {B : ℝ} (hB : ∀ s, ‖H s‖ ≤ B ∧ ‖L s‖ ≤ B)
    (hpsd : ∀ s, (L s).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    texp (fun s => -(L s + Complex.I • H s)) 0 t =
      ∫ k : ℝ, cauchyWeight k • hamSim H L k t := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεle : ∀ n, ε n ≤ 1 := fun n => by
    rw [hε, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set G : ℝ → Matrix ι ι ℂ := fun s => -(L s + Complex.I • H s) with hG
  have hGc : Continuous G := by
    rw [hG]
    fun_prop
  set X := texp G 0 t with hX
  set V : ℝ → Matrix ι ι ℂ := fun k => hamSim H L k t with hV
  have key : ∀ n, Complex.exp (-((ε n : ℝ) : ℂ) * t) • X = ∫ k : ℝ, cauchyWeight k •
      (Complex.exp (-(Complex.I * k * ε n) * t) • V k) := by
    intro n
    set Ln : ℝ → Matrix ι ι ℂ := fun s => L s + ((ε n : ℝ) : ℂ) • 1 with hLn
    have hLnc : Continuous Ln := hL.add continuous_const
    have hLnh : ∀ s, (Ln s).IsHermitian := fun s => (hLh s).add (real_smul_one_isHermitian _)
    have hLnb : ∀ s, ‖H s‖ ≤ B + 1 ∧ ‖Ln s‖ ≤ B + 1 := fun s => by
      refine ⟨by linarith [(hB s).1], (norm_add_le _ _).trans ?_⟩
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hεpos n).le]
      have := mul_le_mul (hεle n) (norm_one_le (ι := ι)) (norm_nonneg _) zero_le_one
      linarith [(hB s).2]
    have hLnpos : ∀ s, (Ln s - ((ε n : ℝ) : ℂ) • 1).PosSemidef := fun s => by
      simpa [hLn] using hpsd s
    have h := theorem1_pos hH hLnc hHh hLnh hLnb (hεpos n) hLnpos ht
    have hl : texp (fun s => -(Ln s + Complex.I • H s)) 0 t =
        Complex.exp (-((ε n : ℝ) : ℂ) * t) • X := by
      rw [hX, ← texp_add_smul_one hGc]
      congr 1
      funext s
      simp only [hLn, hG]
      module
    have hr : ∀ k : ℝ, hamSim H Ln k t =
        Complex.exp (-(Complex.I * k * ε n) * t) • V k := by
      intro k
      show hamSim H Ln k t = Complex.exp (-(Complex.I * k * ε n) * t) • hamSim H L k t
      have := texp_add_smul_one (G := fun s => -(Complex.I • (H s + (k : ℂ) • L s)))
        (continuous_simGen hH hL k) (-(Complex.I * k * ε n)) t
      rw [hamSim, hamSim, ← this]
      congr 1
      funext s
      simp only [hLn]
      module
    rw [hl] at h
    simp_rw [hr] at h
    exact h
  have hlimL : Tendsto (fun n => Complex.exp (-((ε n : ℝ) : ℂ) * t) • X) atTop (𝓝 X) := by
    have h1 : Tendsto (fun n => Complex.exp (-((ε n : ℝ) : ℂ) * t)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n => -((ε n : ℝ) : ℂ) * t) atTop (𝓝 (-((0 : ℝ) : ℂ) * t)) :=
        (((Complex.continuous_ofReal.tendsto 0).comp hεlim).neg).mul_const _
      simpa using h0.cexp
    simpa using h1.smul_const X
  have hlimR : Tendsto (fun n => ∫ k : ℝ, cauchyWeight k •
      (Complex.exp (-(Complex.I * k * ε n) * t) • V k)) atTop
      (𝓝 (∫ k : ℝ, cauchyWeight k • V k)) := by
    have hVc : Continuous V := continuous_hamSim_k hH hL ht
    have hVb : ∀ k, ‖V k‖ ≤ 1 := fun k => norm_hamSim_le_one hH hL hHh hLh k t
    refine tendsto_integral_filter_of_dominated_convergence cauchyWeight
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ae_of_all _ fun k => ?_)
      integrable_cauchyWeight (ae_of_all _ fun k => ?_)
    · have hc : Continuous fun k : ℝ =>
          cauchyWeight k • (Complex.exp (-(Complex.I * k * ε n) * t) • V k) := by
        refine continuous_cauchyWeight.smul
          (Continuous.smul (f := fun k : ℝ => Complex.exp (-(Complex.I * k * ε n) * t)) ?_ hVc)
        exact Complex.continuous_exp.comp (by fun_prop)
      exact hc.aestronglyMeasurable
    · refine norm_weight_smul_le ?_ k
      rw [norm_smul, norm_cexp_I_mul, one_mul]
      exact hVb k
    · have h0 : Tendsto (fun n => -(Complex.I * k * ((ε n : ℝ) : ℂ)) * t) atTop
          (𝓝 (-(Complex.I * k * ((0 : ℝ) : ℂ)) * t)) :=
        ((((Complex.continuous_ofReal.tendsto 0).comp hεlim).const_mul (Complex.I * k)).neg).mul_const _
      have h1 : Tendsto (fun n => Complex.exp (-(Complex.I * k * ((ε n : ℝ) : ℂ)) * t)) atTop
          (𝓝 1) := by
        simpa using h0.cexp
      have h2 := (h1.smul_const (V k)).const_smul (cauchyWeight k)
      simpa using h2
  exact tendsto_nhds_unique hlimL (hlimR.congr fun n => (key n).symm)

/-! ### The statement's `Theorem1` and `Shift` -/

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_lPart {A : ℝ → Matrix ι ι ℂ} (hA : Continuous A) :
    Continuous fun s => lPart (A s) := by
  unfold lPart
  exact (hA.add hA.matrix_conjTranspose).const_smul ((2 : ℂ)⁻¹)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_hPart {A : ℝ → Matrix ι ι ℂ} (hA : Continuous A) :
    Continuous fun s => hPart (A s) := by
  unfold hPart
  exact (hA.sub hA.matrix_conjTranspose).const_smul ((2 * Complex.I)⁻¹)

/-- **ALL23 Theorem 1**: through `A` clamped to `[0, T]`, which is bounded, satisfies `L ⪰ 0`
everywhere and has the same propagators on `[0, T]`. -/
theorem theorem1 : Theorem1 ι := by
  intro T A hA hL t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  set Ac : ℝ → Matrix ι ι ℂ := fun s => A (max 0 (min s T)) with hAc
  have hclamp : ∀ s, max 0 (min s T) ∈ Icc 0 T := fun s =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hAcc : Continuous Ac := hA.comp (continuous_const.max (continuous_id.min continuous_const))
  have hAceq : ∀ s ∈ Icc 0 T, Ac s = A s := fun s hs => by
    simp only [hAc, min_eq_left hs.2, max_eq_right hs.1]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hA.continuousOn
  have hAcb : ∀ s, ‖Ac s‖ ≤ B := fun s => hB _ (hclamp s)
  have hcore := theorem1_psd (H := fun s => hPart (Ac s)) (L := fun s => lPart (Ac s))
    (continuous_hPart hAcc) (continuous_lPart hAcc) (fun s => hPart_isHermitian _)
    (fun s => lPart_isHermitian _) (B := B)
    (fun s => ⟨(norm_hPart_le _).trans (hAcb s), (norm_lPart_le _).trans (hAcb s)⟩)
    (fun s => hL _ (hclamp s)) ht.1
  simp only [lPart_add_I_hPart] at hcore
  have hgen : ∀ k : ℝ, hamSim (fun s => hPart (Ac s)) (fun s => lPart (Ac s)) k t =
      hamSim (fun s => hPart (A s)) (fun s => lPart (A s)) k t := fun k =>
    texp_congr (continuous_simGen (continuous_hPart hAcc) (continuous_lPart hAcc) k)
      (continuous_simGen (continuous_hPart hA) (continuous_lPart hA) k) ⟨le_rfl, hT⟩
      (fun r hr => by simp only [simGen, hAceq r hr]) t ht
  have hev : texp (fun s => -Ac s) 0 t = evol A t :=
    texp_congr hAcc.neg hA.neg ⟨le_rfl, hT⟩ (fun r hr => by simp only [Pi.neg_apply, hAceq r hr]) t ht
  refine ⟨integrable_weighted (continuous_hPart hA) (continuous_lPart hA)
    (fun s => hPart_isHermitian _) (fun s => lPart_isHermitian _) ht.1, ?_⟩
  rw [← hev, hcore]
  simp_rw [hgen]

/-- A Hermitian `M` with `‖M‖ ≤ B` has `M + BI ⪰ 0`. -/
theorem posSemidef_add_of_norm_le {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {B : ℝ}
    (hB : ‖M‖ ≤ B) : (M + (B : ℂ) • 1).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hM.add (real_smul_one_isHermitian B))
    fun w => ?_
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.nonneg_iff]
  have him := im_dotProduct_hermitian hM w
  have hw := im_dotProduct_self w
  set v : EuclideanSpace ℂ ι := WithLp.toLp 2 w with hv
  have h1 := inner_toEuclideanCLM_self M v
  have h3 := norm_sq_eq_dotProduct v
  simp only [hv, WithLp.ofLp_toLp] at h1 h3
  have h2 : ‖inner ℂ v (toEuclideanCLM (n := ι) (𝕜 := ℂ) M v)‖ ≤ ‖M‖ * ‖v‖ ^ 2 := by
    calc _ ≤ ‖v‖ * ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) M v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖M‖ * ‖v‖) := mul_le_mul_of_nonneg_left (by
          simpa [l2_opNorm_toEuclideanCLM] using
            (toEuclideanCLM (n := ι) (𝕜 := ℂ) M).le_opNorm v) (norm_nonneg _)
      _ = ‖M‖ * ‖v‖ ^ 2 := by ring
  rw [hv, h1, h3] at h2
  have hre := (Complex.abs_re_le_norm (star w ⬝ᵥ (M *ᵥ w))).trans h2
  have hww : 0 ≤ (star w ⬝ᵥ w).re := by rw [← h3]; positivity
  have hq := (abs_le.1 hre).1
  have hBM := mul_le_mul_of_nonneg_right hB hww
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, him, hw, zero_mul, mul_zero, sub_zero, add_zero]
  exact ⟨by linarith, trivial⟩

theorem shift : Shift ι := by
  intro A hA
  refine ⟨fun c => ⟨fun s => ⟨?_, ?_⟩, fun t => ?_⟩, fun T => ?_⟩
  · rw [lPart, lPart, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
    module
  · rw [hPart, hPart, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
    congr 1
    abel
  · have h := texp_add_smul_one (G := fun s => -A s) hA.neg (-(c : ℂ)) t
    have hg : (fun s => -A s + (-(c : ℂ)) • (1 : Matrix ι ι ℂ)) =
        fun s => -(A s + (c : ℂ) • 1) := by
      funext s
      rw [neg_smul, neg_add]
    rw [hg] at h
    rw [evol, evol, h, ← Complex.coe_smul, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    have : ((c * t : ℝ) : ℂ) + -(c : ℂ) * t = 0 := by
      push_cast
      ring
    rw [this, Complex.exp_zero, one_smul]
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
      (continuous_lPart hA).continuousOn
    exact ⟨B, fun t ht => posSemidef_add_of_norm_le (lPart_isHermitian _) (hB t ht)⟩

end QCertBench.LCHS
