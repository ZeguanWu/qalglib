import QCertBench.LCHS.Sanity
import QCertBench.TORDERED.Lemmas

/-!
# LCHS: bounds on time-ordered exponentials

General facts about `TORDERED.texp` that the proof of ALL23 Theorem 1 uses:
* `texp_congr`: `exp_T(∫_s^t G)` depends only on `G` on an interval containing `s` and `t`
  (by `TORDERED`'s uniqueness);
* `texp_add_smul_one`: a scalar shift of the generator multiplies by `e^{ct}` (ALL23 Eq. (4));
* `norm_texp_le_exp`, `norm_adj_le_exp`: Gronwall bounds `‖U(s)‖, ‖U(s)⁻¹‖ ≤ e^{Ks}` when
  `‖G‖ ≤ K` (rule 4: `TORDERED` excludes CSTWZ Lemma 4, TORD-3);
* `norm_texp_le_of_dissipative`: if `Re⟨w, G(s)w⟩ ≤ −μ‖w‖²`, then `‖U(t)‖ ≤ e^{−μt}` for `t ≥ 0`.
  This is the energy argument behind ALL23 (S5)–(S7) (issue LCHS-3): with `y = U x`,
  `d/ds (e^{2μs}‖y‖²) = 2e^{2μs}(μ‖y‖² + Re⟨y, Gy⟩) ≤ 0`;
* `dissipative_gen`: the generator `−(iH + ωL)` with `H` Hermitian and `L ⪰ λ₀` has
  `μ = λ₀ Re ω` when `Re ω ≥ 0`;
* `norm_le_one_of_star_mul_self`: a unitary matrix has norm at most `1`.
-/

namespace QCertBench.LCHS

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
open QCertBench.TORDERED

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty ι with h | h
  · have : (1 : Matrix ι ι ℂ) = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    exact zero_le_one
  · exact norm_one.le

theorem norm_le_one_of_star_mul_self {U : Matrix ι ι ℂ} (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose, hU]
    exact norm_one_le
  nlinarith [norm_nonneg U]

/-! ### Locality and scalar shifts -/

/-- `exp_T(∫_s^t G)` depends only on `G` on an interval `[a, b]` containing `s` and `t`. -/
theorem texp_congr {G₁ G₂ : ℝ → Matrix ι ι ℂ} (h₁ : Continuous G₁) (h₂ : Continuous G₂)
    {a b s : ℝ} (hs : s ∈ Icc a b) (heq : ∀ r ∈ Icc a b, G₁ r = G₂ r) :
    ∀ t ∈ Icc a b, texp G₁ s t = texp G₂ s t := by
  intro t ht
  have hsol : SolvesOn a b G₁ 0 (texp G₂ s) := fun r hr => by
    have := (hasDerivAt_texp h₂ s r).hasDerivWithinAt (s := Icc a b)
    simpa [heq r hr] using this
  exact (eq_texp_of_solvesOn h₁ hs (texp_self h₂ s) hsol t ht).symm

/-- A scalar shift of the generator: `exp_T(∫₀ᵗ (G + c)) = e^{ct} exp_T(∫₀ᵗ G)`. -/
theorem texp_add_smul_one {G : ℝ → Matrix ι ι ℂ} (hG : Continuous G) (c : ℂ) (t : ℝ) :
    texp (fun s => G s + c • (1 : Matrix ι ι ℂ)) 0 t = Complex.exp (c * t) • texp G 0 t := by
  have hG' : Continuous fun s => G s + c • (1 : Matrix ι ι ℂ) := hG.add continuous_const
  have hU : IsTOE (fun s => G s + c • (1 : Matrix ι ι ℂ)) 0
      (fun t => Complex.exp (c * t) • texp G 0 t) := by
    refine ⟨by simp [texp_self hG], fun t => ?_⟩
    have h0 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (c * Complex.exp (c * t)) t :=
      h0.cexp.congr_deriv (mul_comm _ _)
    have h2 := h1.smul (hasDerivAt_texp hG 0 t)
    convert h2 using 1
    simp only [add_mul, smul_mul_assoc, mul_smul_comm, one_mul]
    rw [smul_add, smul_smul, mul_comm (Complex.exp _) c, add_comm]
  exact (eq_texp_of_isTOE hG' hU t).symm

/-! ### Gronwall bounds -/

theorem norm_texp_le_exp {G : ℝ → Matrix ι ι ℂ} (hG : Continuous G) {K t : ℝ}
    (hK : ∀ s ∈ Icc 0 t, ‖G s‖ ≤ K) : ∀ s ∈ Icc 0 t, ‖texp G 0 s‖ ≤ Real.exp (K * s) := by
  intro s hs
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 1) (K := K) (ε := 0) (a := 0)
    (b := t) (f := texp G 0) (f' := fun s => G s * texp G 0 s)
    (continuous_texp hG 0).continuousOn
    (fun x _ => (hasDerivAt_texp hG 0 x).hasDerivWithinAt)
    (by rw [texp_self hG]; exact norm_one_le)
    (fun x hx => by
      rw [add_zero]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hK x (Ico_subset_Icc_self hx)) (norm_nonneg _)))
    s hs
  simpa [gronwallBound_ε0] using h

theorem norm_adj_le_exp {G : ℝ → Matrix ι ι ℂ} (hG : Continuous G) {K t : ℝ}
    (hK : ∀ s ∈ Icc 0 t, ‖G s‖ ≤ K) : ∀ s ∈ Icc 0 t, ‖adj G 0 s‖ ≤ Real.exp (K * s) := by
  intro s hs
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 1) (K := K) (ε := 0) (a := 0)
    (b := t) (f := adj G 0) (f' := fun s => -(adj G 0 s * G s))
    (continuous_adj hG 0).continuousOn
    (fun x _ => ((adj_spec hG 0).2 x).hasDerivWithinAt)
    (by rw [(adj_spec hG 0).1]; exact norm_one_le)
    (fun x hx => by
      rw [add_zero, norm_neg]
      refine (norm_mul_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hK x (Ico_subset_Icc_self hx)) (norm_nonneg _))
    s hs
  simpa [gronwallBound_ε0] using h

/-! ### The dissipative bound (issue LCHS-3) -/

/-- `M ↦ M x` for a fixed vector `x`, as an `ℝ`-linear map from matrices with the `L²` operator
norm. -/
noncomputable def applyCLM (x : EuclideanSpace ℂ ι) : Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.mkContinuous
    { toFun := fun M => toEuclideanCLM (n := ι) (𝕜 := ℂ) M x
      map_add' := fun M N => by simp
      map_smul' := fun r M => by
        rw [RingHom.id_apply, ← Complex.coe_smul, map_smul]
        exact Complex.coe_smul r _ }
    ‖x‖ (fun M => by
      rw [mul_comm]
      have := (toEuclideanCLM (n := ι) (𝕜 := ℂ) M).le_opNorm x
      simpa [l2_opNorm_toEuclideanCLM] using this)

theorem applyCLM_apply (x : EuclideanSpace ℂ ι) (M : Matrix ι ι ℂ) :
    applyCLM x M = toEuclideanCLM (n := ι) (𝕜 := ℂ) M x :=
  rfl

/-- `⟨v, M v⟩` in coordinates. -/
theorem inner_toEuclideanCLM_self (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    inner ℂ v (toEuclideanCLM (n := ι) (𝕜 := ℂ) M v) =
      star (WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, dotProduct_comm]

omit [DecidableEq ι] in
theorem norm_sq_eq_dotProduct (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = (star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v).re := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- **The dissipative bound** (issue LCHS-3): if `Re⟨w, G(s)w⟩ ≤ −μ‖w‖²` for `0 < s < t`, then
`‖exp_T(∫₀ᵗ G)‖ ≤ e^{−μt}`. -/
theorem norm_texp_le_of_dissipative {G : ℝ → Matrix ι ι ℂ} (hG : Continuous G) {μ t : ℝ}
    (ht : 0 ≤ t)
    (hdiss : ∀ s ∈ Ioo 0 t, ∀ w : ι → ℂ,
      (star w ⬝ᵥ (G s *ᵥ w)).re ≤ -μ * (star w ⬝ᵥ w).re) :
    ‖texp G 0 t‖ ≤ Real.exp (-μ * t) := by
  rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℂ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x => ?_
  set y : ℝ → EuclideanSpace ℂ ι := fun s => applyCLM x (texp G 0 s) with hy
  have hyd : ∀ s, HasDerivAt y (toEuclideanCLM (n := ι) (𝕜 := ℂ) (G s) (y s)) s := by
    intro s
    have h := (applyCLM x).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_texp hG 0 s)
    refine h.congr_deriv ?_
    simp [hy, applyCLM_apply, map_mul]
  set φ : ℝ → ℝ := fun s => Real.exp (2 * μ * s) * ‖y s‖ ^ 2 with hφ
  have hφd : ∀ s, HasDerivAt φ (Real.exp (2 * μ * s) * (2 * μ * 1) * ‖y s‖ ^ 2 +
      Real.exp (2 * μ * s) * (2 * (inner ℂ (y s)
        (toEuclideanCLM (n := ι) (𝕜 := ℂ) (G s) (y s))).re)) s := by
    intro s
    have h := (((hasDerivAt_id s).const_mul (2 * μ)).exp).mul
      (@HasDerivAt.norm_sq _ _ (InnerProductSpace.rclikeToReal ℂ _) _ _ _ (hyd s))
    refine h.congr_deriv ?_
    rw [real_inner_eq_re_inner ℂ]
    rfl
  have hanti : AntitoneOn φ (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · exact fun s _ => (hφd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hφd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hφd s).deriv, inner_toEuclideanCLM_self]
      have h1 := hdiss s hs (WithLp.ofLp (y s))
      have h3 : (star (WithLp.ofLp (y s)) ⬝ᵥ (G s *ᵥ WithLp.ofLp (y s))).re +
          μ * ‖y s‖ ^ 2 ≤ 0 := by
        rw [norm_sq_eq_dotProduct]
        linarith
      have he := Real.exp_pos (2 * μ * s)
      have h4 := mul_le_mul_of_nonneg_left h3 he.le
      nlinarith
  have h0 : φ 0 = ‖x‖ ^ 2 := by
    simp [hφ, hy, applyCLM_apply, texp_self hG]
  have hle : φ t ≤ φ 0 := hanti ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  rw [h0] at hle
  have hsq : ‖y t‖ ^ 2 ≤ (Real.exp (-μ * t) * ‖x‖) ^ 2 := by
    have e1 : Real.exp (-μ * t) ^ 2 * Real.exp (2 * μ * t) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      simp only [Nat.cast_ofNat]
      ring_nf
      exact Real.exp_zero
    have hφt : φ t = Real.exp (2 * μ * t) * ‖y t‖ ^ 2 := rfl
    rw [hφt] at hle
    have hpos : 0 ≤ Real.exp (-μ * t) ^ 2 := by positivity
    calc ‖y t‖ ^ 2 = Real.exp (-μ * t) ^ 2 * (Real.exp (2 * μ * t) * ‖y t‖ ^ 2) := by
          rw [← mul_assoc, e1, one_mul]
      _ ≤ Real.exp (-μ * t) ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hle hpos
      _ = (Real.exp (-μ * t) * ‖x‖) ^ 2 := by ring
  have := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  simpa [hy, applyCLM_apply] using this

omit [DecidableEq ι] in
/-- `Re⟨w, Hw⟩` is the whole of `⟨w, Hw⟩` for Hermitian `H`. -/
theorem im_dotProduct_hermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (w : ι → ℂ) :
    (star w ⬝ᵥ (H *ᵥ w)).im = 0 := by
  have h := hH.star_dotProduct_mulVec_comm w w
  rw [Complex.star_def] at h
  exact Complex.conj_eq_iff_im.1 h

theorem im_dotProduct_self (w : ι → ℂ) : (star w ⬝ᵥ w).im = 0 := by
  simpa using im_dotProduct_hermitian (isHermitian_one (n := ι) (α := ℂ)) w

/-- The quadratic form of `L ⪰ λ₀`: `Re⟨w, Lw⟩ ≥ λ₀ ‖w‖²` and `⟨w, Lw⟩` is real. -/
theorem dotProduct_ge_of_posSemidef {L : Matrix ι ι ℂ} {lam0 : ℝ}
    (hL : (L - (lam0 : ℂ) • 1).PosSemidef) (w : ι → ℂ) :
    lam0 * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (L *ᵥ w)).re ∧ (star w ⬝ᵥ (L *ᵥ w)).im = 0 := by
  have h := hL.dotProduct_mulVec_nonneg w
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Complex.nonneg_iff] at h
  have hw := im_dotProduct_self w
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hw, zero_mul, sub_zero, mul_zero, add_zero] at h
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- **The generator `−(iH + ωL)` is dissipative** with rate `λ₀ Re ω`, for `H` Hermitian,
`L ⪰ λ₀` and `Re ω ≥ 0`. -/
theorem dissipative_gen {H L : Matrix ι ι ℂ} (hH : H.IsHermitian) {lam0 : ℝ}
    (hL : (L - (lam0 : ℂ) • 1).PosSemidef) {ω : ℂ} (hω : 0 ≤ ω.re) (w : ι → ℂ) :
    (star w ⬝ᵥ (-(Complex.I • H + ω • L) *ᵥ w)).re ≤ -(lam0 * ω.re) * (star w ⬝ᵥ w).re := by
  obtain ⟨hLre, hLim⟩ := dotProduct_ge_of_posSemidef hL w
  have hHim := im_dotProduct_hermitian hH w
  rw [neg_mulVec, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_neg, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    hHim, hLim, zero_mul, mul_zero, sub_zero]
  have := mul_le_mul_of_nonneg_left hLre hω
  nlinarith

end QCertBench.LCHS
