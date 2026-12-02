import QCertBench.SSOPATH.Statement
import QCertBench.SSOHAM.Main
import QCertBench.LCHS.Bounds
import QCertBench.RIESZ.Resolvent

/-!
# SSOPATH: the derivative of the eigenpath, Eq. (15)

Supp. p. 6 of SSO19. For a family `M : ℝ → Op N` with `∂_s M(s) = −G` at `s`, `M(s)` invertible, and `c ≠ 0`, with
`y(u) = M(u)⁻¹c` and `x(u) = y(u)/‖y(u)‖ = solState (M u) c`:
* `hasDerivAt_inv`: `∂_s M(s)⁻¹ = M(s)⁻¹ G M(s)⁻¹` (item `RIESZ`'s `hasFDerivAt_inverse_of_isUnit`, chain rule);
* `hasDerivAt_y`: `∂_s y = M(s)⁻¹ G y(s)` (item `LCHS`'s `applyCLM`);
* `hasDerivAt_norm_of_ne`: `∂_s ‖f‖ = Re⟨f, f'⟩/‖f‖` for `f(s) ≠ 0`;
* `hasDerivAt_xs`: Eq. (15), `∂_s x = M(s)⁻¹G x + β x` with `β = −Re⟨x, M(s)⁻¹G x⟩ = −∂_s log‖y‖`;
* `continuousAt_xdot`: the right side of (15) is continuous at `s`.
-/

namespace QCertBench.SSOPATH

open Matrix Set QCertBench.CIRCUIT QCertBench.SSOHAM
open QCertBench.LTQLSP (Qb)
open QCertBench.QLSP (solState)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ}

/-- `solState M c = ‖M⁻¹c‖⁻¹ • M⁻¹c` with a real scalar. -/
theorem solState_eq' (M : Op N) (c : State N) : solState M c = ‖act M⁻¹ c‖⁻¹ • act M⁻¹ c := by
  rw [solState, ← Complex.ofReal_inv, Complex.coe_smul]

/-- `solState (M u) c = ‖M(u)⁻¹c‖⁻¹ • M(u)⁻¹c` with a real scalar. -/
theorem solState_eq (M : ℝ → Op N) (c : State N) (u : ℝ) :
    solState (M u) c = ‖act (M u)⁻¹ c‖⁻¹ • act (M u)⁻¹ c :=
  solState_eq' (M u) c

/-- `‖x(s)‖ = 1` for `M(s)` invertible and `c ≠ 0`. -/
theorem norm_solState {M : Op N} (hU : IsUnit M) {c : State N} (hc : c ≠ 0) : ‖solState M c‖ = 1 := by
  have h0 : act M⁻¹ c ≠ 0 := QLSP.act_inv_ne_zero hU hc
  rw [solState_eq' M c, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]

/-- `M(s)⁻¹ G (λ • v) = λ • M(s)⁻¹ G v` for a real `λ`. -/
theorem act_act_real_smul (R G : Op N) (r : ℝ) (v : State N) :
    act R (act G (r • v)) = r • act R (act G v) := by
  rw [← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul]

/-- `⟨λv, μw⟩ = λμ⟨v, w⟩` for real `λ`, `μ`. -/
theorem inner_real_smul_smul (r t : ℝ) (v w : State N) :
    ⟪r • v, t • w⟫_ℂ = ((r * t : ℝ) : ℂ) * ⟪v, w⟫_ℂ := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast
  ring

/-- **`∂_s M(s)⁻¹ = M(s)⁻¹ G M(s)⁻¹`** when `∂_s M(s) = −G` and `M(s)` is invertible. -/
theorem hasDerivAt_inv {M : ℝ → Op N} {G : Op N} {s : ℝ} (hd : HasDerivAt M (-G) s) (hU : IsUnit (M s)) :
    HasDerivAt (fun u => (M u)⁻¹) ((M s)⁻¹ * G * (M s)⁻¹) s := by
  have h := (RIESZ.hasFDerivAt_inverse_of_isUnit hU).comp_hasDerivAt s hd
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  refine h.congr_deriv ?_
  rw [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply, mul_neg, neg_mul, neg_neg]

/-- **`∂_s M(s)⁻¹c = M(s)⁻¹ G M(s)⁻¹c`**. -/
theorem hasDerivAt_y {M : ℝ → Op N} {G : Op N} (c : State N) {s : ℝ} (hd : HasDerivAt M (-G) s)
    (hU : IsUnit (M s)) :
    HasDerivAt (fun u => act (M u)⁻¹ c) (act (M s)⁻¹ (act G (act (M s)⁻¹ c))) s := by
  have h := (LCHS.applyCLM c).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_inv hd hU)
  refine h.congr_deriv ?_
  rw [LCHS.applyCLM_apply]
  change act ((M s)⁻¹ * G * (M s)⁻¹) c = _
  rw [act_mul_apply, act_mul_apply]

/-- `∂_s ‖f‖ = Re⟨f, f'⟩/‖f‖` for a path of states with `f(s) ≠ 0`. -/
theorem hasDerivAt_norm_of_ne {f : ℝ → State N} {f' : State N} {s : ℝ} (hf : HasDerivAt f f' s)
    (h0 : f s ≠ 0) : HasDerivAt (fun u => ‖f u‖) ((⟪f s, f'⟫_ℂ).re / ‖f s‖) s := by
  have h2 := @HasDerivAt.norm_sq _ _ (InnerProductSpace.rclikeToReal ℂ _) _ _ _ hf
  have hpos : 0 < ‖f s‖ := norm_pos_iff.2 h0
  have h3 := h2.sqrt (by positivity)
  have e : (fun u => Real.sqrt (‖f u‖ ^ 2)) = fun u => ‖f u‖ :=
    funext fun u => Real.sqrt_sq (norm_nonneg _)
  rw [e] at h3
  refine h3.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero' ℝ), real_inner_eq_re_inner ℂ]
  rfl

/-- **Eq. (15)**: `∂_s log‖M(s)⁻¹c‖ = −β(s)` and `∂_s x(s) = M(s)⁻¹G x(s) + β(s) x(s)`. -/
theorem hasDerivAt_xs {M : ℝ → Op N} {G : Op N} {c : State N} {s : ℝ} (hd : HasDerivAt M (-G) s)
    (hU : IsUnit (M s)) (hc : c ≠ 0) :
    HasDerivAt (fun u => Real.log ‖act (M u)⁻¹ c‖) (-beta M G c s) s ∧
    HasDerivAt (fun u => solState (M u) c) (xdot M G c s) s := by
  have hY := hasDerivAt_y c hd hU
  have hy0 : act (M s)⁻¹ c ≠ 0 := QLSP.act_inv_ne_zero hU hc
  have hnpos : 0 < ‖act (M s)⁻¹ c‖ := norm_pos_iff.2 hy0
  have hN := hasDerivAt_norm_of_ne hY hy0
  have hx := solState_eq M c s
  have hw : act (M s)⁻¹ (act G (solState (M s) c)) =
      ‖act (M s)⁻¹ c‖⁻¹ • act (M s)⁻¹ (act G (act (M s)⁻¹ c)) := by
    rw [hx, act_act_real_smul]
  have hbeta : beta M G c s = -(‖act (M s)⁻¹ c‖⁻¹ * ‖act (M s)⁻¹ c‖⁻¹ *
      (⟪act (M s)⁻¹ c, act (M s)⁻¹ (act G (act (M s)⁻¹ c))⟫_ℂ).re) := by
    rw [beta, hw, hx, inner_real_smul_smul, Complex.re_ofReal_mul]
  constructor
  · refine (hN.log hnpos.ne').congr_deriv ?_
    rw [hbeta]
    field_simp
  · have h := (hN.inv hnpos.ne').smul hY
    have e : (fun u => solState (M u) c) = (fun u => ‖act (M u)⁻¹ c‖)⁻¹ • fun u => act (M u)⁻¹ c :=
      funext fun u => by rw [Pi.smul_apply', Pi.inv_apply, solState_eq]
    rw [e]
    refine h.congr_deriv ?_
    rw [xdot, hw, hbeta, hx, Pi.inv_apply]
    module

/-- `M(u)⁻¹G x(u) = ‖M(u)⁻¹c‖⁻¹ • (M(u)⁻¹ G M(u)⁻¹) c`, for every `u`. -/
theorem act_inv_G_solState (M : ℝ → Op N) (G : Op N) (c : State N) (u : ℝ) :
    act (M u)⁻¹ (act G (solState (M u) c)) =
      ‖act (M u)⁻¹ c‖⁻¹ • LCHS.applyCLM c ((M u)⁻¹ * G * (M u)⁻¹) := by
  rw [solState_eq, act_act_real_smul, LCHS.applyCLM_apply]
  change _ = _ • act ((M u)⁻¹ * G * (M u)⁻¹) c
  rw [act_mul_apply, act_mul_apply]

/-- **The right side of (15) is continuous at `s`**. -/
theorem continuousAt_xdot {M : ℝ → Op N} {G : Op N} {c : State N} {s : ℝ} (hd : HasDerivAt M (-G) s)
    (hU : IsUnit (M s)) (hc : c ≠ 0) : ContinuousAt (xdot M G c) s := by
  have hR : ContinuousAt (fun u => (M u)⁻¹) s := (hasDerivAt_inv hd hU).continuousAt
  have hy : ContinuousAt (fun u => act (M u)⁻¹ c) s := (hasDerivAt_y c hd hU).continuousAt
  have hy0 : ‖act (M s)⁻¹ c‖ ≠ 0 := norm_ne_zero_iff.2 (QLSP.act_inv_ne_zero hU hc)
  have hn : ContinuousAt (fun u => ‖act (M u)⁻¹ c‖⁻¹) s := hy.norm.inv₀ hy0
  have hx : ContinuousAt (fun u => solState (M u) c) s := (hasDerivAt_xs hd hU hc).2.continuousAt
  have hw : ContinuousAt (fun u => act (M u)⁻¹ (act G (solState (M u) c))) s := by
    simp only [act_inv_G_solState]
    exact hn.smul ((LCHS.applyCLM c).continuous.continuousAt.comp ((hR.mul continuousAt_const).mul hR))
  have hb : ContinuousAt (beta M G c) s := by
    unfold beta
    exact (Complex.continuous_re.continuousAt.comp (hx.inner hw)).neg
  unfold xdot
  exact hw.add (hb.smul hx)

end

end QCertBench.SSOPATH
