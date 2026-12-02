import QCertBench.QHDCONVEX.Moments

/-!
# QHDCONVEX: (B.22) and Proposition 2

For `t ≥ 0`, `𝒲(t) = (e^{−2γ}⟨p̂²⟩ + ⟨|x̂ − x*|²⟩ + 2e^{−γ}⟨(x̂ − x*)·p̂ − id/2⟩)/2 + e^{β}⟨f − f(x*)⟩`
(`jSq_eq`, (B.15)). Differentiating with (H3) and the product rule gives (B.22): the terms with
`⟨i[f, p̂²]⟩` cancel (`e^{−2γ}e^{α+β+γ} = e^{β}e^{α−γ}`, (B.19)–(B.20)). With (A.25), `⟨f − f(x*)⟩ ≥ 0` and
(B.23), `𝒲' ≤ e^{α+β}(⟨f − f(x*)⟩ − ⟨(x̂ − x*)·∇f⟩) ≤ 0`, so `𝒲` is non-increasing on `[0, ∞)`.
-/

namespace QCertBench.QHDCONVEX

open MeasureTheory Set Filter Topology

variable {d : ℕ} {f : Rd d → ℝ} {xstar : Rd d} {α β γ : ℝ → ℝ} {Ψ : ℝ → Rd d → ℂ}

/-- The Lyapunov function in terms of the moments, (B.15). -/
noncomputable def lyapM (f : Rd d → ℝ) (xstar : Rd d) (β γ : ℝ → ℝ) (Ψ : ℝ → Rd d → ℂ)
    (s : ℝ) : ℝ :=
  (Real.exp (-2 * γ s) * momP Ψ s + momQ xstar Ψ s + 2 * Real.exp (-γ s) * momD xstar Ψ s) / 2 +
    Real.exp (β s) * momF f xstar Ψ s

lemma lyap_eq (h : Hypotheses f xstar α β γ Ψ) {t : ℝ} (ht : 0 ≤ t) :
    lyap f xstar β γ Ψ t = lyapM f xstar β γ Ψ t := by
  rw [lyap, lyapM, jSq_eq h ht]

lemma hasDerivAt_lyapM (h : Hypotheses f xstar α β γ Ψ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lyapM f xstar β γ Ψ)
      ((Real.exp (α t) - deriv γ t) *
          (Real.exp (-2 * γ t) * momP Ψ t + Real.exp (-γ t) * momD xstar Ψ t) +
        deriv β t * Real.exp (β t) * momF f xstar Ψ t -
        Real.exp (α t + β t) * momG f xstar Ψ t) t := by
  have hγ := (h.scaling.differentiable_γ t ht.le).hasDerivAt
  have hβ := (h.scaling.differentiable_β t ht.le).hasDerivAt
  have hE1 : HasDerivAt (fun s => Real.exp (-2 * γ s)) (Real.exp (-2 * γ t) * (-2 * deriv γ t)) t :=
    (hγ.const_mul (-2)).exp
  have hE2 : HasDerivAt (fun s => Real.exp (-γ s)) (Real.exp (-γ t) * -deriv γ t) t := hγ.neg.exp
  have hE3 : HasDerivAt (fun s => Real.exp (β s)) (Real.exp (β t) * deriv β t) t := hβ.exp
  have hM := ((((hE1.mul (h.ehrenfest.momentum t ht)).add (h.ehrenfest.position t ht)).add
    ((hE2.const_mul 2).mul (h.ehrenfest.dilation t ht))).div_const 2).add
    (hE3.mul (h.ehrenfest.objective t ht))
  unfold lyapM
  convert hM using 1
  -- rewrite the exponentials in terms of `A = e^α`, `B = e^β`, `C = e^γ`, `E = e^{−γ}`
  have h2 : Real.exp (-2 * γ t) = Real.exp (-γ t) * Real.exp (-γ t) := by
    rw [← Real.exp_add]; ring_nf
  have hk : kin α γ t = Real.exp (α t) * Real.exp (-γ t) := by
    rw [kin, sub_eq_add_neg, Real.exp_add]
  have hp : pot α β γ t = Real.exp (α t) * Real.exp (β t) * Real.exp (γ t) := by
    rw [pot, Real.exp_add, Real.exp_add]
  have hab : Real.exp (α t + β t) = Real.exp (α t) * Real.exp (β t) := Real.exp_add _ _
  have hCE : Real.exp (γ t) * Real.exp (-γ t) = 1 := by rw [← Real.exp_add]; simp
  rw [h2, hk, hp, hab]
  linear_combination (Real.exp (α t) * Real.exp (β t) * momG f xstar Ψ t -
    Real.exp (α t) * Real.exp (β t) * Real.exp (-γ t) * momK f Ψ t / 2) * hCE

/-- **LHLW23 (B.22)**. -/
theorem eqB22 : EqB22 := by
  intro d f xstar α β γ Ψ h t ht
  refine (hasDerivAt_lyapM h ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact lyap_eq h (le_of_lt hs)

lemma continuousOn_lyapM (h : Hypotheses f xstar α β γ Ψ) :
    ContinuousOn (lyapM f xstar β γ Ψ) (Ici 0) := by
  have hγ : ContinuousOn γ (Ici 0) := fun s hs =>
    (h.scaling.differentiable_γ s hs).continuousAt.continuousWithinAt
  have hβ : ContinuousOn β (Ici 0) := fun s hs =>
    (h.scaling.differentiable_β s hs).continuousAt.continuousWithinAt
  have hE1 : ContinuousOn (fun s => Real.exp (-2 * γ s)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hγ)
  have hE2 : ContinuousOn (fun s => Real.exp (-γ s)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn hγ.neg
  have hE3 : ContinuousOn (fun s => Real.exp (β s)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn hβ
  unfold lyapM
  exact ((((hE1.mul h.ehrenfest.continuous_P).add h.ehrenfest.continuous_Q).add
    ((continuousOn_const.mul hE2).mul h.ehrenfest.continuous_D)).div_const 2).add
    (hE3.mul h.ehrenfest.continuous_F)

/-- **(B.23)**: `𝒲' ≤ 0` for `t > 0`. -/
lemma lyap_deriv_nonpos (h : Hypotheses f xstar α β γ Ψ) {t : ℝ} (ht : 0 < t) :
    (Real.exp (α t) - deriv γ t) *
          (Real.exp (-2 * γ t) * momP Ψ t + Real.exp (-γ t) * momD xstar Ψ t) +
        deriv β t * Real.exp (β t) * momF f xstar Ψ t -
        Real.exp (α t + β t) * momG f xstar Ψ t ≤ 0 := by
  have hF := momF_nonneg h t
  have hFG := momF_sub_momG_nonpos h ht.le
  have h1 : deriv β t * Real.exp (β t) * momF f xstar Ψ t ≤
      Real.exp (α t) * Real.exp (β t) * momF f xstar Ψ t :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.scaling.deriv_β t ht.le) (Real.exp_pos _).le) hF
  have h2 : Real.exp (α t) * Real.exp (β t) * (momF f xstar Ψ t - momG f xstar Ψ t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hFG
  rw [h.scaling.deriv_γ t ht.le, sub_self, zero_mul, zero_add, Real.exp_add]
  linarith

/-- **LHLW23 Proposition 2**. -/
theorem proposition2 : Proposition2 := by
  intro d f xstar α β γ Ψ h t ht
  have hcont : ContinuousOn (lyap f xstar β γ Ψ) (Ici 0) :=
    (continuousOn_lyapM h).congr fun s hs => lyap_eq h hs
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (fun s hs => by
      rw [interior_Ici] at hs
      exact (eqB22 d f xstar α β γ Ψ h s hs).hasDerivWithinAt)
    (fun s hs => by
      rw [interior_Ici] at hs
      exact lyap_deriv_nonpos h hs)
  exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht

end QCertBench.QHDCONVEX
