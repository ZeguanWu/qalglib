import QCertBench.QHDCONVEX.Convex

/-!
# QHDCONVEX: facts about the moments for `t ≥ 0`

Under `Hypotheses` (with (H2) finite moments):
* `⟨f − f(x*)⟩ ≥ 0` (`momF_nonneg`) and `⟨f − f(x*)⟩ − ⟨(x̂ − x*)·∇f⟩ ≤ 0` (`momF_sub_momG_nonpos`, (B.23));
* `(x − x*)_j Im(Ψ̄∂_jΨ)` is integrable, from `|ab| ≤ (a² + b²)/2` (`integrable_dil`);
* `⟨Ĵ²⟩ = ‖ĴΨ‖² = e^{−2γ}⟨p̂²⟩ + ⟨|x̂ − x*|²⟩ + 2e^{−γ}⟨(x̂ − x*)·p̂ − id/2⟩` (`jSq_eq`, (B.15));
* `⟨1⟩_t = 1` (`momN_eq_one`, from (H3) and `⟨1⟩_0 = 1`), so `𝔼[f] − f(x*) = ⟨f − f(x*)⟩`
  (`expectF_sub`).
-/

namespace QCertBench.QHDCONVEX

open MeasureTheory Complex Set
open scoped ComplexConjugate

variable {d : ℕ} {f : Rd d → ℝ} {xstar : Rd d} {α β γ : ℝ → ℝ} {Ψ : ℝ → Rd d → ℂ}

lemma momF_nonneg (h : Hypotheses f xstar α β γ Ψ) (t : ℝ) : 0 ≤ momF f xstar Ψ t :=
  integral_nonneg fun x => mul_nonneg (sub_nonneg.2 (le_of_objective h.objective x)) (by positivity)

/-- **(B.23)**: `⟨f − f(x*)⟩ ≤ ⟨(x̂ − x*)·∇f⟩`. -/
lemma momF_sub_momG_nonpos (h : Hypotheses f xstar α β γ Ψ) {t : ℝ} (ht : 0 ≤ t) :
    momF f xstar Ψ t - momG f xstar Ψ t ≤ 0 := by
  rw [momF, momG, ← integral_sub (h.finite.objective t ht) (h.finite.virial t ht)]
  refine integral_nonpos fun x => ?_
  rw [← sub_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [sub_le_fderiv h.objective x]) (by positivity)

lemma coord_sq_le (y : Rd d) (j : Fin d) : (y j) ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have := Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j)
  simpa [Real.norm_eq_abs, sq_abs] using this

lemma sum_coord_sq (y : Rd d) : ∑ j, (y j) ^ 2 = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma continuous_pd {φ : Rd d → ℂ} (hφ : ContDiff ℝ 2 φ) (j : Fin d) :
    Continuous fun x => pd φ x j :=
  (hφ.continuous_fderiv two_ne_zero).clm_apply continuous_const

/-- The integrand of `⟨(x̂ − x*)·p̂ − id/2⟩` is integrable. -/
lemma integrable_dil (h : Hypotheses f xstar α β γ Ψ) {t : ℝ} (ht : 0 ≤ t) (j : Fin d) :
    Integrable (fun x => (x - xstar) j * (conj (Ψ t x) * pd (Ψ t) x j).im) := by
  have hc := h.solves.contDiff t ht
  have hy : Continuous fun x : Rd d => (x - xstar) j :=
    (EuclideanSpace.proj j : Rd d →L[ℝ] ℝ).continuous.comp (continuous_id.sub continuous_const)
  have hmeas : AEStronglyMeasurable
      (fun x => (x - xstar) j * (conj (Ψ t x) * pd (Ψ t) x j).im) volume :=
    (hy.mul (continuous_im.comp ((continuous_conj.comp hc.continuous).mul
      (continuous_pd hc j)))).aestronglyMeasurable
  refine (((h.finite.position t ht).add (h.finite.momentum t ht j)).div_const 2).mono' hmeas
    (Filter.Eventually.of_forall fun x => ?_)
  set a := (x - xstar) j
  set u := Ψ t x
  set v := pd (Ψ t) x j
  have him : |(conj u * v).im| ≤ ‖u‖ * ‖v‖ := by
    have := Complex.abs_im_le_norm (conj u * v)
    rwa [norm_mul, Complex.norm_conj] at this
  have hsq : a ^ 2 ≤ ‖x - xstar‖ ^ 2 := coord_sq_le (x - xstar) j
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |a| * |(conj u * v).im| ≤ |a| * (‖u‖ * ‖v‖) :=
    mul_le_mul_of_nonneg_left him (abs_nonneg a)
  have h2 : 2 * (|a| * ‖u‖) * ‖v‖ ≤ (|a| * ‖u‖) ^ 2 + ‖v‖ ^ 2 := two_mul_le_add_sq _ _
  have h3 : (|a| * ‖u‖) ^ 2 ≤ ‖x - xstar‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  show |a| * |(conj u * v).im| ≤ (‖x - xstar‖ ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) / 2
  nlinarith

/-- One term of `‖ĴΨ‖²`: `|e(−iv) + au|² = e²|v|² + a²|u|² + 2e·a Im(ūv)`. -/
lemma jterm (e a : ℝ) (u v : ℂ) :
    ‖(e : ℂ) * (-I * v) + (a : ℂ) * u‖ ^ 2 =
      e ^ 2 * ‖v‖ ^ 2 + a ^ 2 * ‖u‖ ^ 2 + 2 * e * (a * (conj u * v).im) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, neg_re,
    neg_im, I_re, I_im, conj_re, conj_im]
  ring

/-- **(B.15)**: `⟨Ĵ²⟩ = e^{−2γ}⟨p̂²⟩ + ⟨|x̂ − x*|²⟩ + 2e^{−γ}⟨(x̂ − x*)·p̂ − id/2⟩`. -/
lemma jSq_eq (h : Hypotheses f xstar α β γ Ψ) {t : ℝ} (ht : 0 ≤ t) :
    jSq xstar γ Ψ t = Real.exp (-2 * γ t) * momP Ψ t + momQ xstar Ψ t +
      2 * Real.exp (-γ t) * momD xstar Ψ t := by
  rw [jSq]
  set e := Real.exp (-γ t)
  have he : Real.exp (-2 * γ t) = e ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hpt : ∀ x, ∑ j, ‖(e : ℂ) * (-I * pd (Ψ t) x j) + ((x - xstar) j : ℂ) * Ψ t x‖ ^ 2 =
      e ^ 2 * ∑ j, ‖pd (Ψ t) x j‖ ^ 2 + ‖x - xstar‖ ^ 2 * ‖Ψ t x‖ ^ 2 +
        2 * e * ∑ j, (x - xstar) j * (conj (Ψ t x) * pd (Ψ t) x j).im := fun x => by
    simp only [jterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_coord_sq]
  have I1 : Integrable (fun x => e ^ 2 * ∑ j, ‖pd (Ψ t) x j‖ ^ 2) :=
    (integrable_finsetSum _ fun j _ => h.finite.momentum t ht j).const_mul _
  have I3 : Integrable (fun x => 2 * e * ∑ j, (x - xstar) j * (conj (Ψ t x) * pd (Ψ t) x j).im) :=
    (integrable_finsetSum _ fun j _ => integrable_dil h ht j).const_mul _
  have I12 : Integrable (fun x => e ^ 2 * ∑ j, ‖pd (Ψ t) x j‖ ^ 2 + ‖x - xstar‖ ^ 2 * ‖Ψ t x‖ ^ 2) :=
    I1.add (h.finite.position t ht)
  rw [he]
  simp only [hpt]
  rw [integral_add I12 I3, integral_add I1 (h.finite.position t ht),
    integral_const_mul, integral_const_mul, momP, momQ, momD]

/-- `⟨1⟩_t = 1` for `t ≥ 0`. -/
lemma momN_eq_one (h : Hypotheses f xstar α β γ Ψ) {t : ℝ} (ht : 0 ≤ t) : momN Ψ t = 1 := by
  have hd : ∀ s ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt (momN Ψ) ((fun _ => (0 : ℝ)) s) (interior (Ici 0)) s := fun s hs => by
    rw [interior_Ici] at hs
    exact (h.ehrenfest.norm s hs).hasDerivWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) h.ehrenfest.continuous_N hd
    (fun _ _ => le_rfl)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) h.ehrenfest.continuous_N hd
    (fun _ _ => le_rfl)
  have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have h2 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  rw [← h.normalized]
  exact le_antisymm h1 h2

/-- `𝔼[f]_{∼Ψ_t} − f(x*) = ⟨f − f(x*)⟩_t` for `t ≥ 0`. -/
lemma expectF_sub (h : Hypotheses f xstar α β γ Ψ) {t : ℝ} (ht : 0 ≤ t) :
    expectF f Ψ t - f xstar = momF f xstar Ψ t := by
  have hN := momN_eq_one h ht
  rw [momN] at hN
  have hsplit : (fun x => f x * ‖Ψ t x‖ ^ 2) =
      fun x => (f x - f xstar) * ‖Ψ t x‖ ^ 2 + f xstar * ‖Ψ t x‖ ^ 2 := by
    funext x; ring
  rw [expectF, hsplit, integral_add (h.finite.objective t ht) ((h.finite.norm t ht).const_mul _),
    integral_const_mul, hN, momF]
  ring

end QCertBench.QHDCONVEX
