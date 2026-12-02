import QCertBench.CTDTWALK.Poly

/-!
# CTDTWALK: the scalar part of Theorem 2

* `|arcsin x − x| ≤ (π/2 − 1)|x|³` for `|x| ≤ 1` (asserted in the proof of Theorem 2; proved here
  through `ψ(y) = (π/2 − 1) sin³y − y + sin y ≥ 0` on `[0, π/2]`, which increases while
  `3(π/2 − 1) cos y (1 + cos y) ≥ 1` and decreases afterwards, with `ψ(0) = ψ(π/2) = 0`).
* For `λ ∈ [−1, 1]`, `θ = arcsin λ`, `c = √(1 − λ²)`:
  `p_τ(λ) = ½[(1 + c)(ie^{iθ})^τ + (1 − c)(−ie^{−iθ})^τ]` (both sides satisfy
  `u_{τ+2} = −2λu_{τ+1} − u_τ` and agree at `τ = 0, 1`).
* Hence `|p_τ(λ) − i^τ e^{iτλ}| ≤ (1 − c) + τ|θ − λ| ≤ λ² + (π/2 − 1)τ|λ|³` (Chi10 (22)–(23) for
  the corrected target).
-/

namespace QCertBench.CTDTWALK

open Polynomial

noncomputable section

/-! ## The arcsin bound -/

lemma psi_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 2) :
    0 ≤ (Real.pi / 2 - 1) * Real.sin y ^ 3 - y + Real.sin y := by
  set c : ℝ := Real.pi / 2 - 1 with hc_def
  have hc : 0 ≤ c := by have := Real.pi_gt_three; rw [hc_def]; linarith
  set ψ : ℝ → ℝ := fun y => c * Real.sin y ^ 3 - y + Real.sin y with hψ
  set ψ' : ℝ → ℝ := fun y => c * (3 * Real.sin y ^ 2 * Real.cos y) - 1 + Real.cos y with hψ'
  have hd : ∀ x, HasDerivAt ψ (ψ' x) x := by
    intro x
    have h1 := ((Real.hasDerivAt_sin x).pow 3).const_mul c
    have h2 := (h1.sub (hasDerivAt_id x)).add (Real.hasDerivAt_sin x)
    convert h2 using 1
    funext y
    simp [hψ]
  set gf : ℝ → ℝ := fun x => 3 * c * Real.cos x * (1 + Real.cos x) - 1 with hgf
  have hfac : ∀ x, ψ' x = (1 - Real.cos x) * gf x := by
    intro x
    have hs := Real.sin_sq_add_cos_sq x
    simp only [hψ', hgf]
    linear_combination (3 * c * Real.cos x) * hs
  have hcont : Continuous ψ := by
    simp only [hψ]; fun_prop
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  have hψ1 : ψ (Real.pi / 2) = 0 := by
    simp only [hψ, Real.sin_pi_div_two]; rw [hc_def]; ring
  have hcos_nonneg : ∀ x, 0 ≤ x → x ≤ Real.pi / 2 → 0 ≤ Real.cos x := fun x h0 h1 =>
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h1
  have hgmono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Real.pi / 2 → gf b ≤ gf a := by
    intro a b ha hab hb
    have h1 : Real.cos b ≤ Real.cos a :=
      Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) hab
    have h2 := hcos_nonneg b (by linarith) hb
    simp only [hgf]
    nlinarith [mul_nonneg hc h2, mul_nonneg hc (sub_nonneg.2 h1)]
  by_cases hg : 0 ≤ gf y
  · have hmono : MonotoneOn ψ (Set.Icc 0 y) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y) hcont.continuousOn
        (fun x _ => (hd x).hasDerivWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [hfac]
      exact mul_nonneg (sub_nonneg.2 (Real.cos_le_one x))
        (hg.trans (hgmono x y hx.1.le hx.2.le hy1))
    have := hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
    rw [hψ0] at this
    exact this
  · push Not at hg
    have hanti : AntitoneOn ψ (Set.Icc y (Real.pi / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y _) hcont.continuousOn
        (fun x _ => (hd x).hasDerivWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (Real.cos_le_one x))
        ((hgmono y x hy0 hx.1.le hx.2.le).trans hg.le)
    have := hanti ⟨le_rfl, hy1⟩ ⟨hy1, le_rfl⟩ hy1
    rw [hψ1] at this
    exact this

lemma arcsin_sub_le {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Real.arcsin l - l ≤ (Real.pi / 2 - 1) * l ^ 3 := by
  have h := psi_nonneg (Real.arcsin_nonneg.2 hl0) (Real.arcsin_le_pi_div_two l)
  rw [Real.sin_arcsin (by linarith) hl1] at h
  linarith

lemma le_arcsin {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : l ≤ Real.arcsin l := by
  have h := Real.sin_le (Real.arcsin_nonneg.2 hl0)
  rwa [Real.sin_arcsin (by linarith) hl1] at h

/-- `|arcsin λ − λ| ≤ (π/2 − 1)|λ|³` for `|λ| ≤ 1`. -/
lemma abs_arcsin_sub_le {l : ℝ} (hl : |l| ≤ 1) :
    |Real.arcsin l - l| ≤ (Real.pi / 2 - 1) * |l| ^ 3 := by
  rcases le_total 0 l with h | h
  · have h1 : l ≤ 1 := by rwa [abs_of_nonneg h] at hl
    rw [abs_of_nonneg (sub_nonneg.2 (le_arcsin h h1)), abs_of_nonneg h]
    exact arcsin_sub_le h h1
  · have h' : 0 ≤ -l := by linarith
    have h1 : -l ≤ 1 := by rwa [abs_of_nonpos h] at hl
    have ha := arcsin_sub_le h' h1
    have hb := le_arcsin h' h1
    rw [Real.arcsin_neg] at ha hb
    rw [abs_of_nonpos (by linarith), abs_of_nonpos h]
    nlinarith

/-! ## The closed form of `p_τ(λ)` -/

lemma coef_eval_rec (z : ℂ) (n : ℕ) :
    (coef (n + 2)).1.eval z = -2 * z * (coef (n + 1)).1.eval z - (coef n).1.eval z ∧
      (coef (n + 2)).2.eval z = -2 * z * (coef (n + 1)).2.eval z - (coef n).2.eval z := by
  simp only [coef, eval_sub, eval_neg, eval_mul, eval_C, eval_X]
  constructor <;> ring

lemma simPoly_eval_rec (z : ℂ) (n : ℕ) :
    (simPoly (n + 2)).eval z = -2 * z * (simPoly (n + 1)).eval z - (simPoly n).eval z := by
  have h := coef_eval_rec z n
  simp only [simPoly, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one]
  rw [h.1, h.2]
  ring

/-- The closed form `½[(1 + c)z₁^τ + (1 − c)z₂^τ]`, `z₁ = −λ + ic`, `z₂ = −λ − ic`. -/
def closedForm (l : ℝ) (τ : ℕ) : ℂ :=
  (1 / 2 : ℂ) * ((1 + (Real.sqrt (1 - l ^ 2) : ℂ)) *
      (-(l : ℂ) + Complex.I * (Real.sqrt (1 - l ^ 2) : ℂ)) ^ τ +
    (1 - (Real.sqrt (1 - l ^ 2) : ℂ)) * (-(l : ℂ) - Complex.I * (Real.sqrt (1 - l ^ 2) : ℂ)) ^ τ)

lemma simPoly_eval_eq {l : ℝ} (hl : |l| ≤ 1) (τ : ℕ) :
    (simPoly τ).eval (l : ℂ) = closedForm l τ := by
  have hl2 : l ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg l]
  have hc : ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (l : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  set c : ℂ := ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ)
  have hz1 : (-(l : ℂ) + Complex.I * c) ^ 2 = -2 * l * (-(l : ℂ) + Complex.I * c) - 1 := by
    linear_combination c ^ 2 * hI - hc
  have hz2 : (-(l : ℂ) - Complex.I * c) ^ 2 = -2 * l * (-(l : ℂ) - Complex.I * c) - 1 := by
    linear_combination c ^ 2 * hI - hc
  have hcf : ∀ n, closedForm l (n + 2) = -2 * l * closedForm l (n + 1) - closedForm l n := by
    intro n
    simp only [closedForm]
    have e1 : ∀ w : ℂ, w ^ (n + 2) = w ^ n * w ^ 2 := fun w => by ring
    have e2 : ∀ w : ℂ, w ^ (n + 1) = w ^ n * w := fun w => by ring
    rw [e1, e1, e2, e2, hz1, hz2]
    ring
  have key : ∀ n, (simPoly n).eval (l : ℂ) = closedForm l n ∧
      (simPoly (n + 1)).eval (l : ℂ) = closedForm l (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp only [simPoly, coef, closedForm, eval_mul, eval_add, eval_sub, eval_C, eval_X,
          eval_one, pow_zero]
        linear_combination (-(1 / 2 : ℂ)) * hI
      · simp only [simPoly, coef, closedForm, eval_mul, eval_add, eval_sub, eval_neg, eval_C,
          eval_X, eval_one]
        linear_combination ((l : ℂ) / 2) * hI - Complex.I * hc
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [simPoly_eval_rec, ih.1, ih.2, hcf]
  exact (key τ).1

/-! ## The bound -/

/-- `|p_τ(λ) − i^τ e^{iτλ}| ≤ ρ²(1 + (π/2 − 1)ρτ)` for `|λ| ≤ ρ ≤ 1`. -/
theorem sim_bound {l ρ : ℝ} (hl : |l| ≤ ρ) (hρ : ρ ≤ 1) (τ : ℕ) :
    ‖(simPoly τ).eval (l : ℂ) - Complex.I ^ τ * Complex.exp ((τ : ℂ) * Complex.I * (l : ℂ))‖ ≤
      ρ ^ 2 * (1 + (Real.pi / 2 - 1) * ρ * τ) := by
  have hl1 : |l| ≤ 1 := hl.trans hρ
  have hm1 : -1 ≤ l := by linarith [neg_abs_le l]
  have hp1 : l ≤ 1 := by linarith [le_abs_self l]
  rw [simPoly_eval_eq hl1]
  set θ := Real.arcsin l
  set c : ℝ := Real.sqrt (1 - l ^ 2)
  have he : Complex.exp ((θ : ℂ) * Complex.I) = (c : ℂ) + (l : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arcsin,
      Real.sin_arcsin hm1 hp1]
  have he' : Complex.exp ((-θ : ℝ) * Complex.I) = (c : ℂ) - (l : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_arcsin, Real.sin_arcsin hm1 hp1]
    push_cast; ring
  have hz1 : -(l : ℂ) + Complex.I * (c : ℂ) = Complex.I * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [he]; linear_combination (-(l : ℂ)) * Complex.I_sq
  have hz2 : -(l : ℂ) - Complex.I * (c : ℂ) =
      -Complex.I * Complex.exp ((-θ : ℝ) * Complex.I) := by
    rw [he']; linear_combination (-(l : ℂ)) * Complex.I_sq
  have hn1 : ‖Complex.I * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
    rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hn2 : ‖-Complex.I * Complex.exp ((-θ : ℝ) * Complex.I)‖ = 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hpow : (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) ^ τ =
      Complex.I ^ τ * Complex.exp ((τ : ℂ) * Complex.I * (θ : ℂ)) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc1 : 1 - c ≤ l ^ 2 := by
    have h0 : 0 ≤ 1 - l ^ 2 := by nlinarith [abs_nonneg l, sq_abs l]
    have h1 : 1 - l ^ 2 ≤ c := by
      rw [show c = Real.sqrt (1 - l ^ 2) from rfl]
      calc 1 - l ^ 2 = Real.sqrt ((1 - l ^ 2) ^ 2) := (Real.sqrt_sq h0).symm
        _ ≤ Real.sqrt (1 - l ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg l])
    linarith
  have hc1' : c ≤ 1 := by
    rw [show c = Real.sqrt (1 - l ^ 2) from rfl, Real.sqrt_le_one]; nlinarith [sq_nonneg l]
  -- the decomposition
  have hdec : closedForm l τ - Complex.I ^ τ * Complex.exp ((τ : ℂ) * Complex.I * (l : ℂ)) =
      ((((c - 1) / 2 : ℝ)) : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) ^ τ +
        ((((1 - c) / 2 : ℝ)) : ℂ) * (-Complex.I * Complex.exp ((-θ : ℝ) * Complex.I)) ^ τ +
        Complex.I ^ τ * (Complex.exp ((τ : ℂ) * Complex.I * (θ : ℂ)) -
          Complex.exp ((τ : ℂ) * Complex.I * (l : ℂ))) := by
    simp only [closedForm]
    rw [hz1, hz2, hpow]
    push_cast
    ring
  have hexp : ‖Complex.exp ((τ : ℂ) * Complex.I * (θ : ℂ)) -
      Complex.exp ((τ : ℂ) * Complex.I * (l : ℂ))‖ ≤ τ * |θ - l| := by
    have hfac : Complex.exp ((τ : ℂ) * Complex.I * (θ : ℂ)) -
        Complex.exp ((τ : ℂ) * Complex.I * (l : ℂ)) =
        Complex.exp ((τ : ℂ) * Complex.I * (l : ℂ)) *
          (Complex.exp (Complex.I * ((τ * (θ - l) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [hfac, norm_mul, show (τ : ℂ) * Complex.I * (l : ℂ) = ((τ * l : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg τ)]
  have harc := abs_arcsin_sub_le hl1
  rw [hdec]
  calc ‖_ + _ + _‖ ≤ (1 - c) / 2 + (1 - c) / 2 + τ * |θ - l| := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [norm_mul, norm_pow, hn1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith)]
          linarith
        · rw [norm_mul, norm_pow, hn2, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
        · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
          exact hexp
    _ ≤ l ^ 2 + τ * ((Real.pi / 2 - 1) * |l| ^ 3) := by
        have : (τ : ℝ) * |θ - l| ≤ τ * ((Real.pi / 2 - 1) * |l| ^ 3) :=
          mul_le_mul_of_nonneg_left harc (Nat.cast_nonneg τ)
        linarith
    _ ≤ ρ ^ 2 * (1 + (Real.pi / 2 - 1) * ρ * τ) := by
        have hρ0 : 0 ≤ ρ := (abs_nonneg l).trans hl
        have hpi : 0 ≤ Real.pi / 2 - 1 := by linarith [Real.pi_gt_three]
        have h2 : l ^ 2 ≤ ρ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg l) hl 2
        have h3 : |l| ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (abs_nonneg l) hl 3
        have h4 : (τ : ℝ) * ((Real.pi / 2 - 1) * |l| ^ 3) ≤ τ * ((Real.pi / 2 - 1) * ρ ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hpi) (Nat.cast_nonneg τ)
        nlinarith

end

end QCertBench.CTDTWALK
