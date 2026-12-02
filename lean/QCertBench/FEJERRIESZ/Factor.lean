import QCertBench.FEJERRIESZ.Basic

/-!
# FEJERRIESZ: the root pairing (MW23 (34)–(44))

`factor`: if `z^{−n}R(z)` is real and `≥ 0` on `𝕋` and `deg R ≤ 2n`, then
`z^{−n}R(z) = |Q(z)|²` on `𝕋` for some `Q` of degree at most `n`. By induction on `n`:
* `R = 0`: `Q = 0`;
* a root at `0` (then `R_{2n} = R_0* = 0` too, by (35)): `R = xR₁`, and `n` drops by one;
* otherwise `deg R = 2n` and `R` has a root `w ≠ 0`. With `w' = 1/w̄`, `(x − w)(x − w')` divides `R`:
  - `|w| ≠ 1`: `w'` is another root (`root_pair`, MW23's pairs `(wᵢ, 1/wᵢ*)`);
  - `|w| = 1`: `w' = w` and `w` is a double root (`deriv_zero_of_min`; MW23 argue by the local form
    of an analytic function, here the derivative of `θ ↦ e^{−inθ}R(e^{iθ}) ≥ 0` at its zero);

  and on `𝕋`, `(z − w)(z − w') = −(z/w̄)|z − w|²` (MW23's identity before (36)), so
  `z^{−n}R(z) = |z − w|² · z^{−(n−1)}R₂(z)` with `R₂ = −(1/w̄)R₁`, nonnegative on `𝕋` (at `z = w`
  by continuity, `NN_extend`); `Q = (x − w)Q₂`.
-/

namespace QCertBench.FEJERRIESZ

open Complex Polynomial Finset Filter Topology

noncomputable section

/-! ## The pair factor -/

/-- `(x − w)(x − 1/w̄)`. -/
def pairFactor (w : ℂ) : ℂ[X] := (X - C w) * (X - C ((starRingEnd ℂ) w)⁻¹)

lemma eval_pairFactor {w z : ℂ} (hw : w ≠ 0) (hz : ‖z‖ = 1) :
    (pairFactor w).eval z = -((starRingEnd ℂ) w)⁻¹ * z * ((‖z - w‖ ^ 2 : ℝ) : ℂ) := by
  have hz0 := ne_zero_of_norm_one hz
  have hcw : (starRingEnd ℂ) w ≠ 0 := (_root_.map_ne_zero _).2 hw
  have hn : ((‖z - w‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) (z - w) * (z - w) := by
    rw [Complex.conj_mul']
    push_cast
    ring
  rw [hn, map_sub, conj_eq_inv_of_norm_one hz, pairFactor, eval_mul, eval_sub, eval_sub, eval_X,
    eval_C, eval_C]
  field_simp
  ring

lemma natDegree_pairFactor (w : ℂ) : (pairFactor w).natDegree = 2 := by
  rw [pairFactor, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
    natDegree_X_sub_C]

lemma pairFactor_ne_zero (w : ℂ) : pairFactor w ≠ 0 :=
  mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)

/-- `z^{−(n+1)}((x − w)(x − 1/w̄)R₁)(z) = |z − w|² · z^{−n}(−(1/w̄)R₁)(z)` on `𝕋`. -/
lemma hv_pair {n : ℕ} {w z : ℂ} (R₁ : ℂ[X]) (hw : w ≠ 0) (hz : ‖z‖ = 1) :
    hv (n + 1) (pairFactor w * R₁) z =
      ((‖z - w‖ ^ 2 : ℝ) : ℂ) * hv n (C (-((starRingEnd ℂ) w)⁻¹) * R₁) z := by
  have hz0 := ne_zero_of_norm_one hz
  rw [hv, hv, eval_mul, eval_pairFactor hw hz, eval_mul, eval_C, pow_succ]
  field_simp

/-! ## Divisibility -/

lemma pair_dvd_of_ne {R : ℂ[X]} {w : ℂ} (hne : w ≠ ((starRingEnd ℂ) w)⁻¹) (h0 : R.eval w = 0)
    (h1 : R.eval ((starRingEnd ℂ) w)⁻¹ = 0) : pairFactor w ∣ R := by
  set u := ((starRingEnd ℂ) w)⁻¹
  have hR : (X - C w) * (R /ₘ (X - C w)) = R := mul_divByMonic_eq_iff_isRoot.mpr h0
  have hS : (R /ₘ (X - C w)).eval u = 0 := by
    have := h1
    rw [← hR, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  have hS2 : (X - C u) * ((R /ₘ (X - C w)) /ₘ (X - C u)) = R /ₘ (X - C w) :=
    mul_divByMonic_eq_iff_isRoot.mpr hS
  exact ⟨(R /ₘ (X - C w)) /ₘ (X - C u), by rw [pairFactor, mul_assoc, hS2, hR]⟩

lemma pair_dvd_of_circle {R : ℂ[X]} {w : ℂ} (hw : ‖w‖ = 1) (h0 : R.eval w = 0)
    (h1 : R.derivative.eval w = 0) : pairFactor w ∣ R := by
  have hu : ((starRingEnd ℂ) w)⁻¹ = w := inv_conj_of_norm_one hw
  have hR : (X - C w) * (R /ₘ (X - C w)) = R := mul_divByMonic_eq_iff_isRoot.mpr h0
  have hS : (R /ₘ (X - C w)).eval w = 0 := by
    rw [← hR, derivative_mul] at h1
    simpa using h1
  have hS2 : (X - C w) * ((R /ₘ (X - C w)) /ₘ (X - C w)) = R /ₘ (X - C w) :=
    mul_divByMonic_eq_iff_isRoot.mpr hS
  exact ⟨(R /ₘ (X - C w)) /ₘ (X - C w), by rw [pairFactor, hu, mul_assoc, hS2, hR]⟩

lemma ne_inv_conj {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≠ 1) : w ≠ ((starRingEnd ℂ) w)⁻¹ := by
  intro h
  apply hw
  have hcw : (starRingEnd ℂ) w ≠ 0 := (_root_.map_ne_zero _).2 hw0
  have h1 : w * (starRingEnd ℂ) w = 1 := by
    calc w * (starRingEnd ℂ) w = ((starRingEnd ℂ) w)⁻¹ * (starRingEnd ℂ) w := by rw [← h]
      _ = 1 := inv_mul_cancel₀ hcw
  have h2 : ‖w‖ ^ 2 = 1 := by
    have := congrArg (fun x : ℂ => ‖x‖) h1
    simpa [norm_mul, Complex.norm_conj, sq] using this
  nlinarith [norm_nonneg w]

/-! ## Even multiplicity on the circle -/

lemma hasDerivAt_expI (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (t * I * c)) (cexp (θ * I * c) * (I * c)) θ := by
  have := (((hasDerivAt_id θ).ofReal_comp).mul_const (I * c)).cexp
  convert this using 1
  · funext t
    simp only [id]
    ring_nf
  · simp only [id]
    push_cast
    ring_nf

lemma hv_expI (n : ℕ) (R : ℂ[X]) (θ : ℝ) :
    hv n R (cexp (θ * I)) = cexp (θ * I * (-(n : ℂ))) * R.eval (cexp (θ * I * 1)) := by
  rw [hv, mul_one, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  congr 2
  ring

/-- **A root on `𝕋` is a double root.** If `z^{−n}R(z)` is real and `≥ 0` on `𝕋` and
`R(w) = 0` with `|w| = 1`, then `R'(w) = 0`. -/
lemma deriv_zero_of_min {n : ℕ} {R : ℂ[X]} (hnn : ∀ z : ℂ, ‖z‖ = 1 → NN (hv n R z)) {w : ℂ}
    (hw : ‖w‖ = 1) (h0 : R.eval w = 0) : R.derivative.eval w = 0 := by
  set θ₀ := arg w
  have hwθ : cexp (θ₀ * I) = w := by
    have := norm_mul_exp_arg_mul_I w
    rwa [hw, Complex.ofReal_one, one_mul] at this
  set g : ℝ → ℂ := fun t => cexp (t * I * (-(n : ℂ))) * R.eval (cexp (t * I * 1)) with hg
  have hgv : ∀ t : ℝ, g t = hv n R (cexp (t * I)) := fun t => (hv_expI n R t).symm
  -- the derivative of `g`
  have hE := hasDerivAt_expI (-(n : ℂ)) θ₀
  have hP : HasDerivAt (fun t : ℝ => R.eval (cexp (t * I * 1)))
      (R.derivative.eval (cexp (θ₀ * I * 1)) * (cexp (θ₀ * I * 1) * (I * 1))) θ₀ := by
    have := (R.hasDerivAt (cexp (θ₀ * I * 1))).comp θ₀ (hasDerivAt_expI 1 θ₀)
    exact this
  have hG := hE.mul hP
  set g' := cexp (θ₀ * I * (-(n : ℂ))) * (I * (-(n : ℂ))) * R.eval (cexp (θ₀ * I * 1)) +
    cexp (θ₀ * I * (-(n : ℂ))) *
      (R.derivative.eval (cexp (θ₀ * I * 1)) * (cexp (θ₀ * I * 1) * (I * 1))) with hg'
  -- real and imaginary parts
  have hre := (Complex.reCLM.hasFDerivAt (x := g θ₀)).comp_hasDerivAt θ₀ hG
  have him := (Complex.imCLM.hasFDerivAt (x := g θ₀)).comp_hasDerivAt θ₀ hG
  have hmin : IsLocalMin (Complex.reCLM ∘ g) θ₀ := by
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [Function.comp, Complex.reCLM_apply]
    rw [hgv, hgv, hwθ, hv, h0, mul_zero, Complex.zero_re]
    exact (hnn _ (Complex.norm_exp_ofReal_mul_I t)).2
  have h1 : (Complex.reCLM g') = 0 := hmin.hasDerivAt_eq_zero hre
  have hconst : (Complex.imCLM ∘ g) = fun _ => (0 : ℝ) := by
    funext t
    simp only [Function.comp, Complex.imCLM_apply]
    rw [hgv]
    exact (hnn _ (Complex.norm_exp_ofReal_mul_I t)).1
  rw [hconst] at him
  have h2 : (Complex.imCLM g') = 0 := him.unique (hasDerivAt_const θ₀ (0 : ℝ))
  have hg0 : g' = 0 := by
    apply Complex.ext
    · simpa using h1
    · simpa using h2
  rw [hg', mul_one, hwθ, h0, mul_zero, zero_add] at hg0
  have hne1 : cexp (θ₀ * I * (-(n : ℂ))) ≠ 0 := Complex.exp_ne_zero _
  have hne2 : w * (I * 1) ≠ 0 := mul_ne_zero (ne_zero_of_norm_one hw) (by simp)
  rcases mul_eq_zero.mp hg0 with h | h
  · exact absurd h hne1
  · exact (mul_eq_zero.mp h).resolve_right hne2

/-! ## Nonnegativity at the removed point -/

lemma NN_extend {n : ℕ} {R : ℂ[X]} {w : ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → z ≠ w → NN (hv n R z)) : ∀ z : ℂ, ‖z‖ = 1 → NN (hv n R z) := by
  intro z hz
  by_cases hzw : z = w
  swap
  · exact h z hz hzw
  subst hzw
  have hz0 := ne_zero_of_norm_one hz
  set f : ℝ → ℂ := fun t => z * cexp (t * I) with hf
  have hf0 : f 0 = z := by simp [hf]
  have hcont : ContinuousAt (fun t => hv n R (f t)) 0 := by
    have h1 : ContinuousAt (hv n R) (f 0) := by
      rw [hf0]
      exact ((continuousAt_inv₀ hz0).pow n).mul R.continuous.continuousAt
    exact h1.comp (by fun_prop)
  have htend : Tendsto (fun t => hv n R (f t)) (𝓝[>] (0 : ℝ)) (𝓝 (hv n R z)) := by
    have := hcont.tendsto
    rw [hf0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine isClosed_NN.mem_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hft : ‖f t‖ = 1 := by
    rw [hf, norm_mul, hz, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine h (f t) hft fun heq => ?_
  have h1 : cexp (t * I) = 1 := by
    have : z * cexp (t * I) = z * 1 := by rw [mul_one]; exact heq
    exact mul_left_cancel₀ hz0 this
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  have hk' : t = 2 * Real.pi * k := by
    have := congrArg Complex.im hk
    simp at this
    linarith
  have hpi := Real.pi_gt_three
  have hkpos : (0 : ℝ) < k := by
    by_contra hneg
    have hneg' : (k : ℝ) ≤ 0 := not_lt.mp hneg
    nlinarith [ht.1]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Int.cast_pos.1 hkpos)
  nlinarith [ht.2]

/-! ## The induction -/

theorem factor : ∀ (n : ℕ) (R : ℂ[X]), R.natDegree ≤ 2 * n →
    (∀ z : ℂ, ‖z‖ = 1 → NN (hv n R z)) →
    ∃ Q : ℂ[X], Q.natDegree ≤ n ∧ ∀ z : ℂ, ‖z‖ = 1 → hv n R z = ((‖Q.eval z‖ ^ 2 : ℝ) : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro R hR hnn
    have hRC : R = C (R.coeff 0) := eq_C_of_natDegree_le_zero (by simpa using hR)
    have hval : ∀ z : ℂ, hv 0 R z = R.coeff 0 := fun z => by
      rw [hv, pow_zero, one_mul, hRC, eval_C, coeff_C_zero]
    obtain ⟨r, hr, hreq⟩ := NN_iff.1 (hnn 1 (by simp))
    refine ⟨C ((Real.sqrt r : ℝ) : ℂ), by simp, fun z _ => ?_⟩
    rw [hval, eval_C, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr, ← hreq,
      hval]
  | succ n ih =>
    intro R hR hnn
    have hreal : ∀ z : ℂ, ‖z‖ = 1 → (hv (n + 1) R z).im = 0 := fun z hz => (hnn z hz).1
    by_cases hR0 : R = 0
    · exact ⟨0, by simp, fun z _ => by simp [hv, hR0]⟩
    by_cases hc0 : R.coeff 0 = 0
    · -- a root at `0`
      have htop : R.coeff (2 * (n + 1)) = 0 := by
        rw [coeff_top_eq hR hreal, hc0, map_zero]
      have hR1 : R = X * R.divX := by
        have := X_mul_divX_add R
        rw [hc0, C_0, add_zero] at this
        exact this.symm
      have hdeg : R.divX.natDegree ≤ 2 * n := by
        rw [natDegree_divX_eq_natDegree_tsub_one]
        have hne : R.natDegree ≠ 2 * (n + 1) := by
          intro h
          rw [← h] at htop
          exact leadingCoeff_ne_zero.2 hR0 htop
        omega
      have hv1 : ∀ z : ℂ, ‖z‖ = 1 → hv (n + 1) R z = hv n R.divX z := by
        intro z hz
        have hz0 := ne_zero_of_norm_one hz
        conv_lhs => rw [hR1]
        rw [hv, hv, eval_mul, eval_X, pow_succ]
        field_simp
      obtain ⟨Q, hQ, hQe⟩ := ih R.divX hdeg fun z hz => by rw [← hv1 z hz]; exact hnn z hz
      exact ⟨Q, by omega, fun z hz => by rw [hv1 z hz]; exact hQe z hz⟩
    · -- a root `w ≠ 0`
      have htop : R.coeff (2 * (n + 1)) ≠ 0 := by
        rw [coeff_top_eq hR hreal]
        exact (_root_.map_ne_zero _).2 hc0
      have hdegR : R.natDegree = 2 * (n + 1) := le_antisymm hR (le_natDegree_of_ne_zero htop)
      obtain ⟨w, hw⟩ := Complex.exists_root (f := R) (by
        rw [degree_eq_natDegree hR0, hdegR]
        exact_mod_cast (show 0 < 2 * (n + 1) by omega))
      have hw' : R.eval w = 0 := hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hc0 (by rw [coeff_zero_eq_eval_zero]; exact hw')
      have hdvd : pairFactor w ∣ R := by
        by_cases hw1 : ‖w‖ = 1
        · exact pair_dvd_of_circle hw1 hw' (deriv_zero_of_min hnn hw1 hw')
        · exact pair_dvd_of_ne (ne_inv_conj hw0 hw1) hw' (root_pair hR hreal hw0 hw')
      obtain ⟨R₁, hR₁⟩ := hdvd
      have hR₁0 : R₁ ≠ 0 := by
        rintro rfl
        exact hR0 (by rw [hR₁, mul_zero])
      have hdeg1 : R₁.natDegree ≤ 2 * n := by
        have := congrArg natDegree hR₁
        rw [natDegree_mul (pairFactor_ne_zero w) hR₁0, natDegree_pairFactor, hdegR] at this
        omega
      set R₂ := C (-((starRingEnd ℂ) w)⁻¹) * R₁ with hR₂
      have hdeg2 : R₂.natDegree ≤ 2 * n := (natDegree_C_mul_le _ _).trans hdeg1
      have hkey : ∀ z : ℂ, ‖z‖ = 1 →
          hv (n + 1) R z = ((‖z - w‖ ^ 2 : ℝ) : ℂ) * hv n R₂ z := fun z hz => by
        rw [hR₁]
        exact hv_pair R₁ hw0 hz
      have hnn2 : ∀ z : ℂ, ‖z‖ = 1 → NN (hv n R₂ z) := by
        apply NN_extend (w := w)
        intro z hz hzw
        have hpos : (0 : ℝ) < ‖z - w‖ ^ 2 := by
          have : z - w ≠ 0 := sub_ne_zero.mpr hzw
          positivity
        have e : hv n R₂ z = hv (n + 1) R z / ((‖z - w‖ ^ 2 : ℝ) : ℂ) := by
          rw [hkey z hz]
          have : ((‖z - w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
          field_simp
        rw [e]
        exact NN_div (hnn z hz) hpos
      obtain ⟨Q₁, hQ₁, hQ₁e⟩ := ih R₂ hdeg2 hnn2
      refine ⟨(X - C w) * Q₁, ?_, fun z hz => ?_⟩
      · refine (natDegree_mul_le).trans ?_
        rw [natDegree_X_sub_C]
        omega
      · rw [hkey z hz, hQ₁e z hz, eval_mul, eval_sub, eval_X, eval_C, norm_mul, mul_pow]
        push_cast
        ring

end

end QCertBench.FEJERRIESZ
