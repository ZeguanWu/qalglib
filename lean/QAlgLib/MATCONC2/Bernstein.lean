import QAlgLib.MATCONC.Main
import QAlgLib.MATCONC2.Scalar
import QAlgLib.MATCONC2.StatementB2

/-!
# MATCONC2: the matrix Bernstein inequality (Tropp's proof)

`Tro12`: J. A. Tropp, arXiv:1004.4389v7. `Liu26` cites [42] = `Tro12` for the matrix Bernstein
inequality; the matching theorem is Theorem 1.6 with `d₁ = d₂ = N`, which Tropp obtains by applying
Theorem 6.1 to the self-adjoint dilation (Remark 6.3, pp. 24–25). This file follows that proof for
random matrices that are bounded at every point; `MainB2.lean` reduces the almost sure bound to this.

* **Lemma 6.7** (p. 25): `E e^{θX} ≼ I + g·E X² ≼ exp(g·E X²)` for a mean-zero Hermitian `X` with
  `λ_max(X) ≤ R`, `g = bernG θ R` (`integral_exp_le`); with the operator monotone logarithm
  (Mathlib's `CFC.log_le_log`, `Tro12` (2.8)), `log E e^{θX} ≼ g·E X²` (`log_integral_exp_le`).
* **Corollary 3.3** (pp. 10–11): `E tr exp(H + X) ≤ tr exp(H + log E e^X)`, by Lieb's theorem
  (`MATCONC.lieb`) and Jensen's inequality (Mathlib's `ConcaveOn.le_map_integral`) on the closed convex
  set `{A ≽ e^{−K} I}` of positive definite matrices (`integral_trExp_le`).
* **Lemma 3.4** (p. 11): `E tr exp(H + ∑_k X_k) ≤ tr exp(H + ∑_k log E e^{X_k})` for independent `X_k`,
  one variable at a time. Tropp conditions on the first variables; here the expectation over one
  variable is taken first, by independence and Fubini's theorem (`integral_indep`), and the induction
  runs over the index set with a general Hermitian `H` (`integral_trExp_sum_le`).
* **Corollary 3.7 and Theorem 6.1** (pp. 12, 25–26): `E tr e^{θ∑X_k} ≤ d·e^{g v}` when
  `∑_k E X_k² ≼ vI`. As in item MATCONC, the order is used before the trace is taken
  (`MATCONC.trExp_le`), so the monotonicity (2.5) of the trace exponential is not needed
  (`integral_trExp_sum_le_exp`).
* **Proposition 3.1** (pp. 9–10) and the dilation (2.10)–(2.12): `e^{θ‖Y‖} ≤ tr e^{θ𝒮(Y)}`
  (`MATCONC.exp_norm_le_trExp`), and `‖𝒮(B)‖ ≤ ‖B‖` (`norm_dil_le`). For Hermitian `Z`,
  `𝒮(Z)² = diag(Z², Z²)`, so the variance of the dilated sum is `v = ‖∑_p E Z_p²‖`, and `d = 2N`
  (`prob_lt_norm_le_exp`).
* **The choice** `θ = log(1 + Rt/v)/R` (p. 26, `bennett_exponent_le`) gives the bound
  `2N exp(−t²/(2(v + Rt/3)))` for every `v > 0` with `‖∑_p E Z_p²‖ ≤ v` (`prob_lt_norm_le`).
-/

namespace QAlgLib.MATCONC2

open MeasureTheory ProbabilityTheory Matrix QAlgLib.MMW QAlgLib.MATCONC
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ## Integrals of bounded random matrices -/

/-- A continuous function of a bounded random element of a proper space is integrable. -/
lemma integrable_comp_bdd {D E : Type*} [NormedAddCommGroup D] [ProperSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] [SecondCountableTopology D] [NormedAddCommGroup E] {g : D → E}
    (hg : Continuous g) {X : Ω → D} (hX : Measurable X) {K : ℝ} (hK : ∀ ω, ‖X ω‖ ≤ K) :
    Integrable (fun ω => g (X ω)) P := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : D) K).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound (hg.comp_aestronglyMeasurable hX.aestronglyMeasurable) C
    (ae_of_all _ fun ω => hC _ (mem_closedBall_zero_iff.2 (hK ω)))

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix exponential is continuous. Its rational scalars are restricted from `ℂ`, as in item
EXACTAMP. -/
lemma continuous_matExp : Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := by
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous

lemma continuous_trExp : Continuous (trExp : Matrix n n ℂ → ℝ) :=
  Complex.continuous_re.comp (continuous_id.matrix_trace.comp continuous_matExp)

lemma integrable_exp_smul {X : Ω → Matrix n n ℂ} (hX : Measurable X) {K : ℝ}
    (hK : ∀ ω, ‖X ω‖ ≤ K) (c : ℂ) : Integrable (fun ω => NormedSpace.exp (c • X ω)) P :=
  integrable_comp_bdd (g := fun A => NormedSpace.exp (c • A))
    (continuous_matExp.comp (continuous_const_smul c)) hX hK

lemma integrable_trExp_add {X : Ω → Matrix n n ℂ} (hX : Measurable X) {K : ℝ}
    (hK : ∀ ω, ‖X ω‖ ≤ K) (H : Matrix n n ℂ) : Integrable (fun ω => trExp (H + X ω)) P :=
  integrable_comp_bdd (g := fun A => trExp (H + A))
    (continuous_trExp.comp (continuous_const.add continuous_id)) hX hK

omit [IsProbabilityMeasure P] in
/-- The entries of the integral of a random matrix are the integrals of its entries. -/
lemma integral_apply_apply {Y : Ω → Matrix n n ℂ} (hY : Integrable Y P) (i j : n) :
    (∫ ω, Y ω ∂P) i j = ∫ ω, Y ω i j ∂P := by
  let L : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have h := L.integral_comp_comm hY
  simpa [L] using h.symm

omit [IsProbabilityMeasure P] in
/-- For an integrable random matrix, the entrywise expectation is the integral. -/
lemma expect_eq_integral {Y : Ω → Matrix n n ℂ} (hY : Integrable Y P) :
    expect P Y = ∫ ω, Y ω ∂P := by
  ext i j
  simp [expect, integral_apply_apply hY]

/-! ## Spectral facts -/

lemma eigenvalues_le_of_psd {X : Matrix n n ℂ} (hX : X.IsHermitian) {R : ℝ}
    (h : ((R : ℂ) • 1 - X).PosSemidef) (i : n) : hX.eigenvalues i ≤ R := by
  have e : (R : ℂ) • (1 : Matrix n n ℂ) - X = specFun hX (fun x => R - x) := by
    rw [specFun_sub, specFun_id, specFun_const]
  rw [e] at h
  exact sub_nonneg.1 (nonneg_of_specFun_psd hX _ h i)

lemma abs_eigenvalues_le_norm {X : Matrix n n ℂ} (hX : X.IsHermitian) (i : n) :
    |hX.eigenvalues i| ≤ ‖X‖ := by
  have : Nonempty n := ⟨i⟩
  simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem (hX.eigenvalues_mem_spectrum_real i)

lemma trExp_nonneg {A : Matrix n n ℂ} (hA : A.IsHermitian) : 0 ≤ trExp A := by
  rw [trExp, exp_eq_specFun hA, trace_specFun, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by
    simp only [Complex.ofReal_re]
    exact (Real.exp_pos _).le

omit [Fintype n] in
/-- A matrix `A ≽ cI` with `c > 0` is positive definite. -/
lemma posDef_of_le {A : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (h : (c : ℂ) • (1 : Matrix n n ℂ) ≤ A) :
    A.PosDef := by
  have h' := Matrix.le_iff.1 h
  have e : A = (c : ℂ) • (1 : Matrix n n ℂ) + (A - (c : ℂ) • 1) := by abel
  rw [e]
  exact (PosDef.one.smul (Complex.zero_lt_real.2 hc)).add_posSemidef h'

/-- `e^{−θK} I ≼ e^{θX}` for Hermitian `X` with `‖X‖ ≤ K` and `θ ≥ 0`. -/
lemma le_exp_smul {X : Matrix n n ℂ} (hX : X.IsHermitian) {K θ : ℝ} (hθ : 0 ≤ θ) (hK : ‖X‖ ≤ K) :
    ((Real.exp (-(θ * K)) : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ NormedSpace.exp ((θ : ℂ) • X) := by
  rw [Matrix.le_iff, exp_smul_eq_specFun hX θ, ← specFun_const hX (Real.exp (-(θ * K))),
    ← specFun_sub]
  refine specFun_psd hX _ fun i => sub_nonneg.2 (Real.exp_le_exp.2 ?_)
  have h1 := abs_eigenvalues_le_norm hX i
  have h2 : -K ≤ hX.eigenvalues i := by linarith [neg_abs_le (hX.eigenvalues i)]
  nlinarith

/-- **`Tro12` Lemma 6.7, pointwise** (transfer rule (2.2)): `e^{θX} ≼ I + θX + g X²` when
`λ_max(X) ≤ R`. -/
lemma exp_smul_le_quad {X : Matrix n n ℂ} (hX : X.IsHermitian) {R θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ)
    (h : ((R : ℂ) • 1 - X).PosSemidef) :
    NormedSpace.exp ((θ : ℂ) • X) ≤ 1 + (θ : ℂ) • X + ((bernG θ R : ℝ) : ℂ) • X ^ 2 := by
  have e : specFun hX (fun x => 1 + θ * x + bernG θ R * x ^ 2) =
      1 + (θ : ℂ) • X + ((bernG θ R : ℝ) : ℂ) • X ^ 2 := by
    rw [specFun_add, specFun_add, specFun_const, specFun_smul hX θ (fun x => x), specFun_id,
      specFun_smul hX (bernG θ R) (fun x => x ^ 2), specFun_sq]
    simp
  rw [Matrix.le_iff, exp_smul_eq_specFun hX θ, ← e, ← specFun_sub]
  exact specFun_psd hX _ fun i => sub_nonneg.2 (exp_le_quad hθ hR (eigenvalues_le_of_psd hX h i))

/-! ## Lemma 6.7 -/

section OneMatrix

variable {X : Ω → Matrix n n ℂ} (hX : Measurable X) (hherm : ∀ ω, (X ω).IsHermitian) {K : ℝ}
  (hK : ∀ ω, ‖X ω‖ ≤ K)
include hX hherm hK

/-- **`Tro12` Lemma 6.7**: `E e^{θX} ≼ I + g·E X²` for mean-zero `X` with `λ_max(X) ≤ R`. -/
theorem integral_exp_le {R θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ)
    (hle : ∀ ω, ((R : ℂ) • 1 - X ω).PosSemidef) (hmean : ∫ ω, X ω ∂P = 0) :
    ∫ ω, NormedSpace.exp ((θ : ℂ) • X ω) ∂P ≤ 1 + ((bernG θ R : ℝ) : ℂ) • ∫ ω, X ω ^ 2 ∂P := by
  have hint1 : Integrable (fun ω => NormedSpace.exp ((θ : ℂ) • X ω)) P :=
    integrable_exp_smul hX hK _
  have hintX : Integrable (fun ω => (θ : ℂ) • X ω) P :=
    integrable_comp_bdd (g := fun A => (θ : ℂ) • A) (continuous_const_smul _) hX hK
  have hint2 : Integrable (fun ω => ((bernG θ R : ℝ) : ℂ) • X ω ^ 2) P :=
    integrable_comp_bdd (g := fun A => ((bernG θ R : ℝ) : ℂ) • A ^ 2)
      (by fun_prop) hX hK
  have hintA : Integrable (fun ω => (1 : Matrix n n ℂ) + (θ : ℂ) • X ω) P :=
    integrable_comp_bdd (g := fun A => (1 : Matrix n n ℂ) + (θ : ℂ) • A)
      (continuous_const.add (continuous_const_smul _)) hX hK
  have hintB : Integrable
      (fun ω => (1 : Matrix n n ℂ) + (θ : ℂ) • X ω + ((bernG θ R : ℝ) : ℂ) • X ω ^ 2) P :=
    integrable_comp_bdd (g := fun A => (1 : Matrix n n ℂ) + (θ : ℂ) • A + ((bernG θ R : ℝ) : ℂ) • A ^ 2)
      (by fun_prop) hX hK
  have hmono : ∫ ω, NormedSpace.exp ((θ : ℂ) • X ω) ∂P ≤
      ∫ ω, ((1 : Matrix n n ℂ) + (θ : ℂ) • X ω + ((bernG θ R : ℝ) : ℂ) • X ω ^ 2) ∂P :=
    integral_mono hint1 hintB fun ω => exp_smul_le_quad (hherm ω) hR hθ (hle ω)
  have e2 : ∫ ω, ((1 : Matrix n n ℂ) + (θ : ℂ) • X ω + ((bernG θ R : ℝ) : ℂ) • X ω ^ 2) ∂P =
      1 + ((bernG θ R : ℝ) : ℂ) • ∫ ω, X ω ^ 2 ∂P := by
    rw [integral_add hintA hint2, integral_add (integrable_const _) hintX, integral_const,
      integral_smul, integral_smul, hmean]
    simp
  rw [e2] at hmono
  exact hmono

omit [IsProbabilityMeasure P] hX hK in
/-- `0 ≼ E X²`. -/
lemma integral_sq_nonneg : 0 ≤ ∫ ω, X ω ^ 2 ∂P := by
  refine integral_nonneg fun ω => ?_
  show (0 : Matrix n n ℂ) ≤ X ω ^ 2
  rw [Matrix.nonneg_iff_posSemidef, sq]
  have h := posSemidef_conjTranspose_mul_self (X ω)
  rwa [(hherm ω).eq] at h

/-- **`Tro12` Lemma 6.7 with the operator monotone logarithm**: `log E e^{θX} ≼ g·E X²`. -/
theorem log_integral_exp_le {R θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ)
    (hle : ∀ ω, ((R : ℂ) • 1 - X ω).PosSemidef) (hmean : ∫ ω, X ω ∂P = 0) :
    CFC.log (∫ ω, NormedSpace.exp ((θ : ℂ) • X ω) ∂P) ≤
      ((bernG θ R : ℝ) : ℂ) • ∫ ω, X ω ^ 2 ∂P := by
  set E := ∫ ω, X ω ^ 2 ∂P with hEdef
  have hE : E.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (integral_sq_nonneg hherm)).1
  set gE := ((bernG θ R : ℝ) : ℂ) • E with hgEdef
  have hgE : gE.IsHermitian := IsSelfAdjoint.smul (Complex.conj_ofReal _) hE
  have h1 := integral_exp_le hX hherm hK hR hθ hle hmean
  have h2 : 1 + gE ≤ NormedSpace.exp gE := by
    have e : specFun hgE (fun x => 1 + x) = 1 + gE := by
      rw [specFun_add, specFun_const, specFun_id]
      simp
    rw [Matrix.le_iff, exp_eq_specFun hgE, ← e, ← specFun_sub]
    exact specFun_psd hgE _ fun i => sub_nonneg.2 (by linarith [Real.add_one_le_exp (hgE.eigenvalues i)])
  have hlow : ((Real.exp (-(θ * K)) : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤
      ∫ ω, NormedSpace.exp ((θ : ℂ) • X ω) ∂P := by
    have hint1 : Integrable (fun ω => NormedSpace.exp ((θ : ℂ) • X ω)) P :=
      integrable_exp_smul hX hK _
    have := integral_mono (integrable_const (((Real.exp (-(θ * K)) : ℝ) : ℂ) • (1 : Matrix n n ℂ)))
      hint1 fun ω => le_exp_smul (hherm ω) hθ (hK ω)
    simpa using this
  have hpos : IsStrictlyPositive (∫ ω, NormedSpace.exp ((θ : ℂ) • X ω) ∂P) :=
    Matrix.isStrictlyPositive_iff_posDef.2 (posDef_of_le (Real.exp_pos _) hlow)
  calc CFC.log (∫ ω, NormedSpace.exp ((θ : ℂ) • X ω) ∂P) ≤ CFC.log (NormedSpace.exp gE) :=
        CFC.log_le_log (h1.trans h2) hpos
    _ = gE := CFC.log_exp gE hgE

/-- **`Tro12` Corollary 3.3**: `E tr exp(H + X) ≤ tr exp(H + log E e^X)` for a fixed Hermitian `H`, by
Lieb's theorem and Jensen's inequality. -/
theorem integral_trExp_le {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ∫ ω, trExp (H + X ω) ∂P ≤ trExp (H + CFC.log (∫ ω, NormedSpace.exp (X ω) ∂P)) := by
  set c : ℝ := Real.exp (-(1 * K)) with hc_def
  have hc : 0 < c := Real.exp_pos _
  set s : Set (Matrix n n ℂ) := Set.Ici ((c : ℂ) • 1) with hs
  have hmem : ∀ ω, NormedSpace.exp (X ω) ∈ s := fun ω => by
    have h := le_exp_smul (hherm ω) zero_le_one (hK ω)
    rw [Complex.ofReal_one, one_smul] at h
    exact h
  have hsub : s ⊆ {A | A.PosDef} := fun A hA => posDef_of_le hc hA
  have hconc : ConcaveOn ℝ s (fun A => trExp (H + CFC.log A)) :=
    (lieb hH).subset hsub (convex_Ici _)
  have hcont : ContinuousOn (fun A => trExp (H + CFC.log A)) s := by
    have hlog : ContinuousOn (CFC.log : Matrix n n ℂ → Matrix n n ℂ) s :=
      CFC.continuousOn_log.mono fun A hA => ⟨(hsub hA).1, (hsub hA).isUnit⟩
    exact continuous_trExp.comp_continuousOn (continuousOn_const.add hlog)
  have hAint : Integrable (fun ω => NormedSpace.exp (X ω)) P :=
    integrable_comp_bdd (g := NormedSpace.exp) continuous_matExp hX hK
  have hlogexp : ∀ ω, CFC.log (NormedSpace.exp (X ω)) = X ω := fun ω => CFC.log_exp (X ω) (hherm ω)
  have hFint : Integrable ((fun A => trExp (H + CFC.log A)) ∘ fun ω => NormedSpace.exp (X ω)) P := by
    have e : ((fun A => trExp (H + CFC.log A)) ∘ fun ω => NormedSpace.exp (X ω)) =
        fun ω => trExp (H + X ω) := by
      funext ω
      simp [hlogexp]
    rw [e]
    exact integrable_trExp_add hX hK H
  have h := hconc.le_map_integral hcont isClosed_Ici (ae_of_all _ hmem) hAint hFint
  simpa [hlogexp] using h

end OneMatrix

/-! ## Lemma 3.4 -/

/-- Integration over two independent bounded random matrices, one at a time (Fubini's theorem for the
product law). -/
lemma integral_indep {U V : Ω → Matrix n n ℂ} (hU : Measurable U) (hV : Measurable V)
    (hind : IndepFun V U P) {F : Matrix n n ℂ → Matrix n n ℂ → ℝ}
    (hF : Continuous (Function.uncurry F)) {K : ℝ} (hUK : ∀ ω, ‖U ω‖ ≤ K)
    (hVK : ∀ ω, ‖V ω‖ ≤ K) :
    ∫ ω, F (V ω) (U ω) ∂P = ∫ ω, (∫ ω', F (V ω) (U ω') ∂P) ∂P := by
  have hmap : P.map (fun ω => (V ω, U ω)) = (P.map V).prod (P.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hU.aemeasurable).1 hind
  have hVU : Measurable fun ω => (V ω, U ω) := hV.prodMk hU
  have hFm : AEStronglyMeasurable (Function.uncurry F) (P.map fun ω => (V ω, U ω)) :=
    hF.aestronglyMeasurable
  have hint : Integrable (Function.uncurry F) ((P.map V).prod (P.map U)) := by
    rw [← hmap, integrable_map_measure hFm hVU.aemeasurable]
    have hbd : ∀ ω, ‖(V ω, U ω)‖ ≤ K := fun ω => by
      rw [Prod.norm_def]
      exact max_le (hVK ω) (hUK ω)
    exact integrable_comp_bdd hF hVU hbd
  calc ∫ ω, F (V ω) (U ω) ∂P = ∫ z, Function.uncurry F z ∂(P.map fun ω => (V ω, U ω)) :=
        (integral_map hVU.aemeasurable hFm).symm
    _ = ∫ z, Function.uncurry F z ∂((P.map V).prod (P.map U)) := by rw [hmap]
    _ = ∫ x, ∫ y, F x y ∂(P.map U) ∂(P.map V) := integral_prod _ hint
    _ = ∫ ω, (∫ y, F (V ω) y ∂(P.map U)) ∂P :=
        integral_map hV.aemeasurable hint.integral_prod_left.aestronglyMeasurable
    _ = ∫ ω, (∫ ω', F (V ω) (U ω') ∂P) ∂P := by
        congr 1
        funext ω
        exact integral_map hU.aemeasurable
          (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- **`Tro12` Lemma 3.4**: for independent bounded Hermitian `Y_k` and a fixed Hermitian `H`,
`E tr exp(H + ∑_{k∈s} Y_k) ≤ tr exp(H + ∑_{k∈s} log E e^{Y_k})`. -/
theorem integral_trExp_sum_le (Y : ι → Ω → Matrix n n ℂ) (hmeas : ∀ k, Measurable (Y k))
    (hind : iIndepFun Y P) (hherm : ∀ k ω, (Y k ω).IsHermitian) {K : ℝ}
    (hK : ∀ k ω, ‖Y k ω‖ ≤ K) (s : Finset ι) :
    ∀ H : Matrix n n ℂ, H.IsHermitian →
      ∫ ω, trExp (H + ∑ k ∈ s, Y k ω) ∂P ≤
        trExp (H + ∑ k ∈ s, CFC.log (∫ ω, NormedSpace.exp (Y k ω) ∂P)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro H _
    simp
  | insert k s hk ih =>
    intro H hH
    set M : ι → Matrix n n ℂ := fun j => CFC.log (∫ ω, NormedSpace.exp (Y j ω) ∂P) with hM
    have hMh : ∀ j, (M j).IsHermitian := fun j => IsSelfAdjoint.log
    set V : Ω → Matrix n n ℂ := fun ω => ∑ j ∈ s, Y j ω with hVdef
    have hVmeas : Measurable V := Finset.measurable_sum s fun j _ => hmeas j
    have hVh : ∀ ω, (V ω).IsHermitian := fun ω => isSelfAdjoint_sum _ fun j _ => hherm j ω
    have hK0 : 0 ≤ |K| := abs_nonneg K
    set K' : ℝ := s.card * |K| + |K| with hK'
    have hVK : ∀ ω, ‖V ω‖ ≤ K' := fun ω => by
      have h1 : ‖V ω‖ ≤ ∑ j ∈ s, ‖Y j ω‖ := norm_sum_le _ _
      have h2 : ∑ j ∈ s, ‖Y j ω‖ ≤ ∑ _j ∈ s, |K| :=
        Finset.sum_le_sum fun j _ => (hK j ω).trans (le_abs_self K)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      linarith
    have hYK : ∀ ω, ‖Y k ω‖ ≤ K' := fun ω => by
      have := (hK k ω).trans (le_abs_self K)
      have : 0 ≤ (s.card : ℝ) * |K| := by positivity
      linarith
    have hindV : IndepFun V (Y k) P := by
      have h := hind.indepFun_finsetSum_of_notMem hmeas hk
      convert h using 1
      funext ω
      simp [hVdef, Finset.sum_apply]
    have e1 : ∀ ω, H + ∑ j ∈ insert k s, Y j ω = (H + V ω) + Y k ω := fun ω => by
      rw [Finset.sum_insert hk]
      abel
    simp_rw [e1]
    rw [Finset.sum_insert hk]
    have hF : Continuous (Function.uncurry fun v u : Matrix n n ℂ => trExp ((H + v) + u)) :=
      continuous_trExp.comp ((continuous_const.add continuous_fst).add continuous_snd)
    rw [integral_indep (hmeas k) hVmeas hindV hF hYK hVK]
    have hgint : Integrable (fun ω => trExp ((H + M k) + V ω)) P :=
      integrable_trExp_add hVmeas hVK (H + M k)
    calc ∫ ω, (∫ ω', trExp ((H + V ω) + Y k ω') ∂P) ∂P
        ≤ ∫ ω, trExp ((H + M k) + V ω) ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => integral_nonneg fun ω' =>
            trExp_nonneg ((hH.add (hVh ω)).add (hherm k ω'))) hgint (ae_of_all _ fun ω => ?_)
          have h := integral_trExp_le (P := P) (hmeas k) (hherm k) (hK k) (hH.add (hVh ω))
          calc ∫ ω', trExp ((H + V ω) + Y k ω') ∂P ≤ trExp ((H + V ω) + M k) := h
            _ = trExp ((H + M k) + V ω) := by congr 1; abel
      _ ≤ trExp ((H + M k) + ∑ j ∈ s, M j) := ih (H + M k) (hH.add (hMh k))
      _ = trExp (H + (M k + ∑ j ∈ s, M j)) := by rw [add_assoc]

/-- **`Tro12` Corollary 3.7 with Lemma 6.7** (proof of Theorem 6.1): for independent mean-zero bounded
Hermitian `X_k` with `λ_max(X_k) ≤ R` and `∑_k E X_k² ≼ vI`, `E tr e^{θ∑_k X_k} ≤ d·e^{g v}`. -/
theorem integral_trExp_sum_le_exp (X : ι → Ω → Matrix n n ℂ) (hmeas : ∀ k, Measurable (X k))
    (hind : iIndepFun X P) (hherm : ∀ k ω, (X k ω).IsHermitian) {K : ℝ}
    (hK : ∀ k ω, ‖X k ω‖ ≤ K) {R θ v : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ)
    (hle : ∀ k ω, ((R : ℂ) • 1 - X k ω).PosSemidef) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hv : ((v : ℂ) • (1 : Matrix n n ℂ) - ∑ k, ∫ ω, X k ω ^ 2 ∂P).PosSemidef) :
    ∫ ω, trExp ((θ : ℂ) • ∑ k, X k ω) ∂P ≤ Fintype.card n * Real.exp (bernG θ R * v) := by
  set Y : ι → Ω → Matrix n n ℂ := fun k ω => (θ : ℂ) • X k ω with hY
  have hYmeas : ∀ k, Measurable (Y k) := fun k => (measurable_const_smul (θ : ℂ)).comp (hmeas k)
  have hYind : iIndepFun Y P := hind.comp (fun _ A => (θ : ℂ) • A) fun _ => measurable_const_smul _
  have hYh : ∀ k ω, (Y k ω).IsHermitian := fun k ω =>
    IsSelfAdjoint.smul (Complex.conj_ofReal _) (hherm k ω)
  have hYK : ∀ k ω, ‖Y k ω‖ ≤ ‖(θ : ℂ)‖ * K := fun k ω => by
    rw [hY, norm_smul]
    exact mul_le_mul_of_nonneg_left (hK k ω) (norm_nonneg _)
  have h1 := integral_trExp_sum_le Y hYmeas hYind hYh hYK Finset.univ 0 isHermitian_zero
  simp only [zero_add] at h1
  have e : ∀ ω, (θ : ℂ) • ∑ k, X k ω = ∑ k, Y k ω := fun ω => by rw [Finset.smul_sum]
  simp_rw [e]
  refine h1.trans ?_
  -- `∑_k log E e^{θX_k} ≼ g ∑_k E X_k² ≼ g v I`
  set g := bernG θ R with hg
  have hlog : ∀ k, CFC.log (∫ ω, NormedSpace.exp (Y k ω) ∂P) ≤
      ((g : ℝ) : ℂ) • ∫ ω, X k ω ^ 2 ∂P := fun k =>
    log_integral_exp_le (hmeas k) (hherm k) (hK k) hR hθ (hle k) (hmean k)
  have hsum : ∑ k, CFC.log (∫ ω, NormedSpace.exp (Y k ω) ∂P) ≤
      ((g : ℝ) : ℂ) • ∑ k, ∫ ω, X k ω ^ 2 ∂P := by
    rw [Finset.smul_sum]
    exact Finset.sum_le_sum fun k _ => hlog k
  have hgv : ((g : ℝ) : ℂ) • ∑ k, ∫ ω, X k ω ^ 2 ∂P ≤ ((g * v : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [Matrix.le_iff]
    have e2 : ((g * v : ℝ) : ℂ) • (1 : Matrix n n ℂ) - ((g : ℝ) : ℂ) • ∑ k, ∫ ω, X k ω ^ 2 ∂P =
        ((g : ℝ) : ℂ) • ((v : ℂ) • (1 : Matrix n n ℂ) - ∑ k, ∫ ω, X k ω ^ 2 ∂P) := by
      rw [smul_sub, smul_smul, Complex.ofReal_mul]
    rw [e2]
    exact hv.smul (Complex.zero_le_real.2 (bernG_nonneg θ R))
  have hM : (∑ k, CFC.log (∫ ω, NormedSpace.exp (Y k ω) ∂P)).IsHermitian :=
    isSelfAdjoint_sum _ fun k _ => IsSelfAdjoint.log
  exact trExp_le hM (Matrix.le_iff.1 (hsum.trans hgv))

/-! ## The dilation -/

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `‖𝒮(B)‖ ≤ ‖B‖` for the self-adjoint dilation (`Tro12` (2.10)–(2.11)). -/
lemma norm_dil_le (B : Matrix m n ℂ) : ‖dil B‖ ≤ ‖B‖ := by
  rcases isEmpty_or_nonempty (m ⊕ n) with h | h
  · have : dil B = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]
    exact norm_nonneg _
  · have hsq : dil B ^ 2 ≤ ((‖B‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
      rw [Matrix.le_iff, dil_sq]
      have e : ((‖B‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (m ⊕ n) (m ⊕ n) ℂ) - fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) =
          fromBlocks (((‖B‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) - B * Bᴴ) 0 0
            (((‖B‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Bᴴ * B) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
      rw [e]
      have h1 : ‖B * Bᴴ‖ ≤ ‖B‖ ^ 2 := by
        have := l2_opNorm_conjTranspose_mul_self Bᴴ
        rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at this
        rw [this, sq]
      have h2 : ‖Bᴴ * B‖ ≤ ‖B‖ ^ 2 := by rw [l2_opNorm_conjTranspose_mul_self, sq]
      exact psd_fromBlocks_diag (psd_smul_one_sub (isHermitian_mul_conjTranspose_self B) h1)
        (psd_smul_one_sub (isHermitian_conjTranspose_mul_self B) h2)
    have hnn : 0 ≤ dil B ^ 2 := by
      rw [Matrix.nonneg_iff_posSemidef, sq]
      have h := posSemidef_conjTranspose_mul_self (dil B)
      rwa [(isHermitian_dil B).eq] at h
    have h3 : ‖dil B ^ 2‖ ≤ ‖B‖ ^ 2 := by
      have := CStarAlgebra.norm_le_norm_of_le_of_nonneg hsq hnn
      rwa [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)] at this
    have h4 : ‖dil B‖ * ‖dil B‖ = ‖dil B ^ 2‖ := by
      rw [← CStarRing.norm_star_mul_self, sq]
      congr 2
      exact isHermitian_dil B
    have h5 : ‖dil B‖ ^ 2 ≤ ‖B‖ ^ 2 := by rw [sq, h4]; exact h3
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h5

/-- The dilation as a continuous real-linear map. -/
def dilCLM : Matrix m n ℂ →L[ℝ] Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := dil
      map_add' := dil_add
      map_smul' := fun c B => by
        rw [RingHom.id_apply, dil_real_smul]
        ext i j
        simp }

omit [DecidableEq m] [DecidableEq n] in
lemma measurable_dil : Measurable (dil : Matrix m n ℂ → Matrix (m ⊕ n) (m ⊕ n) ℂ) := by
  classical
  exact (dilCLM (m := m) (n := n)).continuous.measurable

/-- The block-diagonal map `A ↦ diag(A, A)` as a continuous linear map. -/
def diagCLM : Matrix n n ℂ →L[ℂ] Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => fromBlocks A 0 0 A
      map_add' := fun A B => by simp [fromBlocks_add]
      map_smul' := fun c A => by simp [fromBlocks_smul] }

/-! ## The tail bound -/

/-- **`Tro12` Proposition 3.1 and Theorem 1.6 (Remark 6.3)** for Hermitian `Z_p` bounded by `R` at
every point: for every `θ ≥ 0`, `Pr(‖∑_p Z_p‖ > t) ≤ 2N exp(−θt + g v)`. -/
theorem prob_lt_norm_le_exp [Nonempty n] (Z : ι → Ω → Matrix n n ℂ) (hmeas : ∀ p, Measurable (Z p))
    (hind : iIndepFun Z P) (hherm : ∀ p ω, (Z p ω).IsHermitian) (hmean : ∀ p, ∫ ω, Z p ω ∂P = 0)
    {R : ℝ} (hR : 0 < R) (hb : ∀ p ω, ‖Z p ω‖ ≤ R) {v : ℝ}
    (hv : ‖∑ p, ∫ ω, Z p ω ^ 2 ∂P‖ ≤ v) (t : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    P.real {ω | t < ‖∑ p, Z p ω‖} ≤
      2 * Fintype.card n * Real.exp (-(θ * t) + bernG θ R * v) := by
  set X : ι → Ω → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun p ω => dil (Z p ω) with hXdef
  have hXmeas : ∀ p, Measurable (X p) := fun p => measurable_dil.comp (hmeas p)
  have hXind : iIndepFun X P := hind.comp (fun _ => dil) fun _ => measurable_dil
  have hXh : ∀ p ω, (X p ω).IsHermitian := fun p ω => isHermitian_dil _
  have hXK : ∀ p ω, ‖X p ω‖ ≤ R := fun p ω => (norm_dil_le _).trans (hb p ω)
  have hXle : ∀ p ω, ((R : ℂ) • 1 - X p ω).PosSemidef := fun p ω =>
    psd_smul_one_sub (hXh p ω) (hXK p ω)
  have hZint : ∀ p, Integrable (Z p) P := fun p =>
    integrable_comp_bdd (g := id) (X := Z p) continuous_id (hmeas p) (hb p)
  have hXmean : ∀ p, ∫ ω, X p ω ∂P = 0 := fun p => by
    have h := (dilCLM (m := n) (n := n)).integral_comp_comm (hZint p)
    simp only [dilCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [hXdef]
    simp only
    rw [h, hmean p, dil_zero]
  have hZ2int : ∀ p, Integrable (fun ω => Z p ω ^ 2) P := fun p =>
    integrable_comp_bdd (g := fun A => A ^ 2) (X := Z p) (continuous_pow 2) (hmeas p) (hb p)
  have hXsq : ∀ p, ∫ ω, X p ω ^ 2 ∂P = fromBlocks (∫ ω, Z p ω ^ 2 ∂P) 0 0 (∫ ω, Z p ω ^ 2 ∂P) :=
    fun p => by
      have h := (diagCLM (n := n)).integral_comp_comm (hZ2int p)
      simp only [diagCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk] at h
      rw [← h]
      congr 1
      funext ω
      rw [hXdef]
      simp only
      rw [dil_sq, (hherm p ω).eq, sq]
  set V := ∑ p, ∫ ω, Z p ω ^ 2 ∂P with hVdef
  have hVh : V.IsHermitian := by
    have : 0 ≤ V := Finset.sum_nonneg fun p _ =>
      integral_sq_nonneg (hherm p)
    exact (Matrix.nonneg_iff_posSemidef.1 this).1
  have hXv : ((v : ℂ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - ∑ p, ∫ ω, X p ω ^ 2 ∂P).PosSemidef := by
    simp_rw [hXsq]
    have e : (v : ℂ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) -
        ∑ p, fromBlocks (∫ ω, Z p ω ^ 2 ∂P) 0 0 (∫ ω, Z p ω ^ 2 ∂P) =
        fromBlocks ((v : ℂ) • (1 : Matrix n n ℂ) - V) 0 0 ((v : ℂ) • (1 : Matrix n n ℂ) - V) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [hVdef, Matrix.sum_apply, Matrix.one_apply]
    rw [e]
    exact psd_fromBlocks_diag (psd_smul_one_sub hVh hv) (psd_smul_one_sub hVh hv)
  have hcore := integral_trExp_sum_le_exp X hXmeas hXind hXh hXK hR hθ hXle hXmean hXv
  rw [Fintype.card_sum] at hcore
  -- Markov's inequality for `tr e^{θ𝒮(∑Z)}` (`Tro12` Proposition 3.1)
  set f : Ω → ℝ := fun ω => trExp ((θ : ℂ) • ∑ p, X p ω) with hf
  have hfX : ∀ ω, Real.exp (θ * ‖∑ p, Z p ω‖) ≤ f ω := fun ω => by
    have h := exp_norm_le_trExp (∑ p, Z p ω) hθ
    rwa [dil_sum] at h
  have hfint : Integrable f P := by
    have hsm : Measurable fun ω => ∑ p, X p ω := Finset.measurable_sum _ fun p _ => hXmeas p
    have hsK : ∀ ω, ‖∑ p, X p ω‖ ≤ Fintype.card ι * R := fun ω => by
      calc ‖∑ p, X p ω‖ ≤ ∑ p, ‖X p ω‖ := norm_sum_le _ _
        _ ≤ ∑ _p : ι, R := Finset.sum_le_sum fun p _ => hXK p ω
        _ = Fintype.card ι * R := by simp
    exact integrable_comp_bdd (g := fun A => trExp ((θ : ℂ) • A))
      (continuous_trExp.comp (continuous_const_smul _)) hsm hsK
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => (Real.exp_pos _).le.trans (hfX ω)) hfint (Real.exp (θ * t))
  have hsub : {ω | t < ‖∑ p, Z p ω‖} ⊆ {ω | Real.exp (θ * t) ≤ f ω} := fun ω hω =>
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hω) hθ)).trans (hfX ω)
  have hle := measureReal_mono (μ := P) hsub (measure_ne_top _ _)
  have hpos := Real.exp_pos (θ * t)
  have h2 : P.real {ω | t < ‖∑ p, Z p ω‖} ≤
      ((Fintype.card n : ℝ) + Fintype.card n) * Real.exp (bernG θ R * v) / Real.exp (θ * t) := by
    rw [le_div_iff₀ hpos, mul_comm]
    have hcore' : ∫ ω, f ω ∂P ≤ ((Fintype.card n : ℝ) + Fintype.card n) * Real.exp (bernG θ R * v) := by
      simpa [hf] using hcore
    exact (mul_le_mul_of_nonneg_left hle hpos.le).trans (hmk.trans hcore')
  calc P.real {ω | t < ‖∑ p, Z p ω‖}
      ≤ ((Fintype.card n : ℝ) + Fintype.card n) * Real.exp (bernG θ R * v) / Real.exp (θ * t) := h2
    _ = 2 * Fintype.card n * Real.exp (-(θ * t) + bernG θ R * v) := by
        rw [Real.exp_add, Real.exp_neg]
        field_simp
        ring

/-- **Matrix Bernstein for bounded Hermitian `Z_p`** (`Tro12` Theorem 1.6 with `d₁ = d₂ = N`, as
`Liu26` p. 15 uses it), for every `v > 0` with `‖∑_p E Z_p²‖ ≤ v` and every `t ≥ 0`:
`Pr(‖∑_p Z_p‖ > t) ≤ 2N exp(−t²/(2(v + Rt/3)))`. The choice is `θ = log(1 + Rt/v)/R`. -/
theorem prob_lt_norm_le [Nonempty n] (Z : ι → Ω → Matrix n n ℂ) (hmeas : ∀ p, Measurable (Z p))
    (hind : iIndepFun Z P) (hherm : ∀ p ω, (Z p ω).IsHermitian) (hmean : ∀ p, ∫ ω, Z p ω ∂P = 0)
    {R : ℝ} (hR : 0 < R) (hb : ∀ p ω, ‖Z p ω‖ ≤ R) {v : ℝ} (hv0 : 0 < v)
    (hv : ‖∑ p, ∫ ω, Z p ω ^ 2 ∂P‖ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < ‖∑ p, Z p ω‖} ≤
      2 * Fintype.card n * Real.exp (-(t ^ 2 / (2 * (v + R * t / 3)))) := by
  have hθ : 0 ≤ Real.log (1 + R * t / v) / R :=
    div_nonneg (Real.log_nonneg (by have : 0 ≤ R * t / v := by positivity
                                    linarith)) hR.le
  refine (prob_lt_norm_le_exp Z hmeas hind hherm hmean hR hb hv t hθ).trans ?_
  have h := bennett_exponent_le hR hv0 ht
  gcongr

end

end QAlgLib.MATCONC2
