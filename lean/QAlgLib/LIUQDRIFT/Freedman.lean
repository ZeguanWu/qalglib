import QAlgLib.MATCONC2.Bernstein
import QAlgLib.KPTOMO.Chernoff
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# LIUQDRIFT: a matrix martingale tail bound (Tropp's matrix Freedman inequality, at a fixed time)

`Tro11`: J. A. Tropp, "Freedman's inequality for matrix martingales", arXiv:1101.3039.
`CHKT20`: Chen, Huang, Kueng and Tropp, arXiv:2008.11751, App. B.1.c (Proposition 3.3), which
`Liu26` (arXiv:2610.18589v1, App. A1, p. 13) cites for the second half of the proof of Lemma 4.
`CHKT20` apply `Tro11` Corollary 1.3 (the rectangular form, by the Hermitian dilation) to the
martingale `B_k = E^{N−k}(V_k ⋯ V_1 − E^k)` with differences bounded by `R` and both predictable
quadratic variations at most `N R²` at every time.

Here the martingale lives on finite samples `ω : Fin k → ι` with independent draws of law `q`;
`Y k ω` is its value after `k` draws and the increment of draw `k + 1` has conditional mean zero
and norm at most `R`. The proof is `Tro11`'s:

* **Lemma 2.1 of `Tro11`**, one step: for a fixed Hermitian `H` and a mean-zero increment `C` with
  `‖C‖ ≤ R`, `E tr exp(H + θ𝒮(C)) ≤ tr exp(H + log E e^{θ𝒮(C)}) ≤ tr exp(H + g(θ)R² I)`, by Lieb's
  theorem with Jensen's inequality (item MATCONC2's `integral_trExp_le`), the mgf bound
  `log E e^{θX} ≼ g(θ) E X²` (`log_integral_exp_le`, `Tro12` Lemma 6.7), `E 𝒮(C)² ≼ R² I`, and the
  monotonicity of the trace exponential (`trExp_mono`, from Klein's inequality, item MATCONC's
  `relEnt_nonneg`). The finite average over the next draw is an integral against a finite measure.
  `Tro11` uses the predictable quadratic variation `W_k`; with the deterministic bound
  `W_k ≼ kR² I` the supermartingale of `Tro11` Lemma 2.1 is replaced by the bound
  `E tr exp(θ𝒮(Y_k)) ≤ 2d e^{k g(θ) R²}` (`sum_weight_trExp_le`), which is all that is used at the
  fixed time `N`. Recorded as a routine local step in `ITEM.md`.
* **The tail** (`Tro11` Section 3, with `Tro12`'s choice of `θ`): Markov's inequality with
  `e^{θ‖Y‖} ≤ tr exp(θ𝒮(Y))` (item MATCONC's `exp_norm_le_trExp`) and `θ = log(1 + Rt/v)/R`
  (item MATCONC2's `bennett_exponent_le`) give `Pr(‖Y_N‖ ≥ t) ≤ 2d exp(−t²/(2(v + Rt/3)))` with
  `v = N R²` (`sampleProb_le_norm_le`).
-/

namespace QAlgLib.LIUQDRIFT

open MeasureTheory Matrix Finset QAlgLib.MMW QAlgLib.MATCONC QAlgLib.MATCONC2
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

/-! ## The trace exponential -/

section TraceExp

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Monotonicity of the trace exponential** (`Tro12` (2.5)): `A ≼ B` gives `tr e^A ≤ tr e^B`, from
Klein's inequality `tr e^B ≥ tr e^A + tr e^A(B − A)` (item MATCONC's `relEnt_nonneg`). -/
lemma trExp_mono {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A ≤ B) :
    trExp A ≤ trExp B := by
  have h1 := relEnt_nonneg hA hB
  have h2 : 0 ≤ ip (NormedSpace.exp A) (B - A) :=
    ip_nonneg (posDef_exp hA).posSemidef (Matrix.le_iff.1 h)
  have e : ip (NormedSpace.exp A) (A - B) = -ip (NormedSpace.exp A) (B - A) := by
    unfold ip
    rw [← neg_sub B A, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  unfold relEnt at h1
  linarith

/-- `e^{cI} = e^c I`. -/
lemma exp_real_smul_one (c : ℝ) :
    NormedSpace.exp ((c : ℂ) • (1 : Matrix m m ℂ)) = ((Real.exp c : ℝ) : ℂ) • (1 : Matrix m m ℂ) := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- `tr e^{H + cI} = e^c tr e^H`. -/
lemma trExp_add_smul_one (H : Matrix m m ℂ) (c : ℝ) :
    trExp (H + (c : ℂ) • (1 : Matrix m m ℂ)) = Real.exp c * trExp H := by
  unfold trExp
  have hc : Commute H ((c : ℂ) • (1 : Matrix m m ℂ)) := (Commute.one_right H).smul_right _
  rw [Matrix.exp_add_of_commute _ _ hc, exp_real_smul_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- `tr e^0 = |m|`. -/
lemma trExp_zero : trExp (0 : Matrix m m ℂ) = Fintype.card m := by
  simp [trExp]

end TraceExp

/-! ## One step (`Tro11` Lemma 2.1, at a fixed time) -/

section OneStep

variable {ι : Type*} [Fintype ι] {q : ι → ℝ}
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **One step**: for a fixed Hermitian `H` and increments `C_i` (`i` drawn with law `q`) of mean
zero and norm at most `R`, `∑_i q_i tr exp(H + θ𝒮(C_i)) ≤ e^{g(θ)R²} tr e^H`. -/
theorem sum_trExp_dil_le (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    {H : Matrix (d ⊕ d) (d ⊕ d) ℂ} (hH : H.IsHermitian) (C : ι → Matrix d d ℂ)
    (hmean : ∑ i, q i • C i = 0) {R θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ) (hC : ∀ i, ‖C i‖ ≤ R) :
    ∑ i, q i * trExp (H + (θ : ℂ) • dil (C i)) ≤ Real.exp (bernG θ R * R ^ 2) * trExp H := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hsum' : ∑ i, ENNReal.ofReal (q i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hq i), hsum, ENNReal.ofReal_one]
  set P : Measure ι := (PMF.ofFintype (fun i => ENNReal.ofReal (q i)) hsum').toMeasure with hPdef
  have hintR : ∀ f : ι → ℝ, ∫ i, f i ∂P = ∑ i, q i * f i := by
    intro f
    rw [hPdef, PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i), smul_eq_mul]
  have hintM : ∀ f : ι → Matrix (d ⊕ d) (d ⊕ d) ℂ, ∫ i, f i ∂P = ∑ i, q i • f i := by
    intro f
    rw [hPdef, PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i)]
  set X : ι → Matrix (d ⊕ d) (d ⊕ d) ℂ := fun i => dil (C i) with hXdef
  have hherm : ∀ i, (X i).IsHermitian := fun i => isHermitian_dil _
  have hK : ∀ i, ‖X i‖ ≤ R := fun i => (norm_dil_le _).trans (hC i)
  have hle : ∀ i, ((R : ℂ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℂ) - X i).PosSemidef :=
    fun i => psd_smul_one_sub (hherm i) (hK i)
  have hmean' : ∫ i, X i ∂P = 0 := by
    rw [hintM]
    have e : ∀ i, q i • X i = dil (q i • C i) := fun i => by
      rw [hXdef, dil_real_smul, Complex.coe_smul]
    rw [Finset.sum_congr rfl fun i _ => e i, ← dil_sum, hmean]
    simp [dil]
  set Xθ : ι → Matrix (d ⊕ d) (d ⊕ d) ℂ := fun i => (θ : ℂ) • X i with hXθdef
  have hhermθ : ∀ i, (Xθ i).IsHermitian := fun i => IsSelfAdjoint.smul (Complex.conj_ofReal θ) (hherm i)
  have hKθ : ∀ i, ‖Xθ i‖ ≤ θ * R := fun i => by
    rw [hXθdef]
    simp only
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left (hK i) hθ
  have h1 := integral_trExp_le (P := P) (X := Xθ) measurable_from_top hhermθ hKθ hH
  have h2 := log_integral_exp_le (P := P) (X := X) measurable_from_top hherm hK hR hθ hle hmean'
  have h3 : ∫ i, X i ^ 2 ∂P ≤ ((R ^ 2 : ℝ) : ℂ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℂ) := by
    rw [hintM, Matrix.le_iff]
    have e : ((R ^ 2 : ℝ) : ℂ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℂ) - ∑ i, q i • X i ^ 2 =
        ∑ i, (q i : ℂ) • (((R ^ 2 : ℝ) : ℂ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℂ) - X i ^ 2) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Complex.coe_smul]
      rw [hsum, one_smul]
    rw [e]
    refine posSemidef_sum _ fun i _ => PosSemidef.smul ?_ (Complex.zero_le_real.2 (hq i))
    refine psd_smul_one_sub ((hherm i).pow 2) ?_
    calc ‖X i ^ 2‖ ≤ ‖X i‖ * ‖X i‖ := by rw [sq]; exact norm_mul_le _ _
      _ ≤ R * R := mul_le_mul (hK i) (hK i) (norm_nonneg _) hR.le
      _ = R ^ 2 := by ring
  have hg := bernG_nonneg θ R
  have h4 : CFC.log (∫ i, NormedSpace.exp (Xθ i) ∂P) ≤
      ((bernG θ R * R ^ 2 : ℝ) : ℂ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℂ) := by
    refine h2.trans ?_
    rw [Matrix.le_iff] at h3 ⊢
    have e : ((bernG θ R * R ^ 2 : ℝ) : ℂ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℂ) -
        ((bernG θ R : ℝ) : ℂ) • ∫ i, X i ^ 2 ∂P =
        ((bernG θ R : ℝ) : ℂ) • (((R ^ 2 : ℝ) : ℂ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℂ) -
          ∫ i, X i ^ 2 ∂P) := by
      rw [smul_sub, smul_smul, Complex.ofReal_mul]
    rw [e]
    exact h3.smul (Complex.zero_le_real.2 hg)
  have hlogH : (CFC.log (∫ i, NormedSpace.exp (Xθ i) ∂P)).IsHermitian := IsSelfAdjoint.log
  have hcH : (((bernG θ R * R ^ 2 : ℝ) : ℂ) • (1 : Matrix (d ⊕ d) (d ⊕ d) ℂ)).IsHermitian :=
    IsSelfAdjoint.smul (Complex.conj_ofReal _) (isHermitian_one)
  have h5 := trExp_mono (hH.add hlogH) (hH.add hcH) (add_le_add le_rfl h4)
  rw [trExp_add_smul_one] at h5
  rw [hintR] at h1
  exact h1.trans h5

end OneStep

/-! ## The iteration over draws -/

section Iterate

variable {ι : Type*} [Fintype ι] {q : ι → ℝ}
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **`E tr exp(θ𝒮(Y_k)) ≤ 2d e^{k g(θ) R²}`** for a matrix martingale `Y` on finite samples with
`Y_0 = 0`, increments of conditional mean zero and norm at most `R`. -/
theorem sum_weight_trExp_le (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    (Y : (k : ℕ) → (Fin k → ι) → Matrix d d ℂ) (N : ℕ) (hY0 : ∀ ω, Y 0 ω = 0)
    (hmean : ∀ k < N, ∀ ω : Fin k → ι, ∑ i, q i • (Y (k + 1) (Fin.snoc ω i) - Y k ω) = 0)
    {R θ : ℝ} (hR : 0 < R) (hθ : 0 ≤ θ)
    (hbd : ∀ k < N, ∀ (ω : Fin k → ι) (i : ι), ‖Y (k + 1) (Fin.snoc ω i) - Y k ω‖ ≤ R) :
    ∀ k ≤ N, ∑ ω : Fin k → ι, (∏ j, q (ω j)) * trExp ((θ : ℂ) • dil (Y k ω)) ≤
      2 * Fintype.card d * Real.exp (k * (bernG θ R * R ^ 2)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hdil : dil (0 : Matrix d d ℂ) = 0 := by simp [dil]
    have e : ∀ ω : Fin 0 → ι, (∏ j, q (ω j)) * trExp ((θ : ℂ) • dil (Y 0 ω)) =
        2 * Fintype.card d := by
      intro ω
      rw [hY0, Fin.prod_univ_zero, one_mul, hdil, smul_zero, trExp_zero, Fintype.card_sum]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun ω _ => e ω]
    simp
  | succ k ih =>
    intro hk
    have hkN : k < N := hk
    have hw : ∀ ω : Fin k → ι, 0 ≤ ∏ j, q (ω j) := fun ω => KPTOMO.weight_nonneg hq ω
    have step : ∀ ω : Fin k → ι, ∑ i, q i * trExp ((θ : ℂ) • dil (Y (k + 1) (Fin.snoc ω i))) ≤
        Real.exp (bernG θ R * R ^ 2) * trExp ((θ : ℂ) • dil (Y k ω)) := by
      intro ω
      have e : ∀ i, (θ : ℂ) • dil (Y (k + 1) (Fin.snoc ω i)) =
          (θ : ℂ) • dil (Y k ω) + (θ : ℂ) • dil (Y (k + 1) (Fin.snoc ω i) - Y k ω) := by
        intro i
        rw [← smul_add, ← dil_add, add_sub_cancel]
      simp_rw [e]
      exact sum_trExp_dil_le hq hsum (IsSelfAdjoint.smul (Complex.conj_ofReal θ) (isHermitian_dil _))
        (fun i => Y (k + 1) (Fin.snoc ω i) - Y k ω) (hmean k hkN ω) hR hθ (hbd k hkN ω)
    calc ∑ ω : Fin (k + 1) → ι, (∏ j, q (ω j)) * trExp ((θ : ℂ) • dil (Y (k + 1) ω))
        = ∑ ω : Fin k → ι, (∏ j, q (ω j)) *
            ∑ i, q i * trExp ((θ : ℂ) • dil (Y (k + 1) (Fin.snoc ω i))) := by
          rw [← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsn : (Fin.snocEquiv fun _ => ι) (i, ω) = Fin.snoc ω i := rfl
          rw [hsn]
          simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          ring
      _ ≤ ∑ ω : Fin k → ι, (∏ j, q (ω j)) *
            (Real.exp (bernG θ R * R ^ 2) * trExp ((θ : ℂ) • dil (Y k ω))) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (step ω) (hw ω)
      _ = Real.exp (bernG θ R * R ^ 2) *
            ∑ ω : Fin k → ι, (∏ j, q (ω j)) * trExp ((θ : ℂ) • dil (Y k ω)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          ring
      _ ≤ Real.exp (bernG θ R * R ^ 2) *
            (2 * Fintype.card d * Real.exp (k * (bernG θ R * R ^ 2))) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (Real.exp_pos _).le
      _ = 2 * Fintype.card d * Real.exp ((k + 1 : ℕ) * (bernG θ R * R ^ 2)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          push_cast
          ring

end Iterate

/-! ## The tail bound -/

section Tail

variable {ι : Type*} [Fintype ι] {q : ι → ℝ}
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Matrix Freedman at a fixed time, with a deterministic variance bound**: for a matrix martingale
`Y` on samples of `N ≥ 1` independent draws, with `Y_0 = 0`, increments of conditional mean zero and
norm at most `R`, and `t ≥ 0`: `Pr(‖Y_N‖ ≥ t) ≤ 2d exp(−t²/(2(N R² + Rt/3)))`. -/
theorem sampleProb_le_norm_le [Nonempty d] (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    (Y : (k : ℕ) → (Fin k → ι) → Matrix d d ℂ) {N : ℕ} (hN : 0 < N) (hY0 : ∀ ω, Y 0 ω = 0)
    (hmean : ∀ k < N, ∀ ω : Fin k → ι, ∑ i, q i • (Y (k + 1) (Fin.snoc ω i) - Y k ω) = 0)
    {R : ℝ} (hR : 0 < R)
    (hbd : ∀ k < N, ∀ (ω : Fin k → ι) (i : ι), ‖Y (k + 1) (Fin.snoc ω i) - Y k ω‖ ≤ R)
    {t : ℝ} (ht : 0 ≤ t) :
    KPTOMO.sampleProb q N {ω | t ≤ ‖Y N ω‖} ≤
      2 * Fintype.card d * Real.exp (-(t ^ 2 / (2 * (N * R ^ 2 + R * t / 3)))) := by
  set v : ℝ := N * R ^ 2 with hv
  have hv0 : 0 < v := by positivity
  set θ : ℝ := Real.log (1 + R * t / v) / R with hθdef
  have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg (by
    have : 0 ≤ R * t / v := by positivity
    linarith)) hR.le
  have hw : ∀ ω : Fin N → ι, 0 ≤ ∏ j, q (ω j) := fun ω => KPTOMO.weight_nonneg hq ω
  have hpt : ∀ ω : Fin N → ι, {ω | t ≤ ‖Y N ω‖}.indicator (fun ω => ∏ j, q (ω j)) ω ≤
      (∏ j, q (ω j)) * trExp ((θ : ℂ) • dil (Y N ω)) * Real.exp (-(θ * t)) := by
    intro ω
    have htr : 0 ≤ trExp ((θ : ℂ) • dil (Y N ω)) :=
      trExp_nonneg (IsSelfAdjoint.smul (Complex.conj_ofReal θ) (isHermitian_dil _))
    by_cases hmem : ω ∈ {ω | t ≤ ‖Y N ω‖}
    · rw [Set.indicator_of_mem hmem]
      have h1 := exp_norm_le_trExp (Y N ω) hθ
      have h2 : 1 ≤ Real.exp (θ * ‖Y N ω‖) * Real.exp (-(θ * t)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [show t ≤ ‖Y N ω‖ from hmem])
      have h3 : 1 ≤ trExp ((θ : ℂ) • dil (Y N ω)) * Real.exp (-(θ * t)) :=
        h2.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
      calc ∏ j, q (ω j) = (∏ j, q (ω j)) * 1 := (mul_one _).symm
        _ ≤ (∏ j, q (ω j)) * (trExp ((θ : ℂ) • dil (Y N ω)) * Real.exp (-(θ * t))) :=
            mul_le_mul_of_nonneg_left h3 (hw ω)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hmem]
      exact mul_nonneg (mul_nonneg (hw ω) htr) (Real.exp_pos _).le
  have hsumle := sum_weight_trExp_le hq hsum Y N hY0 hmean hR hθ hbd N le_rfl
  calc KPTOMO.sampleProb q N {ω | t ≤ ‖Y N ω‖}
      ≤ ∑ ω : Fin N → ι, (∏ j, q (ω j)) * trExp ((θ : ℂ) • dil (Y N ω)) * Real.exp (-(θ * t)) :=
        Finset.sum_le_sum fun ω _ => hpt ω
    _ = Real.exp (-(θ * t)) *
          ∑ ω : Fin N → ι, (∏ j, q (ω j)) * trExp ((θ : ℂ) • dil (Y N ω)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        ring
    _ ≤ Real.exp (-(θ * t)) * (2 * Fintype.card d * Real.exp (N * (bernG θ R * R ^ 2))) :=
        mul_le_mul_of_nonneg_left hsumle (Real.exp_pos _).le
    _ = 2 * Fintype.card d * Real.exp (-(θ * t) + bernG θ R * v) := by
        rw [hv, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ 2 * Fintype.card d * Real.exp (-(t ^ 2 / (2 * (v + R * t / 3)))) := by
        gcongr
        exact bennett_exponent_le hR hv0 ht

end Tail

end

end QAlgLib.LIUQDRIFT
