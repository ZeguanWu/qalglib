import QAlgLib.MATCONC2.Bernstein
import QAlgLib.MATCONC2.Chernoff

/-!
# MATCONC2: the target of Appendix B2

`statementB2 : StatementB2` proves the frozen statement `StatementB2.lean`: the matrix Bernstein
inequality in both forms that `Liu26` (arXiv:2610.18589v1) prints on p. 15, and the scalar Chernoff
bound of p. 16.

* **From almost sure to everywhere.** `Bernstein.lean` proves `Tro12` Theorem 1.6 for summands bounded
  at every point. The frozen hypothesis is `‖Z_p‖ ≤ R` almost surely, so the summands are truncated,
  `Z̃_p = Z_p` where `‖Z_p‖ ≤ R` and `0` elsewhere. Then `Z̃_p = Z_p` almost surely, so the `Z̃_p` are
  independent, mean-zero and Hermitian, have the same `E Z̃_p²`, and `‖∑_p Z̃_p‖ = ‖∑_p Z_p‖` almost
  surely (`prob_lt_norm_le_of_family`).
* **The variance.** `Bernstein.lean` needs `v > 0`; for `v = ‖∑_p E Z_p²‖` itself the bound is the
  limit `v' ↓ v` of the bounds for `v' > v`, since `v + Rt/3 > 0` (`matrixBernstein`).
* **Degenerate cases.** If `R ≤ 0` every `Z_p` vanishes almost surely, and if `N = 0` there is no
  matrix to bound; in both cases the event is null.
* **Second form** (`Liu26` p. 15): with `t = √(2vu) + (2/3)Ru`, `t² − 2u(v + Rt/3) = √(2vu)·(2/3)Ru ≥ 0`,
  so the first form at `t` gives `2N e^{−u}`. When `t = 0`, `R = 0` and the event is null
  (`matrixBernsteinTail`).
* **Chernoff** (`Liu26` p. 16): `binomialChernoff` in `Chernoff.lean`.

`matrixBernstein_of_le` adds the first form with any upper bound `v ≥ ‖∑_p E Z_p²‖`, the form an
application with an estimate of the variance uses.
-/

namespace QAlgLib.MATCONC2

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

universe u₁ u₂ u₃

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [IsProbabilityMeasure P] [Fintype n] [DecidableEq n] in
/-- The entrywise expectation depends only on the almost sure class. -/
lemma expect_congr_ae {X Y : Ω → Matrix n n ℂ} (h : X =ᵐ[P] Y) : expect P X = expect P Y := by
  ext i j
  simp only [expect, Matrix.of_apply]
  exact integral_congr_ae (h.mono fun ω hω => by simp only [hω])

/-- The truncation `A ↦ A` if `‖A‖ ≤ R`, and `0` otherwise. -/
def truncR (R : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ := if ‖A‖ ≤ R then A else 0

lemma measurable_truncR (R : ℝ) : Measurable (truncR (n := n) R) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

/-- If `R ≤ 0`, every `Z_p` vanishes almost surely, so `‖∑_p Z_p‖ > t ≥ 0` is a null event. -/
lemma measureReal_lt_norm_eq_zero {Z : ι → Ω → Matrix n n ℂ} {R : ℝ}
    (hZ : IsBernsteinFamily P Z R) (hR : R ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < ‖∑ p, Z p ω‖} = 0 := by
  have h0 : ∀ᵐ ω ∂P, ∀ p, Z p ω = 0 :=
    ae_all_iff.2 fun p => (hZ.norm_le p).mono fun ω h => norm_le_zero_iff.1 (h.trans hR)
  rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
  filter_upwards [h0] with ω hω hmem
  have e : ∑ p, Z p ω = 0 := Finset.sum_eq_zero fun p _ => hω p
  simp only [e, norm_zero] at hmem
  linarith

/-- **Matrix Bernstein under the almost sure bound** (`Tro12` Theorem 1.6 with `d₁ = d₂ = N`), for
every `v > 0` with `‖∑_p E Z_p²‖ ≤ v`: the truncated family equals the given one almost surely. -/
theorem prob_lt_norm_le_of_family [Nonempty n] {Z : ι → Ω → Matrix n n ℂ} {R : ℝ}
    (hZ : IsBernsteinFamily P Z R) (hR : 0 < R) {v : ℝ} (hv0 : 0 < v) (hv : matVar P Z ≤ v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < ‖∑ p, Z p ω‖} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * (v + R * t / 3)))) := by
  classical
  set Zt : ι → Ω → Matrix n n ℂ := fun p ω => truncR R (Z p ω) with hZt
  have hmeas : ∀ p, Measurable (Zt p) := fun p => (measurable_truncR R).comp (hZ.measurable p)
  have hind : iIndepFun Zt P := hZ.indep.comp (fun _ => truncR R) fun _ => measurable_truncR R
  have hherm : ∀ p ω, (Zt p ω).IsHermitian := fun p ω => by
    simp only [hZt, truncR]
    split_ifs
    · exact hZ.hermitian p ω
    · exact isHermitian_zero
  have hb : ∀ p ω, ‖Zt p ω‖ ≤ R := fun p ω => by
    simp only [hZt, truncR]
    split_ifs with h
    · exact h
    · rw [norm_zero]
      exact hR.le
  have hae : ∀ p, Zt p =ᵐ[P] Z p := fun p =>
    (hZ.norm_le p).mono fun ω h => by simp [hZt, truncR, h]
  have hmean : ∀ p, ∫ ω, Zt p ω ∂P = 0 := fun p => by
    have hint : Integrable (Zt p) P :=
      integrable_comp_bdd (g := id) (X := Zt p) continuous_id (hmeas p) (hb p)
    rw [← expect_eq_integral hint, expect_congr_ae (hae p), hZ.mean_zero p]
  have hvar : ∑ p, ∫ ω, Zt p ω ^ 2 ∂P = ∑ p, expect P (fun ω => Z p ω ^ 2) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hint : Integrable (fun ω => Zt p ω ^ 2) P :=
      integrable_comp_bdd (g := fun A => A ^ 2) (X := Zt p) (continuous_pow 2) (hmeas p) (hb p)
    rw [← expect_eq_integral hint]
    exact expect_congr_ae ((hae p).mono fun ω h => by simp only [h])
  have hv' : ‖∑ p, ∫ ω, Zt p ω ^ 2 ∂P‖ ≤ v := by
    rw [hvar]
    exact hv
  have hset : {ω | t < ‖∑ p, Z p ω‖} =ᵐ[P] {ω | t < ‖∑ p, Zt p ω‖} := by
    filter_upwards [ae_all_iff.2 hae] with ω hω
    have e : ∑ p, Zt p ω = ∑ p, Z p ω := Finset.sum_congr rfl fun p _ => hω p
    show (t < ‖∑ p, Z p ω‖) = (t < ‖∑ p, Zt p ω‖)
    rw [e]
  rw [measureReal_congr hset]
  exact prob_lt_norm_le Zt hmeas hind hherm hmean hR hb hv0 hv' ht

/-- **Matrix Bernstein inequality, first form** (`Liu26` p. 15; `Tro12` Theorem 1.6). -/
theorem matrixBernstein : MatrixBernstein.{u₁, u₂, u₃} := by
  intro Ω _ P _ ι _ n _ _ Z R hZ t ht
  have hrhs : 0 ≤ 2 * (Fintype.card n : ℝ) *
      Real.exp (-(t ^ 2 / (2 * (matVar P Z + R * t / 3)))) := by positivity
  rcases isEmpty_or_nonempty n with hn | hn
  · have e : {ω | t < ‖∑ p, Z p ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [Subsingleton.elim (∑ p, Z p ω) 0, norm_zero]
      exact ht.le
    rw [e, measureReal_empty]
    exact hrhs
  rcases le_or_gt R 0 with hR | hR
  · rw [measureReal_lt_norm_eq_zero hZ hR ht.le]
    exact hrhs
  set v := matVar P Z with hvdef
  have hv : 0 ≤ v := norm_nonneg _
  have hb : ∀ ε ∈ Set.Ioi (0 : ℝ), P.real {ω | t < ‖∑ p, Z p ω‖} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * ((v + ε) + R * t / 3)))) :=
    fun ε hε => prob_lt_norm_le_of_family hZ hR (by linarith [Set.mem_Ioi.1 hε])
      (by linarith [Set.mem_Ioi.1 hε]) ht.le
  have hRt := mul_pos hR ht
  have hcont : ContinuousAt (fun ε : ℝ => 2 * (Fintype.card n : ℝ) *
      Real.exp (-(t ^ 2 / (2 * ((v + ε) + R * t / 3))))) 0 := by
    fun_prop (disch := exact ne_of_gt (by linarith))
  have hlim := ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hb)
  simpa using hlim

/-- **Matrix Bernstein inequality, second form** (`Liu26` p. 15, used on p. 16). -/
theorem matrixBernsteinTail : MatrixBernsteinTail.{u₁, u₂, u₃} := by
  intro Ω _ P _ ι _ n _ _ Z R hR0 hZ u hu
  have hv : 0 ≤ matVar P Z := norm_nonneg _
  have hrhs : 0 ≤ 2 * (Fintype.card n : ℝ) * Real.exp (-u) := by positivity
  have ht : 0 ≤ √(2 * matVar P Z * u) + 2 / 3 * R * u := by positivity
  set t := √(2 * matVar P Z * u) + 2 / 3 * R * u with htdef
  rcases hR0.eq_or_lt with hR | hR
  · rw [measureReal_lt_norm_eq_zero hZ hR.symm.le ht]
    exact hrhs
  have htpos : 0 < t := by
    have h1 : 0 < 2 / 3 * R * u := by positivity
    have h2 : 0 ≤ √(2 * matVar P Z * u) := Real.sqrt_nonneg _
    linarith
  have hd : 0 < matVar P Z + R * t / 3 := by
    have := mul_pos hR htpos
    linarith
  have hkey : u ≤ t ^ 2 / (2 * (matVar P Z + R * t / 3)) := by
    rw [le_div_iff₀ (by linarith)]
    have ha : √(2 * matVar P Z * u) ^ 2 = 2 * matVar P Z * u := Real.sq_sqrt (by positivity)
    have hab : 0 ≤ √(2 * matVar P Z * u) * (2 / 3 * R * u) := by positivity
    rw [htdef]
    nlinarith [ha, hab]
  calc P.real {ω | t < ‖∑ p, Z p ω‖}
      ≤ 2 * (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * (matVar P Z + R * t / 3)))) :=
        matrixBernstein Ω P ι n Z R hZ t htpos
    _ ≤ 2 * (Fintype.card n : ℝ) * Real.exp (-u) := by gcongr

/-- **Matrix Bernstein with an upper bound on the variance**: the first form holds with any
`v ≥ ‖∑_p E Z_p²‖`, since its right side grows with `v`. -/
theorem matrixBernstein_of_le {Z : ι → Ω → Matrix n n ℂ} {R : ℝ} (hZ : IsBernsteinFamily P Z R)
    (hR : 0 ≤ R) {v : ℝ} (hv : matVar P Z ≤ v) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < ‖∑ p, Z p ω‖} ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * (v + R * t / 3)))) := by
  have h0 : 0 ≤ matVar P Z := norm_nonneg _
  have hrhs : 0 ≤ 2 * (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * (v + R * t / 3)))) := by
    positivity
  rcases hR.eq_or_lt with hR0 | hR0
  · rw [measureReal_lt_norm_eq_zero hZ hR0.symm.le ht.le]
    exact hrhs
  refine (matrixBernstein _ P _ n Z R hZ t ht).trans ?_
  have hRt := mul_pos hR0 ht
  gcongr

/-- **The target of Appendix B2** (`StatementB2.lean`). -/
theorem statementB2 : StatementB2.{u₁, u₂, u₃} :=
  ⟨matrixBernstein, matrixBernsteinTail, binomialChernoff⟩

end

end QAlgLib.MATCONC2
